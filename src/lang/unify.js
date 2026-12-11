// L013-unify: Unification `=` and destructuring `:=` (ArrayTerm/ObjectTerm patterns,
// deferred var-to-var binding, structural eq safety review).

import { onStageError } from '../core/compile.js';
import { evaluate, intercept, match } from '../core/eval.js';
import { defineMatch, defineSpecial } from '../core/registry.js';
import { equal, isArray, isObject, keyOf } from '../core/value.js';
import { makeSafetyReviewer } from './unify/safety.js';

const ROOTS = new Set(['data', 'input']);

function* matchArrayItems(items, value, idx, env) {
  if (idx === items.length) {
    yield env;
    return;
  }
  for (const e1 of match(items[idx], value[idx], env)) yield* matchArrayItems(items, value, idx + 1, e1);
}

function* matchArray(term, value, env) {
  if (isArray(value) && value.length === term.items.length) yield* matchArrayItems(term.items, value, 0, env);
}

function* matchObjectUnboundKey(entries, value, idx, env, usedKeys) {
  const [kt, vt] = entries[idx];
  for (const [k, v] of value.entries()) {
    const kk = keyOf(k);
    if (usedKeys.has(kk)) continue;
    const nextUsed = new Set(usedKeys).add(kk);
    for (const e1 of match(vt, v, env.bind(kt.name, k))) yield* matchObjectEntries(entries, value, idx + 1, e1, nextUsed);
  }
}

function* matchObjectEntries(entries, value, idx, env, usedKeys) {
  if (idx === entries.length) {
    yield env;
    return;
  }
  const [kt, vt] = entries[idx];
  if (kt.kind === 'Var' && !env.isBound(kt.name)) {
    yield* matchObjectUnboundKey(entries, value, idx, env, usedKeys);
    return;
  }
  for (const [k, e1] of evaluate(kt, env)) {
    const kk = keyOf(k);
    if (usedKeys.has(kk) || !value.has(k)) continue;
    const nextUsed = new Set(usedKeys).add(kk);
    for (const e2 of match(vt, value.get(k), e1)) yield* matchObjectEntries(entries, value, idx + 1, e2, nextUsed);
  }
}

function* matchObject(term, value, env) {
  if (isObject(value) && value.size === term.entries.length) yield* matchObjectEntries(term.entries, value, 0, env, new Set());
}

function scalarEntryMap(entries) {
  const map = new Map();
  for (const [k, v] of entries) {
    if (k.kind !== 'Scalar') return null;
    map.set(keyOf(k.value), v);
  }
  return map;
}

function decomposeObjects(a, b) {
  const aMap = scalarEntryMap(a.entries);
  const bMap = scalarEntryMap(b.entries);
  if (aMap === null || bMap === null) return undefined;
  if (aMap.size !== bMap.size) return null;
  const pairs = [];
  for (const [kk, av] of aMap) {
    const bv = bMap.get(kk);
    if (bv === undefined) return null;
    pairs.push([av, bv]);
  }
  return pairs;
}

function canEvalTerm(term, env) {
  if (term.kind === 'Scalar') return true;
  if (term.kind === 'Var') return env.isBound(term.name);
  if (term.kind === 'ArrayTerm' || term.kind === 'SetTerm') return term.items.every((it) => canEvalTerm(it, env));
  if (term.kind === 'ObjectTerm') return term.entries.every(([k, v]) => canEvalTerm(k, env) && canEvalTerm(v, env));
  if (term.kind === 'Call') return term.args.every((a) => canEvalTerm(a, env));
  if (term.kind === 'Ref') {
    const headOk = (term.head.kind === 'Var' && ROOTS.has(term.head.name)) || canEvalTerm(term.head, env);
    return headOk && term.path.every((s) => s.kind === 'Var' || canEvalTerm(s, env));
  }
  return true;
}

export function decomposePair(a, b) {
  if (a.kind === 'ArrayTerm' && b.kind === 'ArrayTerm') {
    return a.items.length === b.items.length ? a.items.map((item, i) => [item, b.items[i]]) : null;
  }
  if (a.kind === 'ObjectTerm' && b.kind === 'ObjectTerm') return decomposeObjects(a, b);
  return undefined;
}

function* evalAndMatch(src, target, rest, env) {
  for (const [val, e1] of evaluate(src, env)) {
    for (const e2 of match(target, val, e1)) yield* solveQueue(rest, e2, 0);
  }
}

function* solveQueue(queue, env, stalled) {
  if (queue.length === 0) {
    yield env;
    return;
  }
  const [[a, b], ...rest] = queue;
  const sub = decomposePair(a, b);
  if (sub === null) return;
  if (sub !== undefined) {
    yield* solveQueue([...sub, ...rest], env, 0);
    return;
  }
  if (canEvalTerm(a, env)) yield* evalAndMatch(a, b, rest, env);
  else if (canEvalTerm(b, env)) yield* evalAndMatch(b, a, rest, env);
  else if (a.kind === 'Var' && b.kind === 'Var' && a.name === b.name) yield* solveQueue(rest, env, 0);
  else if (stalled < queue.length) yield* solveQueue([...rest, [a, b]], env, stalled + 1);
}

// unifyTerms(a, b, env): every env under which `a` and `b` unify.
export function* unifyTerms(a, b, env) {
  yield* solveQueue([[a, b]], env, 0);
}

function* evalEq(call, env) {
  const [a, b] = call.args;
  if (a.kind === 'Scalar' && b.kind === 'Scalar') {
    if (equal(a.value, b.value)) yield env;
    return;
  }
  yield* unifyTerms(a, b, env);
}

function isEqCall(node) {
  return node.kind === 'Call' && node.target?.kind === 'builtin' && node.target.name === 'eq';
}

function* interceptEqCall(node, env, next) {
  if (!isEqCall(node)) {
    yield* next();
    return;
  }
  for (const e of evalEq(node, env)) yield [true, e];
}

function interceptEqExpr(lit, env, next) {
  return lit.term.kind === 'Call' && isEqCall(lit.term) ? evalEq(lit.term, env) : next();
}

defineSpecial('eq', evalEq);
defineMatch('ArrayTerm', matchArray);
defineMatch('ObjectTerm', matchObject);
intercept('match', 'ArrayTerm', (term, value, env) => matchArray(term, value, env));
intercept('match', 'ObjectTerm', (term, value, env) => matchObject(term, value, env));
intercept('node', 'Call', interceptEqCall);
intercept('literal', 'Expr', interceptEqExpr);
onStageError(makeSafetyReviewer(decomposePair, isEqCall));
