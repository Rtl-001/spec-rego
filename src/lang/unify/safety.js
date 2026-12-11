// Structural `=` safety reviewer for L013-unify: expands paired array/object unifications
// (e.g., `[x, 2] = [1, y]`, `{"a": x, "b": 2} = {"a": 1, "b": y}`) into fixed-point-ordered
// element pairs on a shadow clone so L004's safety, recursion, type and ref checks all run accurately.

import { CODES } from '../../core/errors.js';
import { stageOf } from '../../core/registry.js';

const ROOTS = new Set(['data', 'input']);

function collectTermNeeds(term, out) {
  if (!term || typeof term !== 'object') return;
  if (term.kind === 'Var') {
    if (!ROOTS.has(term.name) && !term.name.startsWith('_$')) out.add(term.name);
  } else if (term.kind === 'Ref') {
    collectTermNeeds(term.head, out);
  } else if (term.kind === 'ArrayTerm' || term.kind === 'SetTerm') {
    for (const it of term.items) collectTermNeeds(it, out);
  } else if (term.kind === 'ObjectTerm') {
    for (const [k, v] of term.entries) {
      collectTermNeeds(k, out);
      collectTermNeeds(v, out);
    }
  } else if (term.kind === 'Call') {
    for (const a of term.args) collectTermNeeds(a, out);
  }
}

function collectPatternNames(term, out) {
  if (!term || typeof term !== 'object') return;
  if (term.kind === 'Var') out.add(term.name);
  else if (term.kind === 'ArrayTerm') for (const it of term.items) collectPatternNames(it, out);
  else if (term.kind === 'ObjectTerm') for (const [, v] of term.entries) collectPatternNames(v, out);
}

function collectRefProduced(term, known) {
  if (!term || typeof term !== 'object') return;
  if (term.kind === 'Ref') {
    const headOk = term.head.kind !== 'Var' || ROOTS.has(term.head.name) || known.has(term.head.name);
    if (headOk) for (const s of term.path) if (s.kind === 'Var') known.add(s.name);
  } else if (term.kind === 'Call') {
    for (const a of term.args) collectRefProduced(a, known);
  } else if (term.kind === 'ArrayTerm' || term.kind === 'SetTerm') {
    for (const it of term.items) collectRefProduced(it, known);
  } else if (term.kind === 'ObjectTerm') {
    for (const [k, v] of term.entries) {
      collectRefProduced(k, known);
      collectRefProduced(v, known);
    }
  }
}

function sideGround(term, known) {
  const needed = new Set();
  collectTermNeeds(term, needed);
  for (const v of needed) if (!known.has(v)) return false;
  return true;
}

function flattenPairs(decomposePair, a, b, out) {
  const sub = decomposePair(a, b);
  if (sub === undefined || sub === null) {
    out.push([a, b]);
    return false;
  }
  for (const [x, y] of sub) flattenPairs(decomposePair, x, y, out);
  return true;
}

function orderPairs(pairs, known) {
  const pending = [...pairs];
  const ordered = [];
  let progress = true;
  while (progress && pending.length > 0) {
    progress = false;
    for (let i = 0; i < pending.length; i += 1) {
      const [a, b] = pending[i];
      collectRefProduced(a, known);
      collectRefProduced(b, known);
      const ga = sideGround(a, known);
      const gb = sideGround(b, known);
      if (ga || gb) {
        if (ga) collectPatternNames(b, known);
        if (gb) collectPatternNames(a, known);
        ordered.push(pending.splice(i, 1)[0]);
        progress = true;
        i -= 1;
      }
    }
  }
  return [...ordered, ...pending];
}

function expandBody(decomposePair, isEqCall, body, known) {
  let changed = false;
  const out = [];
  for (const lit of body) {
    if (!lit.negated && lit.kind === 'Expr') {
      collectRefProduced(lit.term, known);
      if (isEqCall(lit.term)) {
        const pairs = [];
        if (flattenPairs(decomposePair, lit.term.args[0], lit.term.args[1], pairs)) {
          changed = true;
          for (const [a, b] of orderPairs(pairs, known)) out.push({ ...lit, term: { ...lit.term, args: [a, b] } });
          continue;
        }
        if (sideGround(lit.term.args[0], known)) collectPatternNames(lit.term.args[1], known);
        if (sideGround(lit.term.args[1], known)) collectPatternNames(lit.term.args[0], known);
      } else if (lit.term.kind === 'Call' && lit.term.target?.name === 'assign') {
        collectPatternNames(lit.term.args[0], known);
      }
    } else if (!lit.negated && lit.kind === 'SomeIn') {
      if (lit.key) collectPatternNames(lit.key, known);
      collectPatternNames(lit.value, known);
    }
    out.push(lit);
  }
  return { body: out, changed };
}

function cloneRule(decomposePair, isEqCall, rule) {
  const known = new Set();
  if (rule.args) for (const a of rule.args) collectPatternNames(a, known);
  const exp = expandBody(decomposePair, isEqCall, rule.body, known);
  const nextElse = rule.else !== null ? cloneRule(decomposePair, isEqCall, rule.else) : { rule: null, changed: false };
  return { rule: { ...rule, body: exp.body, else: nextElse.rule }, changed: exp.changed || nextElse.changed };
}

export function makeSafetyReviewer(decomposePair, isEqCall) {
  return function reviewUnifySafety(stageName, error, program) {
    if (stageName !== 'modules' || error?.code !== CODES.unsafeVar || !program.tree) return false;
    let anyChanged = false;
    const shadowMods = program.modules.map((mod) => ({
      ...mod,
      rules: mod.rules.map((r) => {
        const res = cloneRule(decomposePair, isEqCall, r);
        if (res.changed) anyChanged = true;
        return res.rule;
      }),
    }));
    const qRes = expandBody(decomposePair, isEqCall, program.query, new Set());
    if (qRes.changed) anyChanged = true;
    if (!anyChanged) return false;
    try {
      stageOf('modules')({ modules: shadowMods, query: qRes.body, tree: null });
      return true;
    } catch (shadowErr) {
      if (shadowErr?.code === CODES.unsafeVar) return false;
      throw shadowErr;
    }
  };
}
