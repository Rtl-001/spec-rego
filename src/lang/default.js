// L008-default: `default` rules and functions: the value when every definition is undefined.

import { Env } from '../core/env.js';
import { evaluate, first, intercept, match } from '../core/eval.js';
import { defineRule, nodeOf, ruleOf } from '../core/registry.js';
import { isNumber, keyOf } from '../core/value.js';

function segMapKey(v) {
  return isNumber(v) ? `n:${v.text}` : keyOf(v);
}

function findNode(tree, path) {
  let cur = tree;
  for (const seg of path) {
    if (cur === undefined) return undefined;
    cur = cur.children.get(segMapKey(seg));
  }
  return cur;
}

function evalDefault(ruleSet, ctx) {
  const def = ruleSet.default;
  if (def === null || def === undefined) return undefined;
  if (def.value === null) return true;
  const pair = first(def.value, Env.of(ctx));
  return pair !== undefined ? pair[0] : undefined;
}

function* evalTermTuple(terms, pos, env, acc) {
  if (pos === terms.length) {
    yield [acc, env];
    return;
  }
  for (const [val, nextEnv] of evaluate(terms[pos], env)) {
    yield* evalTermTuple(terms, pos + 1, nextEnv, [...acc, val]);
  }
}

function* emitCallValue(val, outTerm, env) {
  if (val === undefined) return;
  if (outTerm === null) {
    yield [val, env];
    return;
  }
  for (const nextEnv of match(outTerm, val, env)) yield [true, nextEnv];
}

function* callWithDefaultFallback(node, rs, env) {
  const arity = rs.rules[0]?.args?.length ?? rs.default.args?.length ?? 0;
  const hasOut = node.args.length === arity + 1;
  if (node.args.length !== arity && !hasOut) return;
  const inputs = hasOut ? node.args.slice(0, arity) : node.args;
  const outTerm = hasOut ? node.args[arity] : null;
  const rawCall = nodeOf('Call');
  for (const [vals, e] of evalTermTuple(inputs, 0, env, [])) {
    const synArgs = vals.map((v) => ({ kind: 'Scalar', value: v, text: '' }));
    let matched = false;
    for (const [res] of rawCall({ ...node, args: synArgs }, e)) {
      matched = true;
      yield* emitCallValue(res, outTerm, e);
    }
    if (!matched) {
      yield* emitCallValue(evalDefault(rs, e.ctx), outTerm, e);
    }
  }
}

function interceptDefaultFnCall(node, env, next) {
  if (node.target?.kind !== 'function') return next();
  const fnRule = ruleOf('function');
  if (fnRule !== undefined && typeof fnRule !== 'function') return next();
  const rs = findNode(env.ctx.program.tree, node.target.path)?.rules;
  if (!rs || rs.default === null) return next();
  return callWithDefaultFallback(node, rs, env);
}

defineRule('default', { value: evalDefault });
intercept('node', 'Call', interceptDefaultFnCall);
