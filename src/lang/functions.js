// L011-functions: Functions `f(x) := y if ...`, `f(x) if ...`, multiple definitions,
// pattern-matched arguments, output argument, default/else delegation, and conflict error.

import { treeNodeAt } from '../compiler/modules.js';
import { Env } from '../core/env.js';
import { CODES, regoError } from '../core/errors.js';
import { evalBody, evaluate, intercept, match } from '../core/eval.js';
import { defineRule, ruleOf } from '../core/registry.js';
import { refPathText, textOfCapped } from '../core/text.js';
import { equal } from '../core/value.js';
import { evalArgs } from '../eval/eval/builtins.js';

function* bindParams(params, values, pos, env) {
  if (pos === params.length) {
    yield env;
    return;
  }
  for (const next of match(params[pos], values[pos], env)) {
    yield* bindParams(params, values, pos + 1, next);
  }
}

function* runClauseBody(clause, bound, argVals, depth = 0) {
  if (clause.else !== null) {
    const elseEval = ruleOf('else');
    if (elseEval !== undefined && typeof elseEval !== 'function') {
      yield* elseEval.values(clause, bound, argVals);
      return;
    }
  }
  let held = false;
  for (const solved of evalBody(clause.body, bound)) {
    held = true;
    if (clause.value === null) yield [true, clause];
    else for (const [res] of evaluate(clause.value, solved)) yield [res, clause];
  }
  if (!held && clause.else !== null && depth === 0) {
    yield* runClauseBody(clause.else, bound, argVals, depth + 1);
  }
}

function* runClause(clause, argVals, ctx) {
  for (const bound of bindParams(clause.args, argVals, 0, Env.of(ctx))) {
    yield* runClauseBody(clause, bound, argVals, 0);
  }
}

function collectOutputs(ruleSet, args, ctx) {
  let winner = null;
  const clashes = [];
  for (const clause of ruleSet.rules) {
    if (clause.args.length !== args.length) continue;
    let recordedClash = false;
    for (const [val, origin] of runClause(clause, args, ctx)) {
      if (winner === null) {
        winner = [val, origin];
      } else if (!recordedClash && !equal(val, winner[0])) {
        clashes.push([val, origin]);
        recordedClash = true;
      }
    }
  }
  return { winner, clashes };
}

function throwFunctionConflict(path, pairs) {
  const details = pairs
    .map(([v, r]) => `  ${textOfCapped(v, 80)} at module-${r.module}.rego:${r.line}`)
    .join('\n');
  throw regoError(
    CODES.evalConflict,
    `function ${refPathText(path)} produced conflicting values for the same inputs:\n${details}`,
  );
}

// callFunction(ruleSet, args, env): every value of the function `ruleSet` on the argument values `args`.
export function* callFunction(ruleSet, args, env) {
  const depth = (env.ctx.fnDepth ?? 0) + 1;
  if (depth > 100) {
    throw regoError(CODES.recursion, `function ${refPathText(ruleSet.path)} is recursive`);
  }
  env.ctx.fnDepth = depth;
  try {
    const { winner, clashes } = collectOutputs(ruleSet, args, env.ctx);
    if (clashes.length > 0) throwFunctionConflict(ruleSet.path, [winner, ...clashes]);
    if (winner !== null) {
      yield winner[0];
      return;
    }
    if (ruleSet.default === null) return;
    const defEval = ruleOf('default');
    if (defEval === undefined || typeof defEval === 'function') return;
    const fallback = defEval.value(ruleSet, env.ctx);
    if (fallback !== undefined) yield fallback;
  } finally {
    env.ctx.fnDepth = depth - 1;
  }
}

function* invokeUserFunction(node, rs, env) {
  const paramCount = (rs.rules[0] ?? rs.default)?.args?.length ?? 0;
  const argc = node.args.length;
  if (argc !== paramCount && argc !== paramCount + 1) return;
  const outArg = argc === paramCount + 1 ? node.args[paramCount] : null;
  const argTerms = outArg !== null ? node.args.slice(0, paramCount) : node.args;
  for (const [vals, e] of evalArgs(argTerms, env)) {
    for (const res of callFunction(rs, vals, e)) {
      if (outArg === null) yield [res, e];
      else for (const nextEnv of match(outArg, res, e)) yield [true, nextEnv];
    }
  }
}

function interceptFunctionCall(node, env, next) {
  if (node.target?.kind !== 'function') return next();
  const rs = treeNodeAt(env.ctx.program.tree, node.target.path)?.rules;
  if (!rs) return [];
  return invokeUserFunction(node, rs, env);
}

defineRule('function', { call: callFunction });
intercept('node', 'Call', interceptFunctionCall);
