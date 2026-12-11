// L007-complete: Complete rules `p := v`, `p = v`, `p if {...}`, ground multi-key heads,
// multiple definitions, default/else delegation, and OPA v1.23.0 eval_conflict_error formatting.

import { onStageError } from '../core/compile.js';
import { Env } from '../core/env.js';
import { CODES, regoError } from '../core/errors.js';
import { evalBody, evaluate, first, intercept } from '../core/eval.js';
import { defineRule, ruleOf } from '../core/registry.js';
import { refPathText, textOfCapped } from '../core/text.js';
import { equal, isNumber, keyOf } from '../core/value.js';

const activeByCtx = new WeakMap();

function writtenSegKey(v) {
  return isNumber(v) ? `n:${v.text}` : keyOf(v);
}

function* evalSingleRule(rule, env, depth = 0) {
  if (rule.else !== null) {
    const elseRule = ruleOf('else');
    if (elseRule !== undefined && typeof elseRule !== 'function') {
      yield* elseRule.values(rule, env, null);
      return;
    }
  }
  let held = false;
  for (const e1 of evalBody(rule.body, env)) {
    held = true;
    if (rule.value === null) {
      yield [true, rule];
    } else {
      for (const [val] of evaluate(rule.value, e1)) yield [val, rule];
    }
  }
  if (!held && rule.else !== null && depth === 0) {
    yield* evalSingleRule(rule.else, env, depth + 1);
  }
}

function conflictMessage(path, entries) {
  const lines = entries.map(
    ({ value, rule }) => `  ${textOfCapped(value, 80)} at module-${rule.module}.rego:${rule.line}`,
  );
  return `rule ${refPathText(path)} produced conflicting values:\n${lines.join('\n')}`;
}

function evalDefaultIfPresent(ruleSet, ctx) {
  if (ruleSet.default === null) return undefined;
  const defRule = ruleOf('default');
  if (defRule !== undefined && typeof defRule !== 'function') {
    return defRule.value(ruleSet, ctx);
  }
  const def = ruleSet.default;
  if (ruleSet.rules.length > 0 && def.value !== null && def.assign) {
    const pair = first(def.value, Env.of(ctx));
    return pair !== undefined ? pair[0] : undefined;
  }
  return undefined;
}

function activeStackOf(ctx) {
  let active = activeByCtx.get(ctx);
  if (active === undefined) {
    active = [];
    activeByCtx.set(ctx, active);
  }
  return active;
}

function collectRuleOutputs(ruleSet, ctx) {
  let winner = null;
  const conflicts = [];
  for (const rule of ruleSet.rules) {
    let recorded = false;
    for (const [val, srcRule] of evalSingleRule(rule, Env.of(ctx))) {
      if (winner === null) {
        winner = { value: val, rule: srcRule };
      } else if (!equal(val, winner.value) && !recorded) {
        conflicts.push({ value: val, rule: srcRule });
        recorded = true;
      }
    }
  }
  return { winner, conflicts };
}

function evalComplete(ruleSet, ctx) {
  if (ctx.cache.has(ruleSet)) return ctx.cache.get(ruleSet);
  const active = activeStackOf(ctx);
  const at = active.indexOf(ruleSet);
  if (at !== -1) {
    const cycle = [...active.slice(at), ruleSet].map((rs) => refPathText(rs.path)).join(' -> ');
    throw regoError(CODES.recursion, `rule ${refPathText(ruleSet.path)} is recursive: ${cycle}`);
  }
  active.push(ruleSet);
  try {
    const { winner, conflicts } = collectRuleOutputs(ruleSet, ctx);
    if (conflicts.length > 0) {
      throw regoError(CODES.evalConflict, conflictMessage(ruleSet.path, [winner, ...conflicts]));
    }
    const result = winner !== null ? winner.value : evalDefaultIfPresent(ruleSet, ctx);
    ctx.cache.set(ruleSet, result);
    return result;
  } finally {
    active.pop();
  }
}

function warmSubtreeComplete(treeNode, ctx) {
  if (treeNode === undefined) return;
  if (treeNode.rules !== null && treeNode.rules.kind === 'complete') {
    evalComplete(treeNode.rules, ctx);
    return;
  }
  for (const child of treeNode.children.values()) warmSubtreeComplete(child, ctx);
}

function warmCompleteAlong(treeNode, path, idx, env) {
  if (treeNode === undefined) return;
  if (treeNode.rules !== null) {
    if (treeNode.rules.kind === 'complete') {
      evalComplete(treeNode.rules, env.ctx);
      return;
    }
    if (treeNode.rules.kind !== 'object' || treeNode.children.size === 0) return;
  }
  if (idx === path.length) {
    warmSubtreeComplete(treeNode, env.ctx);
    return;
  }
  const seg = path[idx];
  if (seg.kind === 'Scalar') {
    warmCompleteAlong(treeNode.children.get(writtenSegKey(seg.value)), path, idx + 1, env);
    return;
  }
  if (seg.kind === 'Var') {
    const bound = env.lookup(seg.name);
    if (bound !== undefined) {
      warmCompleteAlong(treeNode.children.get(writtenSegKey(bound)), path, idx + 1, env);
    } else {
      warmSubtreeComplete(treeNode, env.ctx);
    }
    return;
  }
  for (const [k, e] of evaluate(seg, env)) {
    warmCompleteAlong(treeNode.children.get(writtenSegKey(k)), path, idx + 1, e);
  }
}

function interceptCompleteRef(node, env, next) {
  if (node.head.kind === 'Var' && node.head.name === 'data' && !env.isBound('data')) {
    warmCompleteAlong(env.ctx.program.tree, node.path, 0, env);
  }
  return next();
}

function buildPackagePathSet(modules) {
  const pkgPaths = new Set(['']);
  for (const mod of modules) {
    const parts = [];
    for (const seg of mod.package.path) {
      parts.push(writtenSegKey(seg.value));
      pkgPaths.add(parts.join('/'));
    }
  }
  return pkgPaths;
}

function allScalarComplete(rs) {
  return rs.kind === 'complete' && rs.rules.every((r) => r.value === null || r.value.kind === 'Scalar');
}

function isRealRuleStepError(child, path, i) {
  if (child.rules.kind === 'function') return true;
  return i < path.length - 1 && allScalarComplete(child.rules);
}

function refHasRealError(node, tree, pkgPaths, inQuery) {
  if (node.head.kind !== 'Var' || node.head.name !== 'data') return false;
  let cur = tree;
  const parts = [];
  for (let i = 0; i < node.path.length; i += 1) {
    const seg = node.path[i];
    if (seg.kind !== 'Scalar') return cur.rules !== null && allScalarComplete(cur.rules);
    if (inQuery && typeof seg.value !== 'string' && cur.rules === null && cur.children.size > 0 && pkgPaths.has(parts.join('/'))) {
      return true;
    }
    const k = writtenSegKey(seg.value);
    const child = cur.children.get(k);
    if (child === undefined) return false;
    parts.push(k);
    if (child.rules !== null) {
      if (isRealRuleStepError(child, node.path, i)) return true;
      if (i < node.path.length - 1 && node.path[i + 1].kind !== 'Scalar') {
        cur = child;
        continue;
      }
      return false;
    }
    cur = child;
  }
  return false;
}

const CHILD_FIELDS = ['term', 'items', 'entries', 'key', 'value', 'body', 'domain', 'left', 'right', 'parts', 'with'];

function findRealRefError(node, tree, pkgPaths, inQuery, isFnRef = false) {
  if (!node || typeof node !== 'object') return false;
  if (Array.isArray(node)) return node.some((x) => findRealRefError(x, tree, pkgPaths, inQuery));
  if (node.kind === 'Ref') {
    if (!isFnRef && refHasRealError(node, tree, pkgPaths, inQuery)) return true;
    return findRealRefError(node.head, tree, pkgPaths, inQuery)
      || findRealRefError(node.path, tree, pkgPaths, false);
  }
  if (node.kind === 'Call') {
    return findRealRefError(node.fn, tree, pkgPaths, inQuery, true)
      || findRealRefError(node.args, tree, pkgPaths, inQuery);
  }
  return CHILD_FIELDS.some((f) => node[f] !== undefined && findRealRefError(node[f], tree, pkgPaths, inQuery));
}

function ruleHasRealRefError(rule, tree, pkgPaths) {
  for (let cur = rule; cur !== null; cur = cur.else) {
    if (findRealRefError([cur.ref.path, cur.key, cur.value, cur.body], tree, pkgPaths, false)) return true;
  }
  return false;
}

function reviewCompleteRefError(stageName, error, program) {
  if (stageName !== 'modules' || !program.tree) return false;
  const errs = error?.errors;
  if (!Array.isArray(errs) || errs.length === 0) return false;
  if (!errs.every((e) => e.code === CODES.type && e.message.startsWith('undefined ref: '))) return false;
  const pkgPaths = buildPackagePathSet(program.modules);
  for (const mod of program.modules) {
    if (mod.rules.some((r) => ruleHasRealRefError(r, program.tree, pkgPaths))) return false;
  }
  return !findRealRefError(program.query, program.tree, pkgPaths, true);
}

defineRule('complete', { value: evalComplete });
intercept('node', 'Ref', interceptCompleteRef);
onStageError(reviewCompleteRefError);
