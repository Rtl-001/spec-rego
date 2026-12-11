// L014-collections: Array, object and set terms `[...]`, `{k: v}`, `{a, b}`, `set()`, comprehension dispatch,
// and OPA term-order evaluation (DESIGN.md "Where OPA v1.23.0 decides").

import { evaluate, intercept } from '../core/eval.js';
import { defineNode, defineSyntax, syntaxOf } from '../core/registry.js';
import { arrayOf, compare, compareStrings, keyOf, objectOf, setOf } from '../core/value.js';

const TERM_RANK = {
  Scalar: 0, Var: 1, Ref: 2, ArrayTerm: 3, ObjectTerm: 4, SetTerm: 5,
  ArrayCompr: 6, ObjectCompr: 7, SetCompr: 8, Call: 9, Template: 10,
};

function compareTermSeq(xs, ys) {
  const n = Math.min(xs.length, ys.length);
  for (let i = 0; i < n; i += 1) {
    const d = compareTerms(xs[i], ys[i]);
    if (d !== 0) return d;
  }
  return Math.sign(xs.length - ys.length);
}

function compareTerms(a, b) {
  const ra = TERM_RANK[a.kind] ?? 99;
  const rb = TERM_RANK[b.kind] ?? 99;
  if (ra !== rb) return ra < rb ? -1 : 1;
  if (a.kind === 'Scalar') return compare(a.value, b.value);
  if (a.kind === 'Var') return compareStrings(a.name, b.name);
  if (a.kind === 'Ref') return compareTerms(a.head, b.head) || compareTermSeq(a.path, b.path);
  if (a.kind === 'ArrayTerm' || a.kind === 'SetTerm') return compareTermSeq(a.items, b.items);
  if (a.kind === 'ObjectTerm') return compareTermSeq(a.entries.flat(), b.entries.flat());
  if (a.kind === 'Call') return compareTerms(a.fn, b.fn) || compareTermSeq(a.args, b.args);
  return compareStrings(a.text ?? '', b.text ?? '');
}

function parseListTail(p, first, close) {
  const items = [first];
  while (p.accept(',')) {
    if (p.accept(close)) return items;
    items.push(p.parseTerm(0));
  }
  p.expect(close);
  return items;
}

function parseArray(p, open) {
  if (p.accept(']')) return { kind: 'ArrayTerm', items: [], text: p.text(open) };
  const first = p.parseTerm(0);
  if (p.accept('|')) return syntaxOf('comprehension', 'array')(p, first, open);
  return { kind: 'ArrayTerm', items: parseListTail(p, first, ']'), text: p.text(open) };
}

function parseObjectTail(p, firstKey, firstVal, open) {
  const entries = [[firstKey, firstVal]];
  while (p.accept(',')) {
    if (p.accept('}')) return { kind: 'ObjectTerm', entries, text: p.text(open) };
    const k = p.parseTerm(0);
    p.expect(':');
    entries.push([k, p.parseTerm(0)]);
  }
  p.expect('}');
  return { kind: 'ObjectTerm', entries, text: p.text(open) };
}

function parseBrace(p, open) {
  if (p.accept('}')) return { kind: 'ObjectTerm', entries: [], text: p.text(open) };
  const first = p.parseTerm(0);
  if (p.accept(':')) {
    const val = p.parseTerm(0);
    if (p.accept('|')) return syntaxOf('comprehension', 'object')(p, [first, val], open);
    return parseObjectTail(p, first, val, open);
  }
  if (p.accept('|')) return syntaxOf('comprehension', 'set')(p, first, open);
  return { kind: 'SetTerm', items: parseListTail(p, first, '}'), text: p.text(open) };
}

function parseEmptySet(p, token) {
  p.expect('(');
  p.expect(')');
  return { kind: 'SetTerm', items: [], text: p.text(token) };
}

function* evalSeq(terms, pos, env, acc) {
  if (pos === terms.length) {
    yield [acc, env];
    return;
  }
  for (const [val, nextEnv] of evaluate(terms[pos], env)) {
    yield* evalSeq(terms, pos + 1, nextEnv, [...acc, val]);
  }
}

function* evalArray(node, env) {
  for (const [vals, nextEnv] of evalSeq(node.items, 0, env, [])) {
    yield [arrayOf(vals), nextEnv];
  }
}

function* evalSet(node, env) {
  const ordered = [...node.items].sort(compareTerms);
  for (const [vals, nextEnv] of evalSeq(ordered, 0, env, [])) {
    yield [setOf(vals), nextEnv];
  }
}

function buildObjectFromPairs(pairs) {
  const seen = new Map();
  for (const [k, v] of pairs) {
    const kk = keyOf(k);
    const prev = seen.get(kk);
    seen.set(kk, [prev !== undefined ? prev[0] : k, v]);
  }
  return objectOf(seen.values());
}

function* evalObjectEntries(entries, pos, env, acc) {
  if (pos === entries.length) {
    yield [buildObjectFromPairs(acc), env];
    return;
  }
  const [kt, vt] = entries[pos];
  for (const [kv, e1] of evaluate(kt, env)) {
    for (const [vv, e2] of evaluate(vt, e1)) {
      yield* evalObjectEntries(entries, pos + 1, e2, [...acc, [kv, vv]]);
    }
  }
}

function* evalObject(node, env) {
  const ordered = [...node.entries].sort((a, b) => compareTerms(a[0], b[0]));
  yield* evalObjectEntries(ordered, 0, env, []);
}

defineSyntax('term', '[', parseArray);
defineSyntax('term', '{', parseBrace);
defineSyntax('term', 'set()', parseEmptySet);
defineNode('ArrayTerm', evalArray);
defineNode('ObjectTerm', evalObject);
defineNode('SetTerm', evalSet);
intercept('node', 'ArrayTerm', (node, env) => evalArray(node, env));
intercept('node', 'ObjectTerm', (node, env) => evalObject(node, env));
intercept('node', 'SetTerm', (node, env) => evalSet(node, env));
