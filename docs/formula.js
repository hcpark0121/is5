// Reading formulas in the editor, with the place of every part in the text.
// The prover has its own parser; this one only serves the editor.
const WORDS = { box: "□", dia: "◇", v: "∨", T: "⊤", F: "⊥", true: "⊤", false: "⊥" };
const BINARY = "⊃∧∨↔";
function parseFormula(text) {
  const toks = [], re = /\s+|<->|->|[A-Za-z][A-Za-z0-9_]*|[□◇⊃∧∨¬↔⊤⊥()&~]|(.)/gsu;
  for (const m of text.matchAll(re)) {
    if (/^\s/.test(m[0])) continue;
    if (m[1]) throw { at: m.index, why: "char" };
    const x = { "<->": "↔", "->": "⊃", "&": "∧", "~": "¬" }[m[0]] || WORDS[m[0]] || m[0];
    toks.push({ x, s: m.index, e: m.index + m[0].length });
  }
  let i = 0; const peek = () => toks[i]?.x, fail = () => { throw i < toks.length ? { at: toks[i].s, why: "extra" } : { at: text.length, why: "end" }; };
  const two = (k, a, b) => ({ k, a: [a, b], s: a.os, e: b.oe, os: a.os, oe: b.oe });
  const chain = (op, sub) => () => { let l = sub(); while (peek() == op) { i++; l = two(op, l, sub()); } return l; };
  const unary = () => {
    const t = toks[i++]; if (!t) { i--; fail(); }
    if ("□◇¬".includes(t.x)) { const a = unary(); return { k: t.x, a: [a], s: t.s, e: a.oe, os: t.s, oe: a.oe }; }
    if (t.x == "(") { const a = imp(), c = toks[i]; if (c?.x != ")") { if (c) fail(); throw { at: text.length, why: "paren" }; } i++; return { ...a, os: t.s, oe: c.e }; }
    if (/^[A-Za-z]/.test(t.x) || "⊤⊥".includes(t.x)) return { k: "", name: t.x, a: [], s: t.s, e: t.e, os: t.s, oe: t.e };
    i--; return fail();
  };
  const iff = chain("↔", chain("∨", chain("∧", unary)));
  const imp = () => { const l = iff(); if (peek() != "⊃") return l; i++; return two("⊃", l, imp()); };
  const f = imp(); if (i < toks.length) fail();
  // the same numbers as the prover: from the outside in, left to right, equal parts share one
  const ids = new Map(), key = n => n.key ??= n.k == "¬" ? `(${key(n.a[0])}⊃⊥)` : n.k == "↔" ? `((${key(n.a[0])}⊃${key(n.a[1])})∧(${key(n.a[1])}⊃${key(n.a[0])}))` : n.k ? `(${n.a.length > 1 ? key(n.a[0]) : ""}${n.k}${key(n.a.at(-1))})` : n.name;
  const number = (k, kids) => { if (ids.has(k)) return; ids.set(k, ids.size); kids(); };
  const walk = n => { const [a, b] = n.a; number(key(n), () => {
    if (n.k == "¬") { walk(a); number("⊥", () => {}); }
    else if (n.k == "↔") { number(`(${key(a)}⊃${key(b)})`, () => { walk(a); walk(b); }); number(`(${key(b)}⊃${key(a)})`, () => {}); }
    else n.a.forEach(walk); }); };
  walk(f); (function put(n, up) { n.up = up; n.id = ids.get(key(n)); n.a.forEach(x => put(x, n)); })(f, null);
  return f;
}
const label = i => "L" + String(i + 1).replace(/\d/g, d => "₀₁₂₃₄₅₆₇₈₉"[d]);
// A formula with a labelled brace over every part
function braces(n, text) {
  const b = document.createElement("span"), l = document.createElement("small"), s = document.createElement("span");
  b.className = "brace"; b.node = n; l.textContent = label(n.id); n.el = b;
  let at = n.s; for (const x of n.a) { s.append(text.slice(at, x.s)); s.append(braces(x, text)); at = x.e; }
  s.append(text.slice(at, n.e)); b.append(l, s); return b;
}
const toTeX = s => s.replace(/[□◇⊃∧∨¬↔⊤⊥]/g, c => ({ "□": "\\Box ", "◇": "\\Diamond ", "⊃": "\\supset ", "∧": "\\wedge ", "∨": "\\vee ", "¬": "\\neg ", "↔": "\\leftrightarrow ", "⊤": "\\top ", "⊥": "\\bot " })[c]).replace(/_/g, "\\_").trim();
