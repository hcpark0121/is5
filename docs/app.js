const $ = id => document.getElementById(id), el = (tag, cls, text) => { const e = document.createElement(tag); if (cls) e.className = cls; if (text != null) e.textContent = text; return e; };
const btn = (text, act, cls) => { const b = el("button", cls, text); b.type = "button"; b.onclick = act; return b; };
const store = { get(k, d) { try { return JSON.parse(localStorage.getItem("is5-" + k)) ?? d; } catch { return d; } }, set(k, v) { try { localStorage.setItem("is5-" + k, JSON.stringify(v)); } catch {} } };
const mac = /mac|iphone|ipad/i.test(navigator.userAgentData?.platform || navigator.platform);
// A shortcut as this system writes it: ⌥B on a Mac, Alt+B elsewhere
const keyName = k => mac ? k.replace("Alt+", "⌥").replace("Shift+", "⇧").replace("Enter", "↩").replace("Esc", "esc") : k;
// Words and formulas are kept apart: a chip holds a formula and nothing else, labels stand before it
const chip = (f, cls = "") => el("span", "chip " + cls, f), tag = x => el("small", "", x);
const SITE = "https://hcpark0121.github.io/is5/", VIEWER = typeof RESULTS != "undefined"; // the page written with --html
function ruleLink(rule, cls = "rl") { const a = el("a", cls, rule), x = RULES[rule]; if (x) { a.href = (VIEWER ? SITE : "") + "rules.html#" + x[0]; a.target = "_blank"; a.rel = "noopener"; a.title = x[lang == "ko" ? 2 : 1]; } return a; }
let results = VIEWER ? RESULTS : [], opened = -1;
let lang = store.get("language", (navigator.language || "en").startsWith("ko") ? "ko" : "en"), t = T[lang];
let worker, id = 0, busy = false, timer, last = null, asked = "";
let steps = [], at = 0, tab = "", names = "", shape = "outline", outNames = "f", known = false, showStruct = false, hnames = new Map(), folded = new Set(), sections = new Map(), zoom = 1, side = VIEWER ? "results" : "examples";
let ast = null, chosen = null, inner = [];
const input = $("input");

// ---- Editor
const KEYS = [["□", "B"], ["◇", "D"], ["¬", "N"], null, ["⊃", "I"], ["∧", "A"], ["∨", "O"], ["↔", "E"], null, ["⊥", "F"], ["⊤", "T"]];
// Typed text that turns into a symbol
const TYPED = [[/<->$/, " ↔ "], [/->$/, " ⊃ "], [/\[\]$/, "□"], [/<>$/, "◇"], [/&$/, " ∧ "], [/_\s?∨\s?_$/, "⊥"], [/\|$/, " ∨ "], [/~$/, "¬"], [/\\(?:Box|box|square)\s$/, "□"], [/\\(?:Diamond|dia)\s$/, "◇"],
  [/\\(?:supset|to|rightarrow)\s$/, " ⊃ "], [/\\(?:wedge|land)\s$/, " ∧ "], [/\\(?:vee|lor)\s$/, " ∨ "], [/\\(?:neg|lnot)\s$/, "¬"], [/\\(?:leftrightarrow|iff)\s$/, " ↔ "], [/\\bot\s$/, "⊥"], [/\\top\s$/, "⊤"],
  [/(?<![\w\\])box\s$/, "□"], [/(?<![\w\\])dia\s$/, "◇"], [/(?<=[\s)])v\s$/, "∨ "], [/ {2,}$/, " "]];
function tidy(text) { // pasted text
  const tex = { Box: "□", square: "□", Diamond: "◇", supset: " ⊃ ", to: " ⊃ ", rightarrow: " ⊃ ", wedge: " ∧ ", land: " ∧ ", vee: " ∨ ", lor: " ∨ ", neg: "¬", lnot: "¬", leftrightarrow: " ↔ ", iff: " ↔ ", bot: "⊥", top: "⊤" };
  return text.replace(/\\([A-Za-z]+)/g, (m, w) => tex[w] ?? m).replace(/\$/g, "").replace(/_\|_/g, "⊥").replace(/<->|⇔/g, " ↔ ").replace(/->|→|⇒/g, " ⊃ ").replace(/\[\]/g, "□").replace(/<>/g, "◇")
    .replace(/&/g, " ∧ ").replace(/\|/g, " ∨ ").replace(/~/g, "¬").replace(/\b(box|dia)\b\s*/g, (m, w) => w == "box" ? "□" : "◇").replace(/(?<=[\s)])v(?=[\s(])/g, "∨").replace(/\s+/g, " ").trim();
}
// Replace a range; goes through the browser so that undo keeps working
function put(from, to, text) {
  if (input.readOnly) return;
  input.focus(); input.setSelectionRange(from, to);
  if (!(text ? document.execCommand("insertText", false, text) : from == to || document.execCommand("delete"))) { input.setRangeText(text, from, to, "end"); edited(); }
}
const range = () => [input.selectionStart, input.selectionEnd];
function within(from, to) { // the smallest part that covers the range
  let n = ast; if (!n || to > n.oe || from < n.os) return null;
  for (;;) { const k = n.a.find(x => x.os <= from && to <= x.oe); if (!k) return n; n = k; }
}
function choose(n) { if (!n) return; input.focus(); input.setSelectionRange(n.os, n.oe); mark(); }
// Selections follow the structure: grow what is selected to the smallest part around it
function snap() {
  let [from, to] = range(); const text = input.value; if (from == to || !ast) return;
  while (from < to && text[from] == " ") from++; while (from < to && text[to - 1] == " ") to--;
  const n = from < to && within(from, to); if (n && (n.os != input.selectionStart || n.oe != input.selectionEnd)) choose(n);
}
// Shift and an arrow: take the part on that side, then the next larger one that reaches further
function extend(d) {
  const [from, to] = range(), text = input.value; let n;
  if (from == to) { let p = from; while (text[d > 0 ? p : p - 1] == " ") p += d; n = d > 0 ? p < text.length && within(p, p + 1) : p > 0 && within(p - 1, p); }
  else { n = within(from, to); while (n && (d > 0 ? n.oe <= to : n.os >= from)) n = n.up; }
  if (n) { inner = []; choose(n); }
}
function wrap(sym) {
  const [from, to] = range(), n = from < to ? within(from, to) : null, binary = BINARY.includes(sym);
  if (!n) { const gap = binary ? (/(^|\s)$/.test(input.value.slice(0, from)) ? "" : " ") + sym + " " : sym; put(from, to, gap); return; }
  const text = input.value.slice(n.os, n.oe), solid = n.os < n.s || !n.k || !BINARY.includes(n.k), part = solid ? text : `(${text})`;
  if ("⊥⊤".includes(sym)) return put(n.os, n.oe, sym);
  if (!binary) { put(n.os, n.oe, sym + part); return choose(within(n.os, n.os + sym.length + part.length)); }
  const root = !n.up; put(n.os, n.oe, root ? `${part} ${sym} ` : `(${part} ${sym} )`);
  if (!root) { const p = input.selectionEnd - 1; input.setSelectionRange(p, p); mark(); }
}
function paren() { const [from, to] = range(), n = within(from, to); if (!n) return false; put(n.os, n.oe, `(${input.value.slice(n.os, n.oe)})`); choose(within(n.os, input.selectionEnd)); return true; }
function move(dir) {
  const [from, to] = range(), n = within(from, to); if (!n) return;
  if (dir == "up") { const whole = from == n.os && to == n.oe; if (whole && n.up) { inner.push(n); choose(n.up); } else choose(n); }
  if (dir == "down") { const back = inner.pop(); choose(back && back.up == n ? back : n.a[0] || n); }
  if (dir == "left" || dir == "right") { // the nearest part on that side
    const d = dir == "left" ? -1 : 1; let x = n; while (x.up && !x.up.a[x.up.a.indexOf(x) + d]) x = x.up;
    if (x.up) choose(x.up.a[x.up.a.indexOf(x) + d]);
  }
}
function edited() {
  const text = input.value; ast = null; inner = [];
  input.style.height = "auto"; input.style.height = Math.min(input.scrollHeight + 2, 110) + "px";
  const s = $("struct"); s.replaceChildren(); $("oops").replaceChildren();
  if (!text.trim()) $("oops").append(el("span", "cap", t.empty));
  else try { ast = parseFormula(text); s.append(braces(ast, text)); }
    catch (e) { if (!e.why) throw e; const c = text.slice(e.at).trim().split(/\s/)[0]; $("oops").append(el("span", "err", t.bad + t.errs[e.why] + " ")); if (c) $("oops").append(chip(c)); }
  document.querySelector("main").classList.toggle("stale", !!last && text.trim() != asked); // the answer below is for another formula
  mark(); follow();
}
function mark() {
  $("struct").querySelectorAll(".sel").forEach(x => x.classList.remove("sel"));
  const [from, to] = range(); chosen = from < to ? within(from, to) : null;
  if (chosen) chosen.el.classList.add("sel");
  $("only").disabled = !chosen || !chosen.up;
}
input.oninput = e => {
  if (!e.isComposing && e.inputType == "insertText") {
    const p = input.selectionStart, head = input.value.slice(0, p);
    for (const [re, sym] of TYPED) { const m = head.match(re); if (m) { const from = p - m[0].length; put(from, p, /\s$/.test(head.slice(0, from)) ? sym.trimStart() || " " : sym); return; } }
  }
  edited();
};
input.onpaste = e => { const x = e.clipboardData?.getData("text"); if (x) { e.preventDefault(); put(...range(), tidy(x)); } };
input.onkeydown = e => {
  if (e.isComposing) return;
  if (e.key == "Enter" && !e.shiftKey && !e.altKey) { e.preventDefault(); run(); }
  else if (e.shiftKey && !e.altKey && !e.metaKey && !e.ctrlKey && ast && (e.key == "ArrowLeft" || e.key == "ArrowRight")) { e.preventDefault(); extend(e.key == "ArrowRight" ? 1 : -1); }
  else if (e.key == "(" && input.selectionStart < input.selectionEnd && paren()) e.preventDefault();
};
let dragging = false;
input.addEventListener("pointerdown", e => { dragging = true; if (!e.shiftKey) input.setSelectionRange(input.selectionEnd, input.selectionEnd); }); // or the browser would move the selected text
input.ondragstart = e => e.preventDefault();
// the browser settles the selection after the button is released; with Alt it stays as it is
document.addEventListener("pointerup", e => { if (dragging) { dragging = false; if (!e.altKey) setTimeout(snap); } });
document.addEventListener("selectionchange", () => { if (document.activeElement == input) mark(); });
document.addEventListener("keydown", e => {
  if ($("dialog").open) return;
  if (e.key == "Escape") { if (busy) halt("stopped"); else $("side").classList.remove("open"); return; }
  if (!e.altKey || e.ctrlKey || e.metaKey) return;
  const k = KEYS.find(x => x && e.code == "Key" + x[1]), arrow = { ArrowUp: "up", ArrowDown: "down", ArrowLeft: "left", ArrowRight: "right" }[e.key];
  if (k) wrap(k[0]); else if (e.key == "Enter") only(); else if (arrow && document.activeElement == input) move(arrow); else return;
  e.preventDefault();
});
$("struct").onclick = e => { const b = e.target.closest(".brace"); if (b) { inner = []; choose(b.node); } };
$("struct").onmouseover = e => { $("struct").querySelectorAll(".over").forEach(x => x.classList.remove("over")); e.target.closest(".brace")?.classList.add("over"); };
$("struct").onmouseleave = () => $("struct").querySelectorAll(".over").forEach(x => x.classList.remove("over"));
function only() { if (!VIEWER && chosen?.up) load(input.value.slice(chosen.s, chosen.e)); }
function load(text) { $("side").classList.remove("open"); text = tidy(text); input.value = text; input.setSelectionRange(text.length, text.length); edited(); run(); }

// ---- Running the prover
function start() {
  if (VIEWER) return;
  worker = new Worker("worker.js");
  worker.onmessage = ({ data }) => { if (data.id != id) return; setBusy(false); done(data); };
  worker.onerror = () => { setBusy(false); done({ status: "broken" }); };
}
function halt(status) { id++; worker.terminate(); start(); setBusy(false); done({ status }); }
function setBusy(b) { busy = b; $("go").textContent = b ? t.stop : t.go; }
function run() {
  if (VIEWER) return;
  const text = input.value.trim(); if (busy) { worker.terminate(); start(); }
  if (!text || !ast) { setBusy(false); return input.focus(); }
  opened = -1; reset(text); setBusy(true); clear(); verdict("", t.running, []);
  history.replaceState(null, "", "#" + encodeURIComponent(text));
  worker.postMessage({ id: ++id, text, limit: 2e6 });
  const mine = id; clearTimeout(timer); timer = setTimeout(() => { if (busy && id == mine) halt("late"); }, 30000);
}
function reset(text) { asked = text; at = 0; zoom = 1; names = ""; outNames = "f"; tab = ""; last = null; }
// Results made by the Rust or OCaml program: JSON, one result per line
function openResult(i) {
  const r = results[i]; if (busy) { id++; worker.terminate(); start(); setBusy(false); }
  $("side").classList.remove("open"); opened = i; input.value = r.formula || tidy(r.input || "").trim(); reset(input.value); edited(); show(r); sidebar();
}
function openText(text) {
  let rs; try { rs = text.trim().startsWith("[") ? JSON.parse(text) : text.trim().split("\n").map(l => JSON.parse(l)); } catch {}
  if (!Array.isArray(rs) || !rs.length || !rs.every(r => r && typeof r.status == "string" && (r.status == "error" || typeof r.formula == "string"))) return verdict("no", t.badFile, []);
  results = rs; side = "results"; openResult(0);
}
$("file").onchange = async e => { const f = e.target.files[0]; e.target.value = ""; if (f) openText(await f.text()); };
document.addEventListener("dragover", e => { if (e.dataTransfer?.types.includes("Files")) e.preventDefault(); });
document.addEventListener("drop", async e => { const f = e.dataTransfer?.files[0]; if (f) { e.preventDefault(); openText(await f.text()); } });
function done(r) {
  if (r.status == "too_deep" || r.status == "broken") { worker.terminate(); start(); }
  if (["proved", "unprovable"].includes(r.status) || r.status in { too_deep: 1, late: 1, gave_up: 1 }) {
    const s = r.status == "proved" ? "y" : r.status == "unprovable" ? "n" : "", f = tidy(asked);
    store.set("history", [[f, s], ...store.get("history", []).filter(x => x[0] != f)].slice(0, 60));
  }
  show(r); sidebar();
}
function clear() { $("viewbar").hidden = true; $("tools").replaceChildren(); $("canvas").replaceChildren(); $("info").replaceChildren(); follow(); }
function verdict(cls, title, lines, acts = []) {
  const v = $("verdict"), a = el("div", "acts"); v.className = cls; v.replaceChildren(el("strong", "", title), ...lines.map(l => el("span", "", l)), a); a.append(...acts);
}
function copier(label, text) { const b = btn(label, async () => { try { await navigator.clipboard.writeText(text()); } catch { return prompt(label, text()); } b.textContent = t.copied; setTimeout(() => b.textContent = label, 1500); }); return b; }
function show(r) {
  last = r; clear(); steps = []; document.querySelector("main").classList.toggle("stale", input.value.trim() != asked);
  if (r.status == "error") return verdict("no", t.bad + r.message, []);
  if (r.status == "broken") return verdict("no", t.broken, []);
  const share = [copier(t.link, () => (VIEWER ? SITE : location.href.split("#")[0]) + "#" + encodeURIComponent(asked))], why = { too_deep: t.deep, late: t.late, stopped: t.stoppedMsg, gave_up: t.gaveMsg }[r.status];
  if (why) { verdict("", r.status == "stopped" ? t.stopped : t.gave, [why, t.why0], share); return views(["more"]); }
  const calls = t.calls(r.calls, r.ms);
  if (r.status == "unprovable") { verdict("no", t.unprov, [t.notSure, calls], share); return views(["model", "ledger", ...(r.trace ? ["derived"] : [])]); }
  if (r.proof) (function walk(p, d, up) { p.up = up; p.n = steps.push([p, d]) - 1; p.kids.forEach(k => walk(k, p.kids.length > 1 ? d + 1 : d, p)); p.size = steps.length - p.n; })(r.proof, 0, null);
  if (r.trace && r.formula.length > 160) outNames = "l";
  // name what becomes known, in the order of the lines
  hnames = new Map(); for (const [p] of steps) for (const k of p.kids) for (const [w, x] of gains(p, k)) { const key = p.n + " " + w + " " + x; if (!hnames.has(key)) hnames.set(key, "h" + (hnames.size + 1)); }
  // long proofs start folded
  folded = new Set(steps.length > 60 ? steps.filter(([p]) => p.up?.kids.length > 1 && !(p.up.rule == "⊃L" && p.up.kids[1] == p)).map(([p]) => p.n) : []);
  verdict("yes", t.proved, [...(r.proof ? [t.steps(steps.length)] : [r.checked === false ? t.unchecked : t.big]), calls], [copier(t.tex, () => r.proof && steps.length <= 250 ? proofTeX(r.proof) : toTeX(r.formula)), ...share]);
  views([...(r.proof ? ["proof"] : []), "ledger", ...(r.trace ? ["derived"] : [])]);
}
function views(have) {
  if (!have.includes(tab)) tab = have[0];
  $("viewbar").hidden = false;
  $("tabs").replaceChildren(...have.map(k => { const b = btn(t.tabs[k], () => { tab = k; views(have); $("tabs").children[have.indexOf(k)].focus(); }); b.setAttribute("aria-pressed", k == tab); return b; }));
  $("tools").replaceChildren(); $("canvas").replaceChildren(); $("info").replaceChildren(); follow();
  ({ proof, model, derived, ledger, more })[tab]();
}
function seg(options, now, set) { const s = el("span", "seg"); for (const [k, text] of options) { const b = btn(text, () => set(k)); b.setAttribute("aria-pressed", k == now); s.append(b); } return s; }

// ---- Proof tree
const uniq = l => [...new Set(l)];
// other worlds ⊢ everywhere ⊢ this world ⊢ goal; `old(world, formula)` tells what was there one step below
function sequent(tag, others, global, here, goal, old) {
  const e = el(tag, "sq"); if (tag == "button") e.type = "button";
  const part = (cls, fs, w) => { const x = el("span", cls); if (!fs.length) x.append("·"); fs.forEach((f, i) => { if (i) x.append(", "); x.append(old && !old(w, f) ? el("span", "new", f) : f); }); return x; };
  others.forEach(([n, fs], i) => { if (i) e.append("; "); const x = part("o", fs, n); x.prepend("{"); x.append("}"); if (n != null) x.append(el("sub", "", n)); e.append(x); });
  if (!others.length) e.append(el("span", "o", "·"));
  e.append(el("span", "t", "⊢"), part("g", global, "all"), el("span", "t", "⊢"), part("h", here[1], here[0]), el("span", "t", "⊢"), goal);
  return e;
}
function inference(premises, rule, conclusion) {
  const d = el("div", "inf"), line = el("div", "rule"); line.append(ruleLink(rule));
  if (premises.length) { const p = el("div", "prem"); p.append(...premises); d.append(p); }
  d.append(line, conclusion); return d;
}
function proof() {
  const tr = last.trace, big = steps.length > 250, asTree = shape == "tree" && !big, c = $("canvas"), labels = tr && new Map(tr.parts.map((p, i) => [p[0], label(i)]));
  const draw = mode => {
    const f = x => mode == "l" && labels.get(x) || x;
    const has = (p, w, x) => w == "all" ? p.global.includes(x) : p.worlds.some(([v, fs]) => v == w && fs.includes(x));
    const node = p => {
      const back = new Map(), g = l => uniq(l).map(x => { back.set(f(x), x); return f(x); });
      const o = p.worlds.filter(w => w[0] != p.here).map(([w, fs]) => [w, g(fs)]), h = p.worlds.find(w => w[0] == p.here);
      const b = sequent("button", o, g(p.global), [h[0], g(h[1])], f(p.goal), (w, x) => !p.up || has(p.up, w, back.get(x)));
      b.dataset.n = p.n; b.onclick = () => pick(p.n);
      return inference(p.kids.map(node), p.rule, b);
    };
    const d = el("div", "tree"); d.append(node(last.proof)); d.style.zoom = zoom; c.replaceChildren(d); return d;
  };
  let mode = labels ? names || "f" : "f";
  if (asTree) { const d = draw(mode); if (!names && labels && zoom == 1 && c.scrollWidth > c.clientWidth + 4) draw(mode = names = "l"); if (at == 0 && zoom == 1) { zoom = fitted(); if (zoom < .6) zoom = 1; c.firstChild.style.zoom = zoom; } center(); }
  else outline(x => outNames == "l" && labels?.get(x) || x);
  const tools = [], redo = () => { $("tools").replaceChildren(); proof(); };
  if (!asTree && sections.size) tools.push(btn(t.unfold, () => { folded.clear(); redo(); }, "quiet"), btn(t.fold, () => { folded = new Set(sections.keys()); redo(); }, "quiet"));
  if (!asTree) { const b = btn(t.known, () => { known = !known; redo(); }, "quiet"); b.setAttribute("aria-pressed", known); tools.push(b); }
  if (labels) tools.push(seg([["f", t.asF], ["l", t.asL]], asTree ? mode : outNames, k => { if (asTree) names = k; else outNames = k; redo(); }));
  if (!big) tools.push(seg([["outline", t.asOutline], ["tree", t.asTree]], shape, k => { shape = k; redo(); }));
  if (asTree) tools.push(seg([["-", "−"], ["fit", t.fit], ["+", "+"]], "", k => {
    if (k == "fit") zoom = fitted(); else zoom = Math.max(.3, Math.min(2, zoom * (k == "+" ? 1.2 : 1 / 1.2)));
    c.firstChild.style.zoom = zoom; center();
  }));
  $("tools").append(...tools); pick(Math.min(at, steps.length - 1), true);
}
// The zoom at which the whole tree is in view
function fitted() {
  const c = $("canvas"), d = c.firstChild, s = getComputedStyle(c), px = x => parseFloat(s[x]); d.style.zoom = 1;
  return Math.max(.3, Math.min(1, (c.clientWidth - px("paddingLeft") - px("paddingRight")) / d.firstChild.offsetWidth, (c.clientHeight - px("paddingTop") - px("paddingBottom")) / d.firstChild.offsetHeight));
}
// The proof as a foldable outline. A step with one premise goes on at the same depth;
// goals that must be shown separately become sections.
function gains(p, k) {
  const out = k.global.filter(f => !p.global.includes(f)).slice(0, 1).map(f => ["all", f]);
  for (const [w, fs] of k.worlds) { const old = p.worlds.find(x => x[0] == w)?.[1] || []; uniq(fs).forEach(f => { if (!old.includes(f)) out.push([w, f]); }); }
  return out;
}
// The step that made a hypothesis known, or null
function origin(p, w, f) { const has = x => w == "all" ? x.global.includes(f) : x.worlds.some(([v, fs]) => v == w && fs.includes(f)); let x = p; while (x.up && has(x.up)) x = x.up; return x.up; }
// Does step p use this hypothesis? What is true everywhere counts as used there.
const uses = (p, w, f) => p.on && p.on[1] == f && (w == p.on[0] || w == "all" && !p.worlds.find(x => x[0] == p.on[0])[1].includes(f));
const places = p => [...(p.global.length ? [["all", uniq(p.global)]] : []), ...p.worlds.filter(([w, fs]) => fs.length).map(([w, fs]) => [w, uniq(fs)])];
const nameOf = (p, w, f) => { const o = origin(p, w, f); return o ? hnames.get(o.n + " " + w + " " + f) : ""; };
const onWorld = p => p.worlds.find(x => x[0] == p.on[0])[1].includes(p.on[1]) ? p.on[0] : "all";
// A @ w, the notation of modal calculi for distributed programs; what is global is marked Δ
const place = w => w == "all" ? "Δ" : "@ " + t.world(w), spot = w => el("span", "spot" + (w == "all" ? " g" : ""), place(w));
function outline(f) {
  const c = $("canvas"), top = el("div", "out"), hd = el("div", "line cols"), many = steps.some(([p]) => p.worlds.length > 1); sections = new Map();
  const name = x => el("span", "h", x), math = x => el("span", "math", f(x));
  const judge = p => { const x = el("span", "pair"); x.append(math(p.goal)); if (many) x.append(spot(p.here)); return x; };
  // what a rule introduces: name : formula @ world
  const added = (p, k) => gains(p, k).map(([w, x]) => { const g = el("span", "pair"); g.append(name(hnames.get(p.n + " " + w + " " + x)), el("span", "spot", ":"), chip(f(x), w == "all" ? "g" : "")); if (many || w == "all") g.append(spot(w)); return g; });
  const row = (p, k, before) => {
    const b = el("div", "step"), goal = el("span", "aim"), how = el("span", "how"), d = el("div", "line"), a = ruleLink(p.rule), args = el("span", "pair"); b.dataset.n = p.n; b.tabIndex = 0; b.onclick = () => pick(p.n); a.tabIndex = -1; a.onclick = e => e.stopPropagation();
    if (before && before.goal == p.goal && before.here == p.here) goal.classList.add("same");
    goal.append(judge(p)); args.append(a);
    if (p.on) { const h = name(nameOf(p, onWorld(p), p.on[1])); h.title = p.on[1]; args.append(h); }
    if (p.rule == "□R" || p.rule == "◇R") args.append(spot(p.kids[0].here));
    how.append(args); if (k) { const got = added(p, k); if (got.length && p.on) how.append(el("span", "spot", "⟶")); how.append(...got); } if (!p.kids.length) how.append(el("span", "ok", "✓"));
    b.append(goal, how); d.append(el("span", "lno", p.n + 1), b); if (!known || !places(p).length) return d;
    const list = el("div", "known"), both = el("div");
    for (const [w, fs] of places(p)) for (const x of uniq(fs)) { const y = el("span", "pair" + (uses(p, w, x) ? " used" : "")); y.append(name(nameOf(p, w, x)), el("span", "spot", ":"), math(x)); if (many || w == "all") y.append(spot(w)); list.append(y); }
    both.append(d, list); return both;
  };
  const section = (box, p, k, title) => {
    const d = el("div", "sec"), inner = el("div", "in"), h = btn("", () => { toggle(!folded.has(k.n)); pick(k.n, true); }, "head"), mark = el("i"), got = added(p, k);
    h.dataset.h = k.n; h.append(mark, el("span", "name", title), ...got); if (!got.length) h.append(judge(k)); h.append(el("small", "count", t.steps(k.size)));
    const toggle = shut => { if (shut) folded.add(k.n); else folded.delete(k.n); inner.hidden = shut; mark.textContent = shut ? "▸" : "▾"; h.setAttribute("aria-expanded", !shut); if (!shut && !inner.firstChild) chain(inner, k, p); };
    sections.set(k.n, toggle); d.append(h, inner); box.append(d); toggle(folded.has(k.n));
  };
  const chain = (box, p, before) => {
    for (; ;) {
      const [a, b] = p.kids, use = p.rule == "⊃L"; box.append(row(p, use ? b : b ? null : a, before));
      if (!a) return;
      if (use) section(box, p, a, t.subgoal);
      else if (b) { [a, b].forEach((k, i) => section(box, p, k, (p.rule == "∨L" ? t.caseN : t.partN)(i + 1))); return; }
      before = p; p = use ? b : a;
    }
  };
  const cap = el("div", "caps"); cap.append(el("span", "", t.goal), el("span", "", t.rule)); hd.append(el("span", "lno"), cap);
  top.append(hd); chain(top, last.proof); c.replaceChildren(top);
}
// Open the sections around a step
function reveal(p) { const up = []; for (let x = p; x; x = x.up) up.unshift(x.n); for (const n of up) if (folded.has(n) && n != p.n) sections.get(n)?.(false); }
function center() { const c = $("canvas"), b = c.querySelector('[data-n="0"]').getBoundingClientRect(), r = c.getBoundingClientRect(); c.scrollTop = c.scrollHeight; c.scrollLeft += b.left + b.width / 2 - r.left - r.width / 2; }
const paper = () => shape == "tree" && steps.length <= 250;
function pick(i, quiet) {
  if (!paper()) reveal(steps[i][0]);
  at = i; const [p] = steps[i], s = $("info"), was = document.activeElement?.dataset?.nav, on = new Set(); for (let x = p; x; x = x.up) on.add(x.n);
  $("canvas").querySelectorAll("[data-n]").forEach(b => { const n = +b.dataset.n; b.setAttribute("aria-current", n == i); b.closest(".inf")?.classList.toggle("path", on.has(n)); if (n == i && !quiet) b.scrollIntoView({ block: "nearest", inline: "nearest" }); });
  const nav = el("div", "nav"), back = btn(t.prev, () => pick(i - 1)), next = btn(t.next, () => pick(i + 1));
  back.dataset.nav = "p"; next.dataset.nav = "n"; back.disabled = i == 0; next.disabled = i == steps.length - 1;
  nav.append(back, next, el("span", "", t.of(i + 1, steps.length)));
  // the proof state, as in Lean and Rocq: assumptions, then the goal
  const box = el("div", "state"), many = p.worlds.length > 1, group = (cap, cls, w, fs) => {
    const d = el("div", "place " + cls); if (cap) d.append(cap); if (!fs.length) d.append(el("div", "none", t.none));
    for (const f of uniq(fs)) {
      const o = origin(p, w, f), r = el("div", "hyp" + (uses(p, w, f) ? " used" : "")), h = btn(nameOf(p, w, f), () => pick(o.n), "h"); h.title = t.from(o.n + 1);
      r.append(h, el("span", "math", f)); if (uses(p, w, f)) r.append(tag(t.used)); else if (o == p.up) r.append(tag(t.fresh)); d.append(r);
    }
    return d;
  };
  const head = (x, note) => { const d = el("div", "cap"); d.append(el("span", "math", x)); if (note) d.append(tag(note)); return d; };
  if (p.global.length) box.append(group(head("Δ", t.global), "g", "all", p.global));
  p.worlds.forEach(([w, fs]) => { if (w == p.here || fs.length) box.append(group(many || p.global.length ? head(t.world(w), w == p.here && many ? t.current : "") : null, w == p.here ? "here" : "", w, fs)); });
  const goal = el("div", "aimbox"); goal.append(el("span", "turn", "⊢"), el("div", "goal", p.goal)); if (many) goal.append(spot(p.here));
  s.replaceChildren(nav, el("h2", "", t.assumptions), box, el("h2", "", t.goal), goal, el("h2", "", t.rule), ruleLine(p.rule), el("p", "cap", paper() ? t.proofHelp : t.outlineHelp)); if ((paper() ? names : outNames) == "l") nameList(s);
  if (was) s.querySelector(`[data-nav=${was}]:not(:disabled)`)?.focus();
  follow();
}
function ruleLine(rule) {
  const p = el("div", "schema"), a = ruleLink(rule); a.append(el("span", "word", " " + (RULES[rule]?.[lang == "ko" ? 2 : 1] ?? ""))); p.append(a);
  const line = ([o, g, h, goal]) => { const q = el("span", "sq"); q.append(el("span", "o", o), el("span", "t", "⊢"), el("span", "g", g), el("span", "t", "⊢"), el("span", "h", h), el("span", "t", "⊢"), goal); return q; };
  for (const [up, down] of FIGURES[rule] || []) p.append(inference(up.map(line), rule, line(down)));
  return p;
}
$("canvas").onkeydown = e => {
  if (e.altKey || !(e.key.startsWith("Arrow") || e.key == "Enter")) return;
  const here = e.target; if (here.classList.contains("step") && e.key == "Enter") return here.click();
  if (here.classList.contains("car")) { const shut = here.getAttribute("aria-expanded") == "false"; if (e.key == (shut ? "ArrowRight" : "ArrowLeft")) { e.preventDefault(); here.click(); } return; }
  if (tab != "proof") return;
  if (!paper()) {
    if (!here.matches(".step, .head")) return; e.preventDefault();
    const all = [...$("canvas").querySelectorAll(".step, .head")].filter(b => b.offsetParent), k = all.indexOf(here), open = here.getAttribute("aria-expanded"); let to;
    if (e.key == "ArrowRight" && open == "false" || e.key == "ArrowLeft" && open == "true") return here.click();
    if (e.key == "ArrowLeft") to = here.closest(".in")?.previousElementSibling || (here.matches(".head") ? here.closest(".sec").parentElement.closest(".in")?.previousElementSibling : null);
    else to = all[k + (e.key == "ArrowUp" ? -1 : 1)];
    if (to) { pick(+(to.dataset.n ?? to.dataset.h), true); to.focus(); to.scrollIntoView({ block: "nearest" }); }
    return;
  }
  if (here.dataset.n == null) return;
  const p = steps[at][0]; let q; e.preventDefault();
  if (e.key == "ArrowUp") q = p.kids[0]; else if (e.key == "ArrowDown") q = p.up;
  else { const d = e.key == "ArrowLeft" ? -1 : 1; let x = p; while (x.up && !x.up.kids[x.up.kids.indexOf(x) + d]) x = x.up; q = x.up?.kids[x.up.kids.indexOf(x) + d]; }
  if (q) { pick(q.n); $("canvas").querySelector(`[data-n="${q.n}"]`).focus(); }
};
// Show in the editor which part is the goal now
function follow() {
  $("struct").querySelectorAll(".goal").forEach(x => x.classList.remove("goal"));
  if (tab != "proof" || !last?.trace || !steps.length || !ast || input.value.trim() != asked) return;
  const i = last.trace.parts.findIndex(p => p[0] == steps[at][0].goal);
  $("struct").querySelectorAll(".brace").forEach(b => b.classList.toggle("goal", b.node.id == i));
}
function proofTeX(p) {
  const set = l => uniq(l).map(toTeX).join(", ") || "\\cdot", rules = { "∨R₁": "{\\vee}R_1", "∨R₂": "{\\vee}R_2" }, out = ["% \\usepackage{amssymb,bussproofs}", "\\begin{prooftree}"];
  (function go(p) {
    p.kids.forEach(go); if (!p.kids.length) out.push("\\AxiomC{}");
    const o = p.worlds.filter(w => w[0] != p.here).map(([w, fs]) => `\\{${set(fs)}\\}_{${w}}`).join("; ") || "\\cdot", h = p.worlds.find(w => w[0] == p.here)[1];
    out.push(`\\RightLabel{$${rules[p.rule] || (p.rule == "Id" ? "\\mathsf{Id}" : `{${toTeX(p.rule[0])}}${p.rule.slice(1)}`)}$}`, `\\${p.kids.length > 1 ? "BinaryInfC" : "UnaryInfC"}{$${o} \\vdash ${set(p.global)} \\vdash ${set(h)} \\vdash ${toTeX(p.goal)}$}`);
  })(p); return [...out, "\\end{prooftree}"].join("\n");
}

// ---- Other views
function nameList(s) { if (!last?.trace) return; const d = el("div", "names"); last.trace.parts.forEach((p, i) => { const x = el("div"); x.append(el("i", "", label(i)), el("span", "", p[0])); x.title = p[0]; d.append(x); }); s.append(d); }
function note(...ps) { $("info").append(...ps.filter(Boolean).map(x => el("p", "", x))); }
function world(cap, items, cls, none) { const w = el("div", "world " + cls); w.append(el("div", "cap math", cap)); if (!items.length) w.append(el("div", "none", none)); items.forEach(f => w.append(el("div", "f", f))); return w; }
function model() {
  const m = last.model; if (!m) return note(m === null ? t.noModel : t.noModelHere);
  note(t.modelText, m.stages > 1 && t.stagesText);
  for (let i = 0; i < m.stages; i++) {
    const d = el("div", "stage"), ws = el("div", "worlds"); if (m.stages > 1) d.append(el("div", "cap math", t.state(i, m.order.filter(o => o[0] == i).map(o => o[1]))));
    m.points.forEach(([st, w], k) => { if (st != i) return; const bad = k == m.fails; ws.append(world(t.world(w + 1) + (bad ? " ⊮" : ""), m.atoms.filter(a => a[1].includes(k)).map(a => a[0]), bad ? "bad" : "", t.none)); });
    d.append(ws); $("canvas").append(d);
  }
}
// The parts that can turn up as hypotheses
function hypotheses(tr) {
  const hyp = new Set(), seen = new Set();
  const goal = i => { if (seen.has(i)) return; seen.add(i); const [, k, a] = tr.parts[i]; if (k == "⊃") { add(a[0]); goal(a[1]); } else a.forEach(goal); };
  const add = i => { if (hyp.has(i)) return; hyp.add(i); for (const [twigs, k, a] of tr.rules[i]) { twigs.forEach(goal); if (k != "Id") a.forEach(add); } };
  goal(0); return [...hyp].sort((x, y) => x - y);
}
function derived() {
  const tr = last.trace; note(t.derivedText, t.derivedPaper); nameList($("info"));
  const hyps = hypotheses(tr), f = i => tr.parts[i][0], draw = () => { $("tools").replaceChildren(seg([["outline", t.asTable], ["tree", t.asTree]], shape, k => { shape = k; draw(); })); $("canvas").replaceChildren(!hyps.length ? el("p", "", t.noRules) : shape == "tree" ? asRules() : asTable()); };
  // one row for each big step: what is needed first, and what is known afterwards
  const asTable = () => {
    const tb = el("table", "table"), head = el("tr"); t.ruleCols.forEach(x => head.append(el("th", "", x))); tb.append(head);
    const one = (i, cls, where) => { const x = el("span", "pair"); x.append(chip(f(i), cls)); if (where) x.append(el("span", "spot" + (where == "Δ" ? " g" : ""), where)); return x; };
    for (const h of hyps) for (const [twigs, k, a] of tr.rules[h]) {
      const r = el("tr"), c = [el("td"), el("td"), el("td")]; c[0].append(one(h, "")); if (twigs.length) twigs.forEach(x => { const y = one(x, ""); y.prepend(el("span", "spot", "⊢")); c[1].append(y); });
      if (k == "Id") { const y = one(a[0], ""); y.prepend(ruleLink("Id"), el("span", "spot", "⊢")); c[2].append(y); } else if (k == "⊥L") c[2].append(ruleLink("⊥L"));
      else if (k == "∨L") c[2].append(one(a[0], "h"), el("span", "spot bar", "|"), one(a[1], "h"));
      else c[2].append(one(a[0], k == "□L" ? "g" : "", k == "□L" ? "Δ" : "@ " + t.newW));
      r.append(...c); tb.append(r);
    }
    return tb;
  };
  // the rules in the notation of the paper, symbols only
  const asRules = () => {
    const all = el("div", "rules"), line = (cap, G, D, C, goal) => { const d = el("div"); if (cap) d.append(el("span", "cap", cap)); const q = el("span", "sq"); q.append(el("span", "o", G), el("span", "t", "⊢"), el("span", "g", D), el("span", "t", "⊢"), el("span", "h", C), el("span", "t", "⊢"), goal); d.append(q); return d; };
    for (const h of hyps) for (const [twigs, k, a] of tr.rules[h]) {
      const own = `Γ, ${label(h)}`, up = twigs.map(x => line(t.twig, "G", "Δ", own, label(x)));
      if (k == "∨L") a.forEach(x => up.push(line(t.trunk, "G", "Δ", `${own}, ${label(x)}`, "M")));
      if (k == "□L") up.push(line(t.trunk, "G", `Δ, ${label(a[0])}`, own, "M"));
      if (k == "◇L") up.push(line(t.trunk, `G; {${label(a[0])}}`, "Δ", own, "M"));
      all.append(inference(up, k, line("", "G", "Δ", own, k == "Id" ? label(a[0]) : "M")));
    }
    return all;
  };
  draw();
}
function ledger() {
  const tr = last.trace; note(t.ledgerText); if (!tr) return $("canvas").append(el("p", "", t.noLedger));
  const long = tr.parts.some(p => p[0].length > 14), f = i => long ? label(i) : tr.parts[i][0], tb = el("table", "log"), body = el("tbody"), open = [], shut = new Set(), head = el("tr"), th = el("thead");
  const step = Math.min(16, 110 / Math.max(1, ...tr.steps.map(x => x[0]))); // deep searches indent less, so the column keeps its width
  t.cols.forEach(c => head.append(el("th", "", c))); th.append(head); tb.append(th, body);
  const hide = () => { let under = Infinity; tr.steps.forEach(([d], i) => {
    const row = body.children[i], b = row.querySelector(".car"); row.hidden = d > under; if (d <= under) under = shut.has(i) ? d : Infinity;
    if (b) { b.textContent = shut.has(i) ? "▸" : "▾"; b.setAttribute("aria-expanded", !shut.has(i)); } }); };
  tr.steps.forEach(([d, why, g, ws, h, goal, end], i) => {
    open[d] = i; const row = el("tr"), via = el("td"), pair = el("span", "pair"), name = why[0] == "right" ? why[1] : `${t[why[0]]} ${why[0] == "start" ? "" : f(why[1])}`;
    if (why[0] == "right") pair.append(ruleLink(why[1])); else { pair.append(tag(t[why[0]])); if (why[0] != "start") pair.append(el("span", "math", f(why[1]))); }
    via.append(pair); via.style.paddingLeft = 10 + d * step + "px";
    if (tr.steps[i + 1]?.[0] > d) { const b = btn("▾", () => { shut.has(i) ? shut.delete(i) : shut.add(i); hide(); }, "car"); b.setAttribute("aria-expanded", true); b.setAttribute("aria-label", name); via.prepend(b); }
    const q = el("td"), e = el("td", /yes|hand/.test(end[0]) ? "y" : "n"); q.append(sequent("span", ws.map(w => [null, w.map(f)]), g.map(f), [null, h.map(f)], f(goal)));
    if (end[0] == "loop") { const to = open[end[1]]; e.append(btn(t.loop(to + 1), () => { shut.clear(); hide(); [...body.children].forEach((x, k) => x.classList.toggle("mark", k == to || k == i)); body.children[to].scrollIntoView({ block: "nearest" }); })); }
    else e.textContent = t.ends[end[0]];
    row.append(el("td", "", i + 1), via, q, e); body.append(row);
  });
  if (tr.steps.length > 1) $("tools").append(btn(t.unfold, () => { shut.clear(); hide(); }, "quiet"), btn(t.fold, () => { tr.steps.forEach((x, i) => { if (i && tr.steps[i + 1]?.[0] > x[0]) shut.add(i); }); hide(); }, "quiet"));
  if (tr.steps.length > 120) { tr.steps.forEach((x, i) => { if (x[0] > 2 && tr.steps[i + 1]?.[0] > x[0]) shut.add(i); }); hide(); } // long records start folded
  $("canvas").append(tb); if (long) nameList($("info"));
}
// How to go on with the command-line version
function more() {
  const s = $("canvas"), f = asked.replace(/\s+/g, " ").replace(/'/g, ""), a = el("a", "", "github.com/hcpark0121/is5"); a.href = "https://github.com/hcpark0121/is5";
  s.append(el("h2", "", t.moreTitle), el("p", "", t.moreText), a);
  for (const [cap, text] of [[t.inst, "cargo install --git https://github.com/hcpark0121/is5 is5"], [t.cli, `echo '${f}' | is5 -t`]]) { const d = el("div", "cmd"), h = el("div"); h.append(el("span", "cap", cap), copier(t.copy, () => text)); d.append(h, el("pre", "", text)); s.append(d); }
}

// ---- Side list and frame
function sidebar() {
  const s = $("side"), tabs = el("div", "sidetabs under"), now = tidy(input.value), row = (f, cls, mark, text) => { const li = el("li"), b = btn("", () => load(f)); b.append(el("span", "math", f)); if (text) b.append(el("small", mark, text)); b.setAttribute("aria-current", f == now && opened < 0); li.append(b); return li; };
  for (const k of [...(results.length ? ["results"] : []), ...(VIEWER ? [] : ["examples", "history"])]) { const b = btn(t[k], () => { side = k; sidebar(); }); b.setAttribute("aria-pressed", k == side); tabs.append(b); }
  const top = s.scrollTop; s.replaceChildren(tabs);
  const answer = r => r.status == "proved" ? t.proved : r.status == "unprovable" ? t.unprov : r.status == "error" ? r.message : t.gave;
  if (side == "results") {
    const ul = el("ul"); ul.append(...results.map((r, i) => { const li = row(r.formula || r.input || "", "", r.status == "proved" ? "y" : r.status == "unprovable" || r.status == "error" ? "n" : "", answer(r)), b = li.firstChild; b.onclick = () => openResult(i); b.setAttribute("aria-current", i == opened); return li; })); s.append(ul);
  }
  else if (side == "examples") for (const g of EXAMPLES) { const ul = el("ul"); ul.append(...g.items.map(([f, en, ko]) => row(f, "", "", lang == "ko" ? ko : en))); s.append(el("h2", "", g[lang]), ul); }
  else {
    const h = store.get("history", []), ul = el("ul"); if (!h.length) return s.append(el("p", "", t.noHistory));
    ul.append(...h.map(([f, m]) => row(f, "", m, m == "y" ? t.proved : m == "n" ? t.unprov : t.gave))); s.append(ul, btn(t.clear, () => { store.set("history", []); sidebar(); }, "clear"));
  }
  s.scrollTop = top;
}
function help() {
  const d = $("dialog"), tb = el("table"), f = el("form"), x = el("button", "", t.close); f.method = "dialog"; f.append(x);
  for (const [k, text] of t.keyRows) { const r = el("tr"), c = el("td"); k.split("  ").forEach((q, i) => { if (i) c.append(" "); c.append(el("kbd", "", keyName(q))); }); r.append(c, el("td", "", text)); tb.append(r); }
  d.replaceChildren(el("h2", "", t.keysTitle), tb, el("p", "", t.typeRow), f); d.showModal();
}
function render() {
  t = T[lang]; document.documentElement.lang = lang; document.title = t.title;
  document.querySelectorAll("[data-t]").forEach(e => e.textContent = t[e.dataset.t]);
  $("lang").textContent = t.other; input.setAttribute("aria-label", t.input); setBusy(busy);
  const pad = $("pad"), one = btn(t.only, only, "word"); one.id = "only"; one.title = keyName("Alt+Enter");
  pad.replaceChildren(...KEYS.map(k => { if (!k) return el("span", "gap"); const b = btn("", () => wrap(k[0])); b.append(el("b", "", k[0]), el("small", "", keyName(`Alt+${k[1]}`))); b.setAttribute("aria-label", k[0]); b.onmousedown = e => e.preventDefault(); return b; }), el("span", "gap"), one);
  one.onmousedown = e => e.preventDefault();
  const st = btn(t.struct, () => { showStruct = !showStruct; $("struct").hidden = !showStruct; st.setAttribute("aria-pressed", showStruct); }, "word quiet"); st.setAttribute("aria-pressed", showStruct); $("struct").hidden = !showStruct; pad.append(st);
  edited(); sidebar(); if (last) { const keep = at; show(last); if (steps.length && tab == "proof") pick(keep, true); }
}
$("form").onsubmit = e => { e.preventDefault(); if (busy) halt("stopped"); else run(); };
$("help").onclick = help; $("load").onclick = () => $("file").click(); $("open").onclick = () => $("side").classList.toggle("open");
$("lang").onclick = () => { lang = lang == "en" ? "ko" : "en"; store.set("language", lang); render(); };
document.body.classList.toggle("viewer", VIEWER); input.readOnly = VIEWER;
start(); render();
if (VIEWER) openResult(0); else { try { input.value = tidy(decodeURIComponent(location.hash.slice(1))); } catch {} input.value ||= EXAMPLES[0].items[0][0]; render(); run(); }
