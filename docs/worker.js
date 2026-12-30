// Runs the prover off the main thread, so that a long search can be stopped.
let ready = fetch("is5.wasm").then(r => { if (!r.ok) throw Error(r.status); return r.arrayBuffer(); })
  .then(b => WebAssembly.instantiate(b, {})).then(m => m.instance.exports);
onmessage = async ({ data: { id, text, limit } }) => {
  try {
    const e = await ready;
    const b = new TextEncoder().encode(text), p = e.alloc(b.length);
    new Uint8Array(e.memory.buffer, p, b.length).set(b);
    const t = performance.now(), r = e.answer(p, b.length, limit), ms = performance.now() - t;
    const n = new DataView(e.memory.buffer).getUint32(r, true);
    const out = JSON.parse(new TextDecoder().decode(new Uint8Array(e.memory.buffer, r + 4, n)));
    e.dealloc(p, b.length); e.dealloc(r, n + 4);
    postMessage({ id, ms, ...out });
  } catch (x) {
    postMessage({ id, status: x instanceof RangeError || x instanceof WebAssembly.RuntimeError ? "too_deep" : "broken", message: String(x) });
  }
};
