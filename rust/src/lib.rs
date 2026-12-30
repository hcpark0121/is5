//! IS5: intuitionistic modal logic with □ (everywhere) and ◇ (somewhere).
pub mod check;
pub mod formula;
pub mod model;
pub mod search;

use check::{Term, Tree};
use formula::Fm;
use search::{Answer, Solver};

pub enum Verdict {
    /// The proof has passed `check_shared`. If it has at most `max_tree` steps as a tree it was also
    /// unfolded and passed the checker in `check.rs`; otherwise this is `None`. The number is its tree size.
    Proved(Option<(Term, Tree)>, u64),
    Unprovable,
    GaveUp,
}

/// Search, then check the proof. A rejected proof is a bug, so it panics.
pub fn decide(f: &Fm, limit: u64, max_tree: u64) -> (Verdict, u64) {
    let (a, calls) = Solver::new(f, limit).solve();
    (match a {
        Answer::Unprovable => Verdict::Unprovable,
        Answer::GaveUp => Verdict::GaveUp,
        Answer::Proved(p) => {
            p.check_shared().unwrap_or_else(|e| panic!("rejected a proof of {f}: {e}"));
            if p.size() > max_tree { return (Verdict::Proved(None, p.size()), calls) }
            let t = p.term();
            let tree = check::run(f, &t).unwrap_or_else(|e| panic!("checker rejected a proof of {f}: {e}"));
            Verdict::Proved(Some((t, tree)), p.size())
        }
    }, calls)
}

fn quote(s: &str) -> String {
    let mut o = String::from("\"");
    for c in s.chars() {
        match c {
            '"' => o.push_str("\\\""),
            '\\' => o.push_str("\\\\"),
            c if (c as u32) < 32 => o.push_str(&format!("\\u{:04x}", c as u32)),
            c => o.push(c),
        }
    }
    o + "\""
}
fn list(x: impl Iterator<Item = String>) -> String { format!("[{}]", x.collect::<Vec<_>>().join(",")) }

fn tree_json(t: &Tree) -> String {
    let s = &t.state;
    let ctx = |l: &Vec<Fm>| list(l.iter().map(|f| quote(&f.pretty())));
    format!("{{\"rule\":{},\"here\":{},\"goal\":{},\"global\":{},\"worlds\":{},\"on\":{},\"kids\":{}}}", quote(t.rule), s.here,
        quote(&s.goal.pretty()), ctx(&s.global), list(s.worlds.iter().map(|(w, l)| format!("[{w},{}]", ctx(l)))),
        t.on.as_ref().map_or("null".into(), |(w, f)| format!("[{w},{}]", quote(&f.pretty()))), list(t.kids.iter().map(tree_json)))
}

/// Everything the web page needs, as JSON.
pub fn answer_json(input: &str, limit: u64) -> String { answer_json_up_to(input, limit, 4000) }
/// Proofs of more than `max_tree` steps are left out.
pub fn answer_json_up_to(input: &str, limit: u64, max_tree: u64) -> String {
    let f = match formula::parse(input) {
        Ok(f) => f,
        Err(e) => return format!("{{\"status\":\"error\",\"message\":{},\"input\":{}}}", quote(&e), quote(input)),
    };
    let (v, calls) = decide(&f, limit, max_tree);
    result_json(&f, &v, calls, max_tree)
}
/// The JSON for an answer already found.
pub fn result_json(f: &Fm, v: &Verdict, calls: u64, max_tree: u64) -> String {
    let head = |s: &str, calls: u64| format!("{{\"status\":\"{s}\",\"formula\":{},\"ascii\":{},\"calls\":{calls}", quote(&f.pretty()), quote(&f.to_string()));
    // the record of the search, if it is short enough to look at
    let trace = |calls: u64| if calls > 1000 { None } else { Solver::trace_json(f, 2000) }.unwrap_or("null".into());
    match (v, calls) {
        (Verdict::Proved(Some((_, t)), n), c) if *n <= max_tree => format!("{},\"size\":{n},\"proof\":{},\"trace\":{}}}", head("proved", c), tree_json(t), trace(c)),
        (Verdict::Proved(_, n), c) => format!("{},\"size\":{n}}}", head("proved", c)),
        (Verdict::GaveUp, c) => head("gave_up", c) + "}",
        (Verdict::Unprovable, c) => {
            let m = match model::refute(f, 20_000) {
                None => "null".to_string(),
                Some(m) => format!("{{\"stages\":{},\"order\":{},\"points\":{},\"atoms\":{},\"fails\":{}}}", m.stages,
                    list(m.order.iter().map(|(a, b)| format!("[{a},{b}]"))), list(m.points.iter().map(|(a, b)| format!("[{a},{b}]"))),
                    list(m.atoms.iter().zip(&m.value).map(|(a, v)| format!("[{},{}]", quote(a), list((0..m.points.len()).filter(|i| v >> i & 1 == 1).map(|i| i.to_string()))))),
                    m.fails_at),
            };
            format!("{},\"model\":{m},\"trace\":{}}}", head("unprovable", c), trace(c))
        }
    }
}

/// The web page with finished results inside, as one file that needs no network. Each result is a line of JSON.
pub fn viewer(results: &[String]) -> String {
    const SITE: &str = "https://hcpark0121.github.io/is5/";
    // no result may close the script element
    let data = results.join(",\n").replace('<', "\\u003c");
    include_str!("../../docs/index.html")
        .replace("<link rel=\"stylesheet\" href=\"app.css\">", &format!("<style>\n{}</style>", include_str!("../../docs/app.css")))
        .replace("href=\"about.html\"", &format!("href=\"{SITE}about.html\""))
        .replace("<script src=\"text.js\"></script>", &format!("<script>\nconst RESULTS = [{data}];\n{}</script>", include_str!("../../docs/text.js")))
        .replace("<script src=\"formula.js\"></script>", &format!("<script>\n{}</script>", include_str!("../../docs/formula.js")))
        .replace("<script src=\"app.js\"></script>", &format!("<script>\n{}</script>", include_str!("../../docs/app.js")))
}

// ---- WebAssembly interface: strings are passed as (pointer, length) ----
#[no_mangle]
pub extern "C" fn alloc(n: usize) -> *mut u8 { Box::leak(vec![0u8; n].into_boxed_slice()).as_mut_ptr() }
/// # Safety
/// `p` must come from `alloc(n)`.
#[no_mangle]
pub unsafe extern "C" fn dealloc(p: *mut u8, n: usize) { drop(Box::from_raw(std::ptr::slice_from_raw_parts_mut(p, n))) }
/// Returns a pointer to a 4-byte little-endian length followed by the JSON text.
/// # Safety
/// `p` must point to `n` bytes of text.
#[no_mangle]
pub unsafe extern "C" fn answer(p: *const u8, n: usize, limit: u32) -> *mut u8 {
    let s = String::from_utf8_lossy(std::slice::from_raw_parts(p, n)).into_owned();
    let out = answer_json(&s, limit as u64);
    let mut v = (out.len() as u32).to_le_bytes().to_vec();
    v.extend_from_slice(out.as_bytes());
    Box::leak(v.into_boxed_slice()).as_mut_ptr()
}
