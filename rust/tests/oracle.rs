//! The same expected answers as the OCaml prover, plus checks that do not rely on them.
use is5::{check, decide, formula::parse, model, search::{Answer, Solver}, Verdict};

fn big_stack(f: fn()) { std::thread::Builder::new().stack_size(1 << 30).spawn(f).unwrap().join().unwrap() }
fn provable(s: &str) -> bool {
    match decide(&parse(s).unwrap(), 1_000_000, 1_000_000).0 {
        Verdict::Proved(p, _) => { assert!(p.is_some(), "not checked: {s}"); true }
        Verdict::Unprovable => false,
        Verdict::GaveUp => panic!("gave up: {s}"),
    }
}
fn file(name: &str) {
    let text = std::fs::read_to_string(format!("{}/../tests/{name}", env!("CARGO_MANIFEST_DIR"))).unwrap();
    let mut n = 0;
    for l in text.lines().filter(|l| l.contains('\t')) {
        let (want, f) = l.split_once('\t').unwrap();
        assert_eq!(provable(f), want == "1", "{f}");
        n += 1;
    }
    assert!(n > 0);
}
#[test] fn known() { big_stack(|| file("known.txt")) }
#[test] fn exhaustive() { big_stack(|| file("exhaustive.txt")) }
#[test] fn random() { big_stack(|| file("random.txt")) }

/// Bugs of the thesis text and of the 2013 program.
#[test] fn thesis_bugs() {
    for s in ["~~box(dia a v ~dia a)", "box(a v b) -> (b v a)", "a -> (b -> box(dia a & dia b))", "box(a v a) -> box box a"] { assert!(provable(s), "{s}") }
    for s in ["~(a & b) -> b", "~dia a -> a", "box(box a -> F) -> b", "~~dia(a -> box a)", "dia a -> dia ~a -> F"] {
        assert!(!provable(s), "{s}")
    }
}
/// Certificates for both answers, independent of the search: every formula expected to be unprovable
/// has a small Kripke countermodel, and no countermodel turns up for the others.
/// (Their proofs are checked in `provable`.)
fn countermodels(name: &str, tries: u64) {
    let text = std::fs::read_to_string(format!("{}/../tests/{name}", env!("CARGO_MANIFEST_DIR"))).unwrap();
    let lines: Vec<_> = text.lines().filter_map(|l| l.split_once('\t')).collect();
    std::thread::scope(|s| for part in lines.chunks(lines.len() / 6 + 1) {
        s.spawn(move || for (want, f) in part {
            assert_eq!(model::refute(&parse(f).unwrap(), if *want == "0" { tries } else { tries / 20 }).is_some(), *want == "0", "{f}");
        });
    })
}
#[test] fn countermodels_exhaustive() { countermodels("exhaustive.txt", 20_000) }
#[test] fn countermodels_random() { countermodels("random.txt", 3_000) }

/// The checker rejects a proof of one formula offered for another.
#[test] fn checker_rejects() {
    let (a, b) = (parse("a -> a v b").unwrap(), parse("b -> a").unwrap());
    let Answer::Proved(p) = Solver::new(&a, 1000).solve().0 else { panic!() };
    assert!(check::run(&a, &p.term()).is_ok());
    assert!(check::run(&b, &p.term()).is_err());
}
/// Change a proof and the formula it is offered for at random. Whatever the checker still accepts must be
/// provable: no countermodel, and the search agrees.
#[test] fn damaged_proofs() { big_stack(|| {
    use is5::{check::{Spine, Term}, formula::Fm};
    use std::rc::Rc;
    struct R(u64);
    impl R { fn n(&mut self, k: usize) -> usize { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; (self.0 >> 20) as usize % k } }
    // replace every occurrence of the subformula `a` by `b`
    fn sub(f: &Fm, a: &Fm, b: &Fm) -> Fm {
        if f == a { return b.clone() }
        let r = |x: &Rc<Fm>| Rc::new(sub(x, a, b));
        match f {
            Fm::And(x, y) => Fm::And(r(x), r(y)), Fm::Or(x, y) => Fm::Or(r(x), r(y)), Fm::Imp(x, y) => Fm::Imp(r(x), r(y)),
            Fm::Box(x) => Fm::Box(r(x)), Fm::Dia(x) => Fm::Dia(r(x)), _ => f.clone(),
        }
    }
    fn parts(f: &Fm, out: &mut Vec<Fm>) {
        out.push(f.clone());
        match f { Fm::And(x, y) | Fm::Or(x, y) | Fm::Imp(x, y) => { parts(x, out); parts(y, out) } Fm::Box(x) | Fm::Dia(x) => parts(x, out), _ => {} }
    }
    fn term(t: &Rc<Term>, r: &mut R, k: usize, a: &Fm, b: &Fm) -> Rc<Term> {
        let hit = r.n(k) == 0;
        let world = |w: usize, r: &mut R| if hit { r.n(4) } else { w };
        Rc::new(match &**t {
            Term::Hyp(w, f, s) => Term::Hyp(world(*w, r), sub(f, a, b), spine(s, r, k, a, b)),
            Term::TopR => Term::TopR,
            Term::AndR(p, q) => { let (p, q) = (term(p, r, k, a, b), term(q, r, k, a, b)); if hit { Term::AndR(q, p) } else { Term::AndR(p, q) } }
            Term::OrR1(p) => { let p = term(p, r, k, a, b); if hit { Term::OrR2(p) } else { Term::OrR1(p) } }
            Term::OrR2(p) => { let p = term(p, r, k, a, b); if hit { Term::OrR1(p) } else { Term::OrR2(p) } }
            Term::ImpR(p) => Term::ImpR(term(p, r, k, a, b)),
            Term::BoxR(w, p) => { let w = world(*w, r); Term::BoxR(w, term(p, r, k, a, b)) }
            Term::DiaR(w, p) => { let w = world(*w, r); Term::DiaR(w, term(p, r, k, a, b)) }
        })
    }
    fn spine(s: &Rc<Spine>, r: &mut R, k: usize, a: &Fm, b: &Fm) -> Rc<Spine> {
        let hit = r.n(k) == 0;
        Rc::new(match &**s {
            Spine::Use => if hit { Spine::Absurd } else { Spine::Use },
            Spine::Absurd => if hit { Spine::Use } else { Spine::Absurd },
            Spine::Fst(p) => { let p = spine(p, r, k, a, b); if hit { Spine::Snd(p) } else { Spine::Fst(p) } }
            Spine::Snd(p) => { let p = spine(p, r, k, a, b); if hit { Spine::Fst(p) } else { Spine::Snd(p) } }
            Spine::App(t, p) => { let t = term(t, r, k, a, b); let p = spine(p, r, k, a, b); if hit { (*p).clone() } else { Spine::App(t, p) } }
            Spine::Case(p, q) => { let (p, q) = (term(p, r, k, a, b), term(q, r, k, a, b)); if hit { Spine::Case(q, p) } else { Spine::Case(p, q) } }
            Spine::Unbox(p) => Spine::Unbox(term(p, r, k, a, b)),
            Spine::Open(w, p) => { let w = if hit { r.n(4) } else { *w }; Spine::Open(w, term(p, r, k, a, b)) }
        })
    }
    let text = std::fs::read_to_string(concat!(env!("CARGO_MANIFEST_DIR"), "/../tests/random.txt")).unwrap();
    let (mut r, mut rejected, mut accepted) = (R(88172645463325252), 0, 0);
    for f in text.lines().filter_map(|l| l.strip_prefix("1\t")) {
        let f = parse(f).unwrap();
        let Answer::Proved(p) = Solver::new(&f, 100_000).solve().0 else { panic!() };
        let t = p.term();
        let mut ps = vec![];
        parts(&f, &mut ps);
        for _ in 0..20 {
            let (a, b) = (ps[r.n(ps.len())].clone(), if r.n(3) == 0 { Fm::Bot } else { ps[r.n(ps.len())].clone() });
            let g = if r.n(4) == 0 { f.clone() } else { sub(&f, &a, &b) };
            let k = [4, 12, 1_000_000][r.n(3)];
            if check::run(&g, &term(&Rc::new(t.clone()), &mut r, k, &a, &b)).is_err() { rejected += 1; continue }
            accepted += 1;
            assert!(model::refute(&g, 100).is_none(), "refutable: {g}");
            assert!(matches!(Solver::new(&g, 100_000).solve().0, Answer::Proved(_)), "{g}");
        }
    }
    println!("damaged proofs: {rejected} rejected, {accepted} accepted and provable");
    assert!(rejected > 10_000 && accepted > 1_000);
}) }
#[test] fn printing() {
    for s in ["dia a -> box(a -> box b) -> b", "~(a & (b v c)) <-> box dia ~~a", "box(a -> b) & c v d"] {
        let f = parse(s).unwrap();
        assert_eq!(parse(&f.to_string()).unwrap(), f);
        assert_eq!(parse(&f.pretty()).unwrap(), f, "{}", f.pretty());
    }
    for s in ["", "a ->", "(a", "a b", "a ? b"] { assert!(parse(s).is_err()) }
}

/// The search record shown on the web page ends the way the search does.
#[test] fn search_record() { big_stack(|| {
    let mut seen = 0;
    for l in include_str!("../../tests/random.txt").lines().filter(|l| !l.trim().is_empty() && !l.starts_with('#')).take(4000) {
        let s = is5::answer_json(l.split('\t').last().unwrap(), 1_000_000);
        let Some(i) = s.find("\"steps\":[[0,[\"start\"]") else { continue };
        let first = &s[i..i + s[i..].find("]],[").unwrap_or(s.len() - i)];
        let yes = first.contains("\"yes\"") || first.contains("\"hand\"");
        assert_eq!(yes, s.starts_with("{\"status\":\"proved\""), "{l}");
        seen += 1;
    }
    assert!(seen > 1000, "{seen}");
}) }
