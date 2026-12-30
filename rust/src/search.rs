//! Backward search with derived rules. Same procedure as prover/sequent.ml and paper, Section 5.
use crate::check::{Spine, Term};
use crate::formula::Fm;
use std::collections::HashMap;
use std::hash::{BuildHasherDefault, Hasher};
use std::rc::Rc;

/// A small fast hasher: keys are long bit sets and need no protection against attacks.
#[derive(Default)]
pub struct Fx(u64);
impl Hasher for Fx {
    fn finish(&self) -> u64 { self.0 ^ (self.0 >> 32) }
    fn write(&mut self, b: &[u8]) { for &x in b { self.write_u64(x as u64) } }
    fn write_u64(&mut self, x: u64) { self.0 = (self.0.rotate_left(5) ^ x).wrapping_mul(0x517cc1b727220a95) }
    fn write_u32(&mut self, x: u32) { self.write_u64(x as u64) }
    fn write_usize(&mut self, x: usize) { self.write_u64(x as u64) }
}
type Map<K, V> = HashMap<K, V, BuildHasherDefault<Fx>>;

/// A set of formula numbers.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
struct Bits(Rc<[u64]>);
impl std::hash::Hash for Bits {
    fn hash<H: Hasher>(&self, h: &mut H) { for &x in self.0.iter() { h.write_u64(x) } }
}
impl Bits {
    fn has(&self, i: usize) -> bool { self.0[i / 64] >> (i % 64) & 1 == 1 }
    fn with(&self, i: usize) -> Bits {
        if self.has(i) { return self.clone() }
        let mut v = self.0.to_vec();
        v[i / 64] |= 1 << (i % 64);
        Bits(v.into())
    }
    fn or(&self, o: &Bits) -> Bits {
        if o.within(self) { return self.clone() }
        Bits(self.0.iter().zip(o.0.iter()).map(|(a, b)| a | b).collect())
    }
    fn without(&self, i: usize) -> Bits {
        if !self.has(i) { return self.clone() }
        let mut v = self.0.to_vec();
        v[i / 64] &= !(1 << (i % 64));
        Bits(v.into())
    }
    fn empty(&self) -> bool { self.0.iter().all(|&x| x == 0) }
    fn within(&self, o: &Bits) -> bool { self.0.iter().zip(o.0.iter()).all(|(a, b)| a & !b == 0) }
    /// contained in `a ∪ b`
    fn within2(&self, a: &Bits, b: &Bits) -> bool {
        (0..self.0.len()).all(|i| self.0[i] & !(a.0[i] | b.0[i]) == 0)
    }
    fn minus(&self, o: &Bits) -> Bits {
        if self.0.iter().zip(o.0.iter()).all(|(a, b)| a & b == 0) { return self.clone() }
        Bits(self.0.iter().zip(o.0.iter()).map(|(a, b)| a & !b).collect())
    }
    fn iter(&self) -> impl Iterator<Item = usize> + '_ {
        self.0.iter().enumerate().flat_map(|(k, &x)| {
            let mut x = x;
            std::iter::from_fn(move || {
                if x == 0 { return None }
                let i = x.trailing_zeros() as usize;
                x &= x - 1;
                Some(k * 64 + i)
            })
        })
    }
}

#[derive(Clone, PartialEq, Eq, Hash)]
struct Seq { goal: usize, glob: Bits, here: Bits, frame: Vec<Bits> }

#[derive(Clone, Copy, PartialEq)]
enum Conn { Top, Bot, Atom, And(usize, usize), Or(usize, usize), Imp(usize, usize), Box(usize), Dia(usize) }

#[derive(Clone, Copy)]
enum Step { Fst, Snd, Arg }
#[derive(Clone, Copy, PartialEq)]
enum Head { Box(usize), Dia(usize), Or(usize, usize), Init(usize), Bot }
struct Rule { path: Vec<Step>, twigs: Vec<usize>, head: Head }

/// A world is named by its contents at that moment; `None` is the current world.
type Place = Option<Bits>;
/// `core` holds only the hypotheses that the proof uses, so the proof fits every sequent above it.
struct Proof { node: Node, size: u64, core: Seq }
enum Node {
    Id(usize), TopR, AndR(Rc<Proof>, Rc<Proof>), OrR1(Rc<Proof>), OrR2(Rc<Proof>), ImpR(usize, Rc<Proof>), BoxR(Rc<Proof>),
    DiaR(Place, Rc<Proof>), Left(Place, usize, usize, Vec<Rc<Proof>>, Vec<Rc<Proof>>),
}
fn tree_size(node: &Node) -> u64 {
    let k = |p: &Rc<Proof>| p.size;
    1u64.saturating_add(match node {
        Node::Id(_) | Node::TopR => 0,
        Node::AndR(p, q) => k(p).saturating_add(k(q)),
        Node::OrR1(p) | Node::OrR2(p) | Node::ImpR(_, p) | Node::BoxR(p) | Node::DiaR(_, p) => k(p),
        Node::Left(_, _, _, a, b) => a.iter().chain(b).fold(0, |n, p| n.saturating_add(k(p))),
    })
}

/// `No(d)`: failed, leaning on the open sequent at depth `d` (`DONE` when it leans on nothing).
enum Res { Yes(Rc<Proof>), No(usize) }
const DONE: usize = usize::MAX;
struct OutOfCalls;

/// How many sequents per goal are kept for reuse by inclusion.
const KEEP: usize = 256;

pub struct Solver {
    fms: Vec<Fm>,
    conn: Vec<Conn>,
    rules: Vec<Rc<Vec<Rule>>>,
    none: Bits,
    proved: Map<Seq, Rc<Proof>>,
    refuted: Map<Seq, ()>,
    path: Map<Seq, usize>,
    assumed: Map<Seq, usize>,
    trail: Vec<Seq>,
    failures: Vec<Vec<Seq>>,
    successes: Vec<Vec<(Seq, Rc<Proof>)>>,
    pub calls: u64,
    limit: u64,
    /// record of the search for the web page; empty unless `log_cap > 0`
    log: Vec<Visit>,
    log_cap: usize,
    why: Why,
}

/// How the search came to a sequent.
#[derive(Clone, Copy)]
enum Why { Start, Right(&'static str), Twig(usize, usize), Trunk(usize, usize) }
struct Visit { depth: usize, why: Why, seq: Seq, end: End }
#[derive(Clone, Copy)]
enum End { AtHand, Proved, Failed, SeenProved, SeenFailed, Loop(usize) }

pub enum Answer { Proved(Found), Unprovable, GaveUp }
/// A proof that is still shared; `term` unfolds it for the checker.
pub struct Found { proof: Rc<Proof>, solver: Solver }

impl Solver {
    pub fn new(f: &Fm, limit: u64) -> Solver {
        fn number(f: &Fm, ids: &mut HashMap<Fm, usize>, fms: &mut Vec<Fm>, conn: &mut Vec<Conn>) -> usize {
            if let Some(&i) = ids.get(f) { return i }
            let i = fms.len();
            ids.insert(f.clone(), i);
            fms.push(f.clone());
            conn.push(Conn::Top);
            let mut n = |g: &Fm| number(g, ids, fms, conn);
            let c = match f {
                Fm::Top => Conn::Top, Fm::Bot => Conn::Bot, Fm::Atom(_) => Conn::Atom,
                Fm::And(a, b) => { let a = n(a); Conn::And(a, n(b)) }
                Fm::Or(a, b) => { let a = n(a); Conn::Or(a, n(b)) }
                Fm::Imp(a, b) => { let a = n(a); Conn::Imp(a, n(b)) }
                Fm::Box(a) => Conn::Box(n(a)), Fm::Dia(a) => Conn::Dia(n(a)),
            };
            conn[i] = c;
            i
        }
        fn derive(conn: &[Conn], a: usize, path: &mut Vec<Step>, twigs: &mut Vec<usize>, out: &mut Vec<Rule>) {
            let head = match conn[a] {
                Conn::Top => return,
                Conn::Bot => Head::Bot,
                Conn::Atom => Head::Init(a),
                Conn::Or(a, b) => Head::Or(a, b),
                Conn::Box(a) => Head::Box(a),
                Conn::Dia(a) => Head::Dia(a),
                Conn::And(a, b) => {
                    for (s, x) in [(Step::Fst, a), (Step::Snd, b)] {
                        path.push(s);
                        derive(conn, x, path, twigs, out);
                        path.pop();
                    }
                    return;
                }
                Conn::Imp(a, b) => {
                    path.push(Step::Arg);
                    twigs.push(a);
                    derive(conn, b, path, twigs, out);
                    twigs.pop();
                    path.pop();
                    return;
                }
            };
            out.push(Rule { path: path.clone(), twigs: twigs.clone(), head });
        }
        let (mut fms, mut conn) = (vec![], vec![]);
        number(f, &mut HashMap::new(), &mut fms, &mut conn);
        let n = fms.len();
        let rules = (0..n).map(|a| {
            let mut out = vec![];
            derive(&conn, a, &mut vec![], &mut vec![], &mut out);
            Rc::new(out)
        }).collect();
        Solver {
            fms, conn, rules, none: Bits(vec![0; n / 64 + 1].into()),
            proved: Map::default(), refuted: Map::default(), path: Map::default(), assumed: Map::default(), trail: vec![],
            failures: vec![vec![]; n], successes: (0..n).map(|_| vec![]).collect(), calls: 0, limit, log: vec![], log_cap: 0, why: Why::Start,
        }
    }

    pub fn solve(mut self) -> (Answer, u64) {
        let s = Seq { goal: 0, glob: self.none.clone(), here: self.none.clone(), frame: vec![] };
        let r = self.prove(0, s);
        let calls = self.calls;
        (match r {
            Err(OutOfCalls) => Answer::GaveUp,
            Ok(Res::Yes(proof)) => Answer::Proved(Found { proof, solver: self }),
            Ok(Res::No(_)) => Answer::Unprovable,
        }, calls)
    }

    /// The search again, with every step written down, as JSON for the web page. Formulas are numbered.
    /// `None` if it takes more than `cap` steps.
    pub fn trace_json(f: &Fm, cap: usize) -> Option<String> {
        let mut t = Solver::new(f, u64::MAX);
        t.log_cap = cap;
        let s = Seq { goal: 0, glob: t.none.clone(), here: t.none.clone(), frame: vec![] };
        if t.prove(0, s).is_err() { return None }
        let list = |x: Vec<String>| format!("[{}]", x.join(","));
        let set = |b: &Bits| list(b.iter().map(|i| i.to_string()).collect());
        let parts = list(t.conn.iter().zip(&t.fms).map(|(c, f)| {
            let (k, a) = match *c {
                Conn::Top => ("⊤", vec![]), Conn::Bot => ("⊥", vec![]), Conn::Atom => ("", vec![]),
                Conn::And(a, b) => ("∧", vec![a, b]), Conn::Or(a, b) => ("∨", vec![a, b]), Conn::Imp(a, b) => ("⊃", vec![a, b]),
                Conn::Box(a) => ("□", vec![a]), Conn::Dia(a) => ("◇", vec![a]),
            };
            format!("[\"{}\",\"{k}\",{a:?}]", f.pretty())
        }).collect());
        let rules = list(t.rules.iter().map(|rs| list(rs.iter().map(|r| {
            let (k, a) = match r.head {
                Head::Init(a) => ("Id", vec![a]), Head::Bot => ("⊥L", vec![]), Head::Or(a, b) => ("∨L", vec![a, b]),
                Head::Box(a) => ("□L", vec![a]), Head::Dia(a) => ("◇L", vec![a]),
            };
            format!("[{:?},\"{k}\",{a:?}]", r.twigs)
        }).collect())).collect());
        let steps = list(t.log.iter().map(|v| {
            let why = match v.why {
                Why::Start => "[\"start\"]".into(), Why::Right(r) => format!("[\"right\",\"{r}\"]"),
                Why::Twig(a, i) => format!("[\"twig\",{a},{i}]"), Why::Trunk(a, i) => format!("[\"trunk\",{a},{i}]"),
            };
            let end = match v.end {
                End::AtHand => "[\"hand\"]".into(), End::Proved => "[\"yes\"]".into(), End::Failed => "[\"no\"]".into(),
                End::SeenProved => "[\"seen_yes\"]".into(), End::SeenFailed => "[\"seen_no\"]".into(), End::Loop(d) => format!("[\"loop\",{d}]"),
            };
            format!("[{},{why},{},{},{},{},{end}]", v.depth, set(&v.seq.glob), list(v.seq.frame.iter().map(set).collect()), set(&v.seq.here), v.seq.goal)
        }).collect());
        Some(format!("{{\"parts\":{parts},\"rules\":{rules},\"steps\":{steps}}}"))
    }

    /// `a` is present at a world with contents `w`, or follows from smaller hypotheses.
    fn known(&self, s: &Seq, w: &Bits, a: usize) -> bool { w.has(a) || s.glob.has(a) || self.implied(s, w, a) }
    fn implied(&self, s: &Seq, w: &Bits, a: usize) -> bool {
        match self.conn[a] {
            Conn::Top => true,
            Conn::And(b, c) => self.known(s, w, b) && self.known(s, w, c),
            Conn::Or(b, c) => self.known(s, w, b) || self.known(s, w, c),
            Conn::Imp(_, b) => self.known(s, w, b),
            Conn::Box(b) => self.known(s, &self.none, b),
            Conn::Dia(b) => self.somewhere(s, b),
            Conn::Atom | Conn::Bot => false,
        }
    }
    fn somewhere(&self, s: &Seq, b: usize) -> bool {
        self.known(s, &s.here, b) || s.frame.iter().any(|w| self.known(s, w, b))
    }

    /// The goals ⊥, □A and ◇A have the same answer at every world.
    fn placeless(&self, goal: usize) -> bool { matches!(self.conn[goal], Conn::Bot | Conn::Box(_) | Conn::Dia(_)) }

    fn normalize(&self, mut s: Seq) -> Seq {
        s.here = s.here.minus(&s.glob);
        let mut ws: Vec<Bits> = s.frame.iter().map(|w| w.minus(&s.glob)).filter(|w| !w.within(&s.here)).collect();
        ws.sort();
        ws.dedup();
        s.frame = ws.iter().filter(|w| !ws.iter().any(|v| v != *w && w.within(v))).cloned().collect();
        s
    }
    fn reduce(&self, mut s: Seq) -> Seq {
        if self.placeless(s.goal) && !s.here.empty() {
            let h = std::mem::replace(&mut s.here, self.none.clone());
            s.frame.push(h);
        }
        let s = self.normalize(s);
        let clean = |ctx: &Bits, w: &Bits| {
            let mut gone = None::<Vec<u64>>;
            for a in w.iter() {
                if self.implied(&s, ctx, a) { gone.get_or_insert_with(|| self.none.0.to_vec())[a / 64] |= 1 << (a % 64) }
            }
            gone.map(|g| w.minus(&Bits(g.into())))
        };
        let g = clean(&self.none, &s.glob);
        let h = clean(&s.here, &s.here);
        let f: Vec<_> = s.frame.iter().map(|w| clean(w, w)).collect();
        if g.is_none() && h.is_none() && f.iter().all(|x| x.is_none()) { return self.drop_covered(s) }
        let frame = f.into_iter().zip(&s.frame).map(|(x, w)| x.unwrap_or_else(|| w.clone())).collect();
        self.drop_covered(self.normalize(Seq { goal: s.goal, glob: g.unwrap_or(s.glob.clone()), here: h.unwrap_or(s.here.clone()), frame }))
    }
    /// Drop a world if everything in it is known at another one. Afterwards no world of the frame lies
    /// below another world; the completeness proof needs this (paper, Lemma 9).
    fn drop_covered(&self, mut s: Seq) -> Seq {
        let covered = |w: &Bits, v: &Bits| w.iter().all(|a| self.known(&s, v, a));
        let keep: Vec<bool> = s.frame.iter().map(|w| !covered(w, &s.here) && !s.frame.iter().any(|v| v != w && covered(w, v))).collect();
        if keep.iter().all(|&k| k) { return s }
        let mut k = keep.iter();
        s.frame.retain(|_| *k.next().unwrap());
        s
    }

    /// Everything known, spelled out.
    fn expand(&self, s: &Seq) -> Seq {
        let fill = |w: &Bits| {
            let mut v = w.0.to_vec();
            for a in 0..self.conn.len() { if self.known(s, w, a) { v[a / 64] |= 1 << (a % 64) } }
            Bits(v.into())
        };
        Seq { goal: s.goal, glob: fill(&s.glob), here: fill(&s.here), frame: s.frame.iter().map(fill).collect() }
    }
    /// Every world of `s` fits into a world of `t`, and the current world into the current world.
    fn below(s: &Seq, t: &Seq) -> bool {
        s.glob.within(&t.glob) && s.here.within2(&t.here, &t.glob)
            && s.frame.iter().all(|w| w.within2(&t.here, &t.glob) || t.frame.iter().any(|v| w.within2(v, &t.glob)))
    }
    fn refute(&mut self, s: Seq) {
        let t = self.expand(&s);
        let l = &mut self.failures[s.goal];
        l.retain(|u| !Self::below(u, &t));
        l.insert(0, t);
        l.truncate(KEEP);
        self.refuted.insert(s, ());
    }
    fn unwind(&mut self, mark: usize, failed: bool) {
        while self.trail.len() > mark {
            let k = self.trail.pop().unwrap();
            self.assumed.remove(&k);
            if failed { self.refute(k) }
        }
    }

    fn prove(&mut self, depth: usize, s: Seq) -> Result<Res, OutOfCalls> {
        if self.log_cap == 0 { return self.visit(depth, s, usize::MAX) }
        let k = self.log.len();
        if k >= self.log_cap { return Err(OutOfCalls) }
        self.log.push(Visit { depth, why: self.why, seq: s.clone(), end: End::Failed });
        self.visit(depth, s, k)
    }
    fn note(&mut self, k: usize, end: End) { if let Some(v) = self.log.get_mut(k) { v.end = end } }

    /// `k` is the place of this visit in the log.
    fn visit(&mut self, depth: usize, s: Seq, k: usize) -> Result<Res, OutOfCalls> {
        // before reducing: that may leave the world where the goal is at hand
        if s.here.has(s.goal) || s.glob.has(s.goal) {
            self.note(k, End::AtHand);
            let p = self.mk(&s, Node::Id(s.goal));
            return Ok(Res::Yes(p));
        }
        let s = self.reduce(s);
        if let Some(v) = self.log.get_mut(k) { v.seq = s.clone() }
        let known = self.lookup(&s);
        if let Some((r, end)) = known { self.note(k, end); return Ok(r) }
        self.calls += 1;
        if self.calls > self.limit { return Err(OutOfCalls) }
        self.path.insert(s.clone(), depth);
        let mark = self.trail.len();
        let r = self.step(depth, &s)?;
        self.path.remove(&s);
        if let Res::Yes(_) = r { self.note(k, End::Proved) }
        Ok(match r {
            Res::Yes(p) => {
                self.unwind(mark, false);
                let l = &mut self.successes[s.goal];
                if !l.iter().any(|(u, _)| Self::below(u, &p.core)) {
                    l.retain(|(u, _)| !Self::below(&p.core, u));
                    l.insert(0, (p.core.clone(), p.clone()));
                }
                l.truncate(KEEP);
                self.proved.insert(s, p.clone());
                Res::Yes(p)
            }
            Res::No(d) if d >= depth => {
                // everything that leaned on this sequent has failed too
                self.unwind(mark, true);
                self.refute(s);
                Res::No(DONE)
            }
            Res::No(d) => {
                for k in &self.trail[mark..] {
                    if let Some(x) = self.assumed.get_mut(k) { *x = (*x).min(d) }
                }
                self.assumed.insert(s.clone(), d);
                self.trail.push(s);
                Res::No(d)
            }
        })
    }

    /// Has this sequent, or one that settles it, been seen before?
    fn lookup(&self, s: &Seq) -> Option<(Res, End)> {
        if let Some(p) = self.proved.get(s) { return Some((Res::Yes(p.clone()), End::SeenProved)) }
        if self.refuted.contains_key(s) { return Some((Res::No(DONE), End::SeenFailed)) }
        if let Some(&d) = self.path.get(s) { return Some((Res::No(d), End::Loop(d))) }
        if let Some(&d) = self.assumed.get(s) { return Some((Res::No(d), End::SeenFailed)) }
        if self.failures[s.goal].iter().any(|t| Self::below(s, t)) { return Some((Res::No(DONE), End::SeenFailed)) }
        let (_, p) = self.successes[s.goal].iter().find(|(t, _)| Self::below(t, s))?;
        Some((Res::Yes(p.clone()), End::SeenProved))
    }

    /// Build a proof of `s` from proofs of its premises and work out which hypotheses it needs.
    fn mk(&self, s: &Seq, mut node: Node) -> Rc<Proof> {
        let none = &self.none;
        let (mut g, mut h, mut f) = (none.clone(), none.clone(), Vec::<Bits>::new());
        let fits = |c: &Bits| c.within2(&s.here, &s.glob) || s.frame.iter().any(|w| c.within2(w, &s.glob));
        // `x` was added by the rule; it is not needed from outside unless it was there already
        let strip = |c: &Bits, w: &Bits, x: usize| if w.has(x) || s.glob.has(x) { c.clone() } else { c.without(x) };
        match &mut node {
            Node::Id(a) => if s.glob.has(*a) { g = none.with(*a) } else { h = none.with(*a) },
            Node::TopR => {}
            Node::AndR(p, q) => for c in [&p.core, &q.core] {
                g = g.or(&c.glob);
                h = h.or(&c.here);
                f.extend(c.frame.iter().cloned());
            },
            Node::OrR1(p) | Node::OrR2(p) => { g = p.core.glob.clone(); h = p.core.here.clone(); f = p.core.frame.clone() }
            Node::ImpR(a, p) => {
                g = p.core.glob.clone();
                h = strip(&p.core.here, &s.here, *a);
                for c in &p.core.frame { if fits(c) { f.push(c.clone()) } else { h = h.or(&c.without(*a)) } }
            }
            Node::BoxR(p) => { g = p.core.glob.or(&p.core.here); f = p.core.frame.clone() }
            Node::DiaR(w, p) => {
                g = p.core.glob.clone();
                f = p.core.frame.clone();
                match w { None => h = p.core.here.clone(), Some(w) => { *w = p.core.here.clone(); f.push(w.clone()) } }
            }
            Node::Left(w, a, i, twigs, trunks) => {
                let content = w.clone().unwrap_or_else(|| s.here.clone());
                let mut at = none.clone(); // needed at the world of the rule
                if content.has(*a) { at = at.with(*a) } else { g = g.with(*a) }
                for p in twigs {
                    g = g.or(&p.core.glob);
                    at = at.or(&p.core.here);
                    f.extend(p.core.frame.iter().cloned());
                }
                let head = self.rules[*a][*i].head;
                for (k, p) in trunks.iter().enumerate() {
                    let c = &p.core;
                    match head {
                        Head::Box(b) => {
                            g = g.or(&c.glob.without(b));
                            h = h.or(&strip(&c.here, &s.here, b));
                            f.extend(c.frame.iter().map(|v| if fits(v) { v.clone() } else { v.without(b) }));
                        }
                        Head::Dia(b) => {
                            g = g.or(&c.glob);
                            h = h.or(&c.here);
                            for v in &c.frame { if fits(v) { f.push(v.clone()) } else { g = g.or(&v.without(b)) } }
                        }
                        Head::Or(x, y) => {
                            let x = if k == 0 { x } else { y };
                            g = g.or(&c.glob);
                            if w.is_none() { at = at.or(&strip(&c.here, &content, x)) } else { h = h.or(&c.here) }
                            for v in &c.frame { if fits(v) { f.push(v.clone()) } else { at = at.or(&v.without(x)) } }
                        }
                        Head::Init(_) | Head::Bot => {}
                    }
                }
                match w { None => h = h.or(&at), Some(w) => { *w = at.clone(); f.push(at) } }
            }
        }
        // for these goals `s.here` is empty (except in Id, which comes before reducing), so what is needed
        // here comes from the global hypotheses
        if self.placeless(s.goal) && !matches!(node, Node::Id(_)) { g = g.or(&std::mem::replace(&mut h, none.clone())) }
        let core = self.normalize(Seq { goal: s.goal, glob: g, here: h, frame: f });
        debug_assert!(Self::below(&core, s));
        Rc::new(Proof { size: tree_size(&node), node, core })
    }

    fn step(&mut self, depth: usize, s: &Seq) -> Result<Res, OutOfCalls> {
        let mut low = DONE;
        macro_rules! prove { ($q:expr) => { match self.prove(depth + 1, $q)? {
            Res::Yes(p) => Some(p),
            Res::No(d) => { low = low.min(d); None }
        } } }
        macro_rules! commit { ($why:expr, $q:expr, $f:expr) => { match { self.why = Why::Right($why); prove!($q) } {
            Some(p) => return Ok(Res::Yes(self.mk(s, $f(p)))),
            None => return Ok(Res::No(low)),
        } } }
        if s.here.has(s.goal) || s.glob.has(s.goal) { return Ok(Res::Yes(self.mk(s, Node::Id(s.goal)))) }
        let goal = self.conn[s.goal];
        if goal == Conn::Top { return Ok(Res::Yes(self.mk(s, Node::TopR))) }

        let mut worlds: Vec<Place> = s.frame.iter().map(|w| Some(w.clone())).collect();
        if !self.placeless(s.goal) || worlds.is_empty() { worlds.insert(0, None) }
        let cont = |w: &Place| w.clone().unwrap_or_else(|| s.here.clone());
        let to = |g: usize| Seq { goal: g, ..s.clone() };
        let others = |w: &Bits| s.frame.iter().filter(|v| *v != w).cloned().collect::<Vec<_>>().into_iter();
        let go = |w: &Place, g: usize| match w {
            None => to(g),
            Some(w) => Seq { goal: g, glob: s.glob.clone(), here: w.clone(), frame: others(w).chain([s.here.clone()]).collect() },
        };
        let add = |w: &Place, a: usize| match w {
            None => Seq { here: s.here.with(a), ..s.clone() },
            Some(w) => Seq { frame: others(w).chain([w.with(a)]).collect(), ..s.clone() },
        };

        // rules that would add something new: (weight, world, hypothesis, rule index)
        let (mut free, mut costly) = (vec![], vec![]);
        for w in &worlds {
            let c = cont(w);
            for a in c.iter().chain(s.glob.iter()) {
                let rules = self.rules[a].clone();
                for (i, r) in rules.iter().enumerate() {
                    let useful = match r.head {
                        Head::Box(b) => !self.known(s, &self.none, b),
                        Head::Dia(b) => !self.somewhere(s, b),
                        Head::Or(b, d) => !(self.known(s, &c, b) || self.known(s, &c, d)),
                        Head::Init(b) => w.is_none() && b == s.goal,
                        Head::Bot => true,
                    };
                    if !useful { continue }
                    let plain = r.twigs.is_empty();
                    let weight = match r.head { Head::Init(_) | Head::Bot => 0, Head::Box(_) | Head::Dia(_) => 1, Head::Or(..) => 3 };
                    let weight = if plain { weight } else { match weight { 0 => 2, 1 => 4, _ => 5 } };
                    // with goal ⊥ a rule is safe to commit to when its twigs surely add hypotheses
                    // among those, take the one that leaves the fewest branches open
                    let open = if goal == Conn::Bot { r.twigs.iter().map(|&t| self.grows(s, false, &c, t)).sum::<Option<usize>>() } else { None };
                    match open {
                        _ if plain => free.push((weight, w.clone(), a, i)),
                        Some(n) => {
                            let n = n + match r.head { Head::Init(_) | Head::Bot => 0, Head::Box(_) | Head::Dia(_) => 1, Head::Or(..) => 2 };
                            free.push((n + 1, w.clone(), a, i)) // after the rules that close at once, or a known ⊥ would loop
                        }
                        None => costly.push((weight, w.clone(), a, i)),
                    }
                }
            }
        }
        free.sort_by_key(|x| x.0);
        costly.sort_by_key(|x| x.0);

        // apply one rule: None = a twig failed, Some(None) = twigs hold but a trunk failed
        macro_rules! apply { ($x:expr) => { 'a: {
            let (_, w, a, i) = $x;
            let rules = self.rules[*a].clone();
            let r = &rules[*i];
            let mut twigs = vec![];
            for &t in &r.twigs { self.why = Why::Twig(*a, *i); match prove!(go(w, t)) { Some(p) => twigs.push(p), None => break 'a None } }
            let next = match r.head {
                Head::Box(b) => vec![Seq { glob: s.glob.with(b), ..s.clone() }],
                Head::Dia(b) => vec![Seq { frame: s.frame.iter().cloned().chain([self.none.with(b)]).collect(), ..s.clone() }],
                Head::Or(b, c) => vec![add(w, b), add(w, c)],
                Head::Init(_) | Head::Bot => vec![],
            };
            let mut trunks = vec![];
            for q in next { self.why = Why::Trunk(*a, *i); match prove!(q) {
                // the new hypothesis was not used: this already proves `s`
                Some(p) if Self::below(&p.core, s) => break 'a Some(Some(p)),
                Some(p) => trunks.push(p), None => break 'a Some(None) } }
            Some(Some(self.mk(s, Node::Left(w.clone(), *a, *i, twigs, trunks))))
        } } }

        let goal_first = matches!(goal, Conn::Imp(..) | Conn::Box(_) | Conn::And(..));
        if let Some(x) = free.first() {
            if x.0 < 3 || !goal_first {
                return Ok(match apply!(x) { Some(Some(p)) => Res::Yes(p), _ => Res::No(low) });
            }
        }
        match goal {
            Conn::Imp(a, b) => commit!("⊃R", Seq { goal: b, here: s.here.with(a), ..s.clone() }, |p| Node::ImpR(a, p)),
            Conn::Box(a) => commit!(
                "□R",
                Seq { goal: a, glob: s.glob.clone(), here: self.none.clone(), frame: s.frame.iter().cloned().chain([s.here.clone()]).collect() },
                Node::BoxR
            ),
            Conn::And(a, b) => {
                self.why = Why::Right("∧R");
                let Some(p) = prove!(to(a)) else { return Ok(Res::No(low)) };
                commit!("∧R", to(b), |q| Node::AndR(p.clone(), q))
            }
            Conn::Or(a, b) => {
                self.why = Why::Right("∨R₁");
                if let Some(p) = prove!(to(a)) { return Ok(Res::Yes(self.mk(s, Node::OrR1(p)))) }
                self.why = Why::Right("∨R₂");
                if let Some(p) = prove!(to(b)) { return Ok(Res::Yes(self.mk(s, Node::OrR2(p)))) }
            }
            Conn::Dia(a) => for w in &worlds {
                self.why = Why::Right("◇R");
                if let Some(p) = prove!(go(w, a)) { return Ok(Res::Yes(self.mk(s, Node::DiaR(w.clone(), p)))) }
            },
            _ => {}
        }
        for x in &costly {
            match apply!(x) {
                Some(Some(p)) => return Ok(Res::Yes(p)),
                // the twigs hold, so the trunk is as good as this sequent: nothing else can help
                Some(None) => return Ok(Res::No(low)),
                None => {}
            }
        }
        Ok(Res::No(low))
    }

    /// Are the first steps of proving `a` at `w` forced, and does every branch either end at once or
    /// add a new hypothesis? If so, the number of branches that stay open.
    fn grows(&self, s: &Seq, new_world: bool, w: &Bits, a: usize) -> Option<usize> {
        let known = |x| if new_world { self.known(s, &self.none, x) } else { self.known(s, w, x) };
        if known(a) { return Some(0) }
        match self.conn[a] {
            Conn::Imp(b, c) => {
                let new = !(if new_world { self.somewhere(s, b) } else { known(b) });
                match self.grows(s, new_world, w, c) { None if new => Some(1), r => r }
            }
            Conn::And(b, c) => Some(self.grows(s, new_world, w, b)? + self.grows(s, new_world, w, c)?),
            Conn::Box(b) => self.grows(s, true, &self.none, b),
            _ => None,
        }
    }
}

impl Found {
    /// Check the proof without unfolding it: every shared step once. A step is right if the sequent
    /// of each premise is at most what the rule provides (weakening, Lemma 4 of the paper).
    /// Returns the number of different steps.
    pub fn check_shared(&self) -> Result<usize, String> {
        let root = &self.proof.core;
        if root.goal != 0 || !root.glob.empty() || !root.here.empty() || root.frame.iter().any(|w| !w.empty()) {
            return Err("the proof needs hypotheses that the formula does not give".into());
        }
        let mut seen = std::collections::HashSet::new();
        let mut todo = vec![self.proof.clone()];
        while let Some(p) = todo.pop() {
            if !seen.insert(Rc::as_ptr(&p)) { continue }
            for (needed, q) in self.premises(&p).ok_or_else(|| format!("bad step for {}", self.solver.fms[p.core.goal]))? {
                if q.core.goal != needed.goal || !Solver::below(&q.core, &needed) {
                    return Err(format!("a premise of {} needs too much", self.solver.fms[p.core.goal]));
                }
                todo.push(q);
            }
        }
        Ok(seen.len())
    }
    /// What the rule at the root of `p` provides for each premise, read off the rules of the calculus.
    fn premises(&self, p: &Proof) -> Option<Vec<(Seq, Rc<Proof>)>> {
        let (s, conn, none) = (&p.core, &self.solver.conn, &self.solver.none);
        let goal = |g: usize| Seq { goal: g, ..s.clone() };
        // position of a world with these contents: None is the current one
        let find = |c: &Bits| s.frame.iter().position(|w| c.within2(w, &s.glob)).map(Some)
            .or(if c.within2(&s.here, &s.glob) { Some(None) } else { None });
        let place = |w: &Place| match w { None => Some(None), Some(c) => find(c) };
        let at = |w: Option<usize>| w.map_or(&s.here, |i| &s.frame[i]);
        let move_to = |w: Option<usize>, g: usize| {
            let mut t = goal(g);
            if let Some(i) = w { std::mem::swap(&mut t.frame[i], &mut t.here) }
            t
        };
        let add = |w: Option<usize>, a: usize| {
            let mut t = s.clone();
            match w { None => t.here = t.here.with(a), Some(i) => t.frame[i] = t.frame[i].with(a) }
            t
        };
        Some(match (&p.node, conn[s.goal]) {
            (Node::Id(a), _) if *a == s.goal && (s.here.has(*a) || s.glob.has(*a)) => vec![],
            (Node::TopR, Conn::Top) => vec![],
            (Node::AndR(p, q), Conn::And(a, b)) => vec![(goal(a), p.clone()), (goal(b), q.clone())],
            (Node::OrR1(p), Conn::Or(a, _)) => vec![(goal(a), p.clone())],
            (Node::OrR2(p), Conn::Or(_, b)) => vec![(goal(b), p.clone())],
            (Node::ImpR(x, p), Conn::Imp(a, b)) if *x == a => vec![(Seq { here: s.here.with(a), ..goal(b) }, p.clone())],
            (Node::BoxR(p), Conn::Box(a)) => {
                let mut t = Seq { here: none.clone(), ..goal(a) };
                t.frame.push(s.here.clone());
                vec![(t, p.clone())]
            }
            (Node::DiaR(w, p), Conn::Dia(a)) => vec![(move_to(place(w)?, a), p.clone())],
            (Node::Left(w, a, i, twigs, trunks), _) => {
                let w = place(w)?;
                if !at(w).has(*a) && !s.glob.has(*a) { return None }
                let r = self.solver.rules[*a].get(*i)?;
                let (mut f, mut out, mut left) = (*a, vec![], twigs.iter());
                for step in &r.path {
                    f = match (step, conn[f]) {
                        (Step::Fst, Conn::And(x, _)) => x,
                        (Step::Snd, Conn::And(_, y)) => y,
                        (Step::Arg, Conn::Imp(x, y)) => { out.push((move_to(w, x), left.next()?.clone())); y }
                        _ => return None,
                    }
                }
                let next = match conn[f] {
                    Conn::Bot => vec![],
                    _ if f == s.goal && w.is_none() && trunks.is_empty() => vec![],
                    Conn::Box(b) => vec![Seq { glob: s.glob.with(b), ..s.clone() }],
                    Conn::Dia(b) => { let mut t = s.clone(); t.frame.push(none.with(b)); vec![t] }
                    Conn::Or(b, c) => vec![add(w, b), add(w, c)],
                    _ => return None,
                };
                if left.next().is_some() || next.len() != trunks.len() { return None }
                out.extend(next.into_iter().zip(trunks.iter().cloned()));
                out
            }
            _ => return None,
        })
    }

    /// Number of steps when the shared proof is written out as a tree.
    pub fn size(&self) -> u64 { self.proof.size }

    /// Unfold into the checker's language. Real worlds may hold more than the search knew, so a
    /// world is found by looking for one that has everything the search relied on.
    pub fn term(&self) -> Term {
        let mut next = 0;
        self.go(&[(0, self.solver.none.clone())], &self.solver.none, 0, &self.proof, &mut next)
    }
    fn go(&self, ws: &[(usize, Bits)], glob: &Bits, here: usize, p: &Proof, next: &mut usize) -> Term {
        let find = |w: &Place| match w {
            None => here,
            Some(c) => ws.iter().find(|(_, d)| c.within2(d, glob)).expect("world").0,
        };
        let add = |w: usize, a: usize| -> Vec<(usize, Bits)> {
            ws.iter().map(|(v, c)| (*v, if *v == w { c.with(a) } else { c.clone() })).collect()
        };
        let plus = |v: usize, c: Bits| { let mut x = vec![(v, c)]; x.extend_from_slice(ws); x };
        match &p.node {
            Node::Id(a) => Term::Hyp(here, self.solver.fms[*a].clone(), Spine::Use.into()),
            Node::TopR => Term::TopR,
            Node::AndR(p, q) => Term::AndR(self.go(ws, glob, here, p, next).into(), self.go(ws, glob, here, q, next).into()),
            Node::OrR1(p) => Term::OrR1(self.go(ws, glob, here, p, next).into()),
            Node::OrR2(p) => Term::OrR2(self.go(ws, glob, here, p, next).into()),
            Node::ImpR(a, p) => Term::ImpR(self.go(&add(here, *a), glob, here, p, next).into()),
            Node::BoxR(p) => {
                *next += 1;
                let v = *next;
                Term::BoxR(v, self.go(&plus(v, self.solver.none.clone()), glob, v, p, next).into())
            }
            Node::DiaR(w, p) => { let w = find(w); Term::DiaR(w, self.go(ws, glob, w, p, next).into()) }
            Node::Left(w, a, i, twigs, trunks) => {
                let w = find(w);
                let r = &self.solver.rules[*a][*i];
                let mut sp = match r.head {
                    Head::Init(_) => Spine::Use,
                    Head::Bot => Spine::Absurd,
                    Head::Box(b) => Spine::Unbox(self.go(ws, &glob.with(b), here, &trunks[0], next).into()),
                    Head::Dia(b) => {
                        *next += 1;
                        let v = *next;
                        Spine::Open(v, self.go(&plus(v, self.solver.none.with(b)), glob, here, &trunks[0], next).into())
                    }
                    Head::Or(b, c) => Spine::Case(self.go(&add(w, b), glob, here, &trunks[0], next).into(),
                        self.go(&add(w, c), glob, here, &trunks[1], next).into()),
                };
                let mut t = twigs.iter().rev();
                for s in r.path.iter().rev() {
                    sp = match s {
                        Step::Fst => Spine::Fst(sp.into()),
                        Step::Snd => Spine::Snd(sp.into()),
                        Step::Arg => Spine::App(self.go(ws, glob, w, t.next().unwrap(), next).into(), sp.into()),
                    }
                }
                Term::Hyp(w, self.solver.fms[*a].clone(), sp.into())
            }
        }
    }
}
