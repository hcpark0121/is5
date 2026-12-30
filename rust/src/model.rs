//! Small Kripke countermodels. Stages are ordered and each stage has a set of worlds that can only
//! grow. Not finding one means nothing; finding one refutes the formula without the search.
use crate::formula::Fm;
use std::rc::Rc;

pub struct Model {
    /// (stage, world) for each point
    pub points: Vec<(usize, usize)>,
    pub order: Vec<(usize, usize)>,
    pub stages: usize,
    pub atoms: Vec<Rc<str>>,
    pub value: Vec<u32>,
    /// a point where the formula fails
    pub fails_at: usize,
}
struct Frame { pts: Vec<(usize, usize)>, order: Vec<(usize, usize)>, stages: usize, up: Vec<u32>, all: Vec<u32>, same: Vec<u32> }

fn frames() -> Vec<Frame> {
    let posets: [(usize, &[(usize, usize)]); 5] = [(1, &[]), (2, &[(0, 1)]), (3, &[(0, 1), (0, 2)]), (3, &[(0, 1), (1, 2), (0, 2)]), (3, &[(0, 2), (1, 2)])];
    let mut out = vec![];
    for (n, lt) in posets {
        for code in 0..3usize.pow(n as u32) {
            let d: Vec<usize> = (0..n).map(|i| code / 3usize.pow(i as u32) % 3 + 1).collect();
            if lt.iter().any(|&(i, j)| d[i] > d[j]) { continue }
            let pts: Vec<_> = (0..n).flat_map(|i| (0..d[i]).map(move |x| (i, x))).collect();
            let le = |i, j| i == j || lt.contains(&(i, j));
            let mask = |f: &dyn Fn((usize, usize)) -> bool| pts.iter().enumerate().filter(|(_, &q)| f(q)).fold(0, |m, (k, _)| m | 1 << k);
            out.push(Frame {
                up: pts.iter().map(|&(i, x)| mask(&|(j, y)| le(i, j) && x == y)).collect(),
                all: pts.iter().map(|&(i, _)| mask(&|(j, _)| le(i, j))).collect(),
                same: pts.iter().map(|&(i, _)| mask(&|(j, _)| i == j)).collect(),
                order: lt.to_vec(), stages: n, pts,
            });
        }
    }
    out.sort_by_key(|f| f.pts.len());
    out
}

fn eval(f: &Fm, m: &Frame, atoms: &[Rc<str>], v: &[u32]) -> u32 {
    let n = m.pts.len();
    let full = (1u32 << n) - 1;
    let each = |p: &dyn Fn(usize) -> bool| (0..n).filter(|&i| p(i)).fold(0, |x, i| x | 1 << i);
    let e = |g: &Fm| eval(g, m, atoms, v);
    match f {
        Fm::Top => full,
        Fm::Bot => 0,
        Fm::Atom(s) => v[atoms.iter().position(|x| x == s).unwrap()],
        Fm::And(a, b) => e(a) & e(b),
        Fm::Or(a, b) => e(a) | e(b),
        Fm::Imp(a, b) => { let c = e(a) & !e(b); each(&|i| m.up[i] & c == 0) }
        Fm::Box(a) => { let a = e(a); each(&|i| m.all[i] & !a == 0) }
        Fm::Dia(a) => { let a = e(a); each(&|i| m.same[i] & a != 0) }
    }
}

fn atoms(f: &Fm, out: &mut Vec<Rc<str>>) {
    match f {
        Fm::Top | Fm::Bot => {}
        Fm::Atom(s) => if !out.contains(s) { out.push(s.clone()) },
        Fm::And(a, b) | Fm::Or(a, b) | Fm::Imp(a, b) => { atoms(a, out); atoms(b, out) }
        Fm::Box(a) | Fm::Dia(a) => atoms(a, out),
    }
}

pub fn refute(f: &Fm, tries: u64) -> Option<Model> {
    let mut at = vec![];
    atoms(f, &mut at);
    let mut seed = 0x9e3779b97f4a7c15u64;
    let mut rnd = move || { seed ^= seed << 13; seed ^= seed >> 7; seed ^= seed << 17; (seed >> 16) as u32 };
    for m in frames() {
        let n = m.pts.len();
        // valuations are sets closed under the order; go through all of them when there are few
        let ups: Vec<u32> = (0..1u32 << n).filter(|s| (0..n).all(|i| s >> i & 1 == 0 || m.up[i] & !s == 0)).collect();
        let all = (ups.len() as u64).checked_pow(at.len() as u32).filter(|&k| k <= tries);
        for k in 0..all.unwrap_or(tries) {
            let mut k = k;
            let v: Vec<u32> = at.iter().map(|_| if all.is_some() {
                let i = k % ups.len() as u64; k /= ups.len() as u64; ups[i as usize]
            } else { ups[rnd() as usize % ups.len()] }).collect();
            let bad = !eval(f, &m, &at, &v) & ((1 << n) - 1);
            if bad != 0 {
                return Some(Model { fails_at: bad.trailing_zeros() as usize, points: m.pts, order: m.order, stages: m.stages, atoms: at, value: v });
            }
        }
    }
    None
}
