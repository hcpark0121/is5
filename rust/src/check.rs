//! The proof checker. It knows nothing about labels or derived rules: every step is one rule for
//! one connective, and the tree it returns shows each of them. `Id` is allowed for any formula,
//! not only for atoms. Proofs too large to write out as trees go to `check_shared` in search.rs.
use crate::formula::Fm;
use std::rc::Rc;

pub type World = usize;

#[derive(Clone, Debug)]
pub enum Term {
    Hyp(World, Fm, Rc<Spine>),
    TopR,
    AndR(Rc<Term>, Rc<Term>),
    OrR1(Rc<Term>),
    OrR2(Rc<Term>),
    ImpR(Rc<Term>),
    /// a fresh world
    BoxR(World, Rc<Term>),
    /// an existing world
    DiaR(World, Rc<Term>),
}
#[derive(Clone, Debug)]
pub enum Spine {
    Use,
    Absurd,
    Fst(Rc<Spine>),
    Snd(Rc<Spine>),
    App(Rc<Term>, Rc<Spine>),
    Case(Rc<Term>, Rc<Term>),
    Unbox(Rc<Term>),
    /// a fresh world
    Open(World, Rc<Term>),
}

#[derive(Clone)]
pub struct State { pub worlds: Vec<(World, Vec<Fm>)>, pub global: Vec<Fm>, pub here: World, pub goal: Fm }

/// `on` is the hypothesis that a left rule or `Id` used, and the world it was used at.
pub struct Tree { pub rule: &'static str, pub state: State, pub on: Option<(World, Fm)>, pub kids: Vec<Tree> }

impl State {
    fn index(&self, w: World) -> Result<usize, String> {
        self.worlds.iter().position(|x| x.0 == w).ok_or(format!("no world {w}"))
    }
    fn fresh(&self, w: World) -> Result<(), String> {
        if self.worlds.iter().any(|x| x.0 == w) { Err(format!("world {w} is not new")) } else { Ok(()) }
    }
    fn add(&self, w: World, a: &Fm) -> Result<State, String> {
        let i = self.index(w)?;
        let mut s = self.clone();
        if !s.worlds[i].1.contains(a) { s.worlds[i].1.push(a.clone()) }
        Ok(s)
    }
    fn goal(&self, g: &Fm) -> State { State { goal: g.clone(), ..self.clone() } }
}

pub fn run(goal: &Fm, t: &Term) -> Result<Tree, String> {
    term(State { worlds: vec![(0, vec![])], global: vec![], here: 0, goal: goal.clone() }, t)
}

fn term(s: State, t: &Term) -> Result<Tree, String> {
    let (rule, kids) = match (t, &s.goal) {
        (Term::Hyp(w, a, sp), _) => {
            if !s.worlds[s.index(*w)?].1.contains(a) && !s.global.contains(a) {
                return Err(format!("{a} is not available at {w}"));
            }
            return spine(&s, *w, a, sp);
        }
        (Term::TopR, Fm::Top) => ("⊤R", vec![]),
        (Term::AndR(p, q), Fm::And(a, b)) => ("∧R", vec![term(s.goal(a), p)?, term(s.goal(b), q)?]),
        (Term::OrR1(p), Fm::Or(a, _)) => ("∨R₁", vec![term(s.goal(a), p)?]),
        (Term::OrR2(p), Fm::Or(_, b)) => ("∨R₂", vec![term(s.goal(b), p)?]),
        (Term::ImpR(p), Fm::Imp(a, b)) => ("⊃R", vec![term(s.add(s.here, a)?.goal(b), p)?]),
        (Term::BoxR(w, p), Fm::Box(a)) => {
            s.fresh(*w)?;
            let mut n = s.goal(a);
            n.worlds.push((*w, vec![]));
            n.here = *w;
            ("□R", vec![term(n, p)?])
        }
        (Term::DiaR(w, p), Fm::Dia(a)) => {
            s.index(*w)?;
            ("◇R", vec![term(State { here: *w, ..s.goal(a) }, p)?])
        }
        (_, g) => return Err(format!("rule does not fit goal {g}")),
    };
    Ok(Tree { rule, state: s, on: None, kids })
}

fn spine(s: &State, w: World, a: &Fm, sp: &Spine) -> Result<Tree, String> {
    let known = |f: &Fm| s.global.contains(f) || s.worlds.iter().any(|x| x.0 == w && x.1.contains(f));
    let (rule, kids) = match (sp, a) {
        // the parts are already written down: no step needed
        (Spine::Fst(sp), Fm::And(a, b)) if known(a) && known(b) => return spine(s, w, a, sp),
        (Spine::Snd(sp), Fm::And(a, b)) if known(a) && known(b) => return spine(s, w, b, sp),
        (Spine::Use, _) if w == s.here && *a == s.goal => ("Id", vec![]),
        (Spine::Absurd, Fm::Bot) => ("⊥L", vec![]),
        (Spine::Fst(sp), Fm::And(a, b)) => ("∧L", vec![spine(&s.add(w, a)?.add(w, b)?, w, a, sp)?]),
        (Spine::Snd(sp), Fm::And(a, b)) => ("∧L", vec![spine(&s.add(w, a)?.add(w, b)?, w, b, sp)?]),
        (Spine::App(p, sp), Fm::Imp(a, b)) =>
            ("⊃L", vec![term(State { here: w, ..s.goal(a) }, p)?, spine(&s.add(w, b)?, w, b, sp)?]),
        (Spine::Case(p, q), Fm::Or(a, b)) => ("∨L", vec![term(s.add(w, a)?, p)?, term(s.add(w, b)?, q)?]),
        (Spine::Unbox(p), Fm::Box(a)) => {
            let mut n = s.clone();
            n.global.push((**a).clone());
            ("□L", vec![term(n, p)?])
        }
        (Spine::Open(v, p), Fm::Dia(a)) => {
            s.fresh(*v)?;
            let mut n = s.clone();
            n.worlds.push((*v, vec![(**a).clone()]));
            ("◇L", vec![term(n, p)?])
        }
        _ => return Err(format!("step does not fit {a}")),
    };
    Ok(Tree { rule, state: s.clone(), on: Some((w, a.clone())), kids })
}
