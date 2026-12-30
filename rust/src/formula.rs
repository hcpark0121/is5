//! Formulas, their parser and printer.
use std::fmt;
use std::rc::Rc;

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Fm {
    Top,
    Bot,
    Atom(Rc<str>),
    And(Rc<Fm>, Rc<Fm>),
    Or(Rc<Fm>, Rc<Fm>),
    Imp(Rc<Fm>, Rc<Fm>),
    Box(Rc<Fm>),
    Dia(Rc<Fm>),
}
use Fm::*;

/// Prints with the same ASCII syntax as the OCaml prover.
impl fmt::Display for Fm {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Top => write!(f, "T"),
            Bot => write!(f, "F"),
            Atom(s) => write!(f, "{s}"),
            And(a, b) => write!(f, "({a} & {b})"),
            Or(a, b) => write!(f, "({a} v {b})"),
            Imp(a, b) => write!(f, "({a} -> {b})"),
            Box(a) => write!(f, "box {a}"),
            Dia(a) => write!(f, "dia {a}"),
        }
    }
}

impl Fm {
    /// Mathematical notation, with ¬ and as few parentheses as possible.
    pub fn pretty(&self) -> String {
        fn go(f: &Fm, prec: u8, out: &mut String) {
            let (p, l, op, r, lp, rp) = match f {
                Top => return out.push('⊤'),
                Bot => return out.push('⊥'),
                Atom(s) => return out.push_str(s),
                Box(a) => { out.push('□'); return go(a, 4, out) }
                Dia(a) => { out.push('◇'); return go(a, 4, out) }
                Imp(a, b) if **b == Bot => { out.push('¬'); return go(a, 4, out) }
                And(a, b) => (3, a, " ∧ ", b, 3, 4),
                Or(a, b) => (2, a, " ∨ ", b, 2, 3),
                Imp(a, b) => (1, a, " ⊃ ", b, 2, 1),
            };
            if prec > p { out.push('(') }
            go(l, lp, out);
            out.push_str(op);
            go(r, rp, out);
            if prec > p { out.push(')') }
        }
        let mut s = String::new();
        go(self, 0, &mut s);
        s
    }
}

#[derive(Clone, PartialEq, Debug)]
enum Tok { Name(String), And, Or, Imp, Iff, Not, Box, Dia, Top, Bot, Open, Close }

fn lex(s: &str) -> Result<Vec<Tok>, String> {
    let c: Vec<char> = s.chars().collect();
    let at = |i: usize, p: &str| p.chars().enumerate().all(|(k, x)| c.get(i + k) == Some(&x));
    let table: [(&str, Tok); 30] = [
        ("<->", Tok::Iff), ("<=>", Tok::Iff), ("->", Tok::Imp), ("=>", Tok::Imp), ("/\\", Tok::And), ("\\/", Tok::Or),
        ("[]", Tok::Box), ("<>", Tok::Dia), ("&&", Tok::And), ("||", Tok::Or), ("&", Tok::And), ("|", Tok::Or),
        ("~", Tok::Not), ("!", Tok::Not), ("¬", Tok::Not), ("∧", Tok::And), ("∨", Tok::Or), ("→", Tok::Imp),
        ("⊃", Tok::Imp), ("↔", Tok::Iff), ("□", Tok::Box), ("◻", Tok::Box), ("◇", Tok::Dia), ("◊", Tok::Dia),
        ("⊤", Tok::Top), ("⊥", Tok::Bot), ("(", Tok::Open), (")", Tok::Close), ("⇒", Tok::Imp), ("⇔", Tok::Iff),
    ];
    let mut out = vec![];
    let mut i = 0;
    'next: while i < c.len() {
        if c[i].is_whitespace() { i += 1; continue }
        for (p, t) in &table {
            if at(i, p) { out.push(t.clone()); i += p.chars().count(); continue 'next }
        }
        if !c[i].is_ascii_alphabetic() { return Err(format!("unexpected character '{}'", c[i])) }
        let j = i;
        while i < c.len() && (c[i].is_ascii_alphanumeric() || c[i] == '_') { i += 1 }
        let w: String = c[j..i].iter().collect();
        out.push(match w.as_str() {
            "v" => Tok::Or, "T" | "true" => Tok::Top, "F" | "false" => Tok::Bot,
            "box" => Tok::Box, "dia" => Tok::Dia, _ => Tok::Name(w),
        });
    }
    Ok(out)
}

/// Loosest to tightest: `->`, `<->`, `v`, `&`, then `~`, `box`, `dia`.
pub fn parse(s: &str) -> Result<Fm, String> {
    struct P { t: Vec<Tok>, i: usize, depth: usize }
    impl P {
        fn eat(&mut self, t: &Tok) -> bool { let b = self.t.get(self.i) == Some(t); if b { self.i += 1 } b }
        fn imp(&mut self) -> Result<Fm, String> {
            self.depth += 1;
            if self.depth > 2000 { return Err("formula is nested too deeply".into()) }
            let l = self.iff()?;
            let r = if self.eat(&Tok::Imp) { Imp(l.into(), self.imp()?.into()) } else { l };
            self.depth -= 1;
            Ok(r)
        }
        fn iff(&mut self) -> Result<Fm, String> {
            let l = self.or()?;
            if !self.eat(&Tok::Iff) { return Ok(l) }
            let (l, r) = (Rc::new(l), Rc::new(self.iff()?));
            Ok(And(Imp(l.clone(), r.clone()).into(), Imp(r, l).into()))
        }
        fn or(&mut self) -> Result<Fm, String> {
            let mut l = self.and()?;
            while self.eat(&Tok::Or) { l = Or(l.into(), self.and()?.into()) }
            Ok(l)
        }
        fn and(&mut self) -> Result<Fm, String> {
            let mut l = self.un()?;
            while self.eat(&Tok::And) { l = And(l.into(), self.un()?.into()) }
            Ok(l)
        }
        fn un(&mut self) -> Result<Fm, String> {
            // unary operators are read in a loop so that long chains do not use the stack
            let mut ops = vec![];
            let mut f = loop {
                let t = self.t.get(self.i).cloned();
                self.i += 1;
                match t {
                    Some(t @ (Tok::Not | Tok::Box | Tok::Dia)) => ops.push(t),
                    Some(Tok::Name(w)) => break Atom(w.as_str().into()),
                    Some(Tok::Top) => break Top,
                    Some(Tok::Bot) => break Bot,
                    Some(Tok::Open) => {
                        let f = self.imp()?;
                        if !self.eat(&Tok::Close) { return Err("missing )".into()) }
                        break f;
                    }
                    Some(t) => return Err(format!("unexpected {t:?}")),
                    None => return Err("the formula ends too early".into()),
                }
            };
            for o in ops.into_iter().rev() {
                f = match o { Tok::Not => Imp(f.into(), Bot.into()), Tok::Box => Box(f.into()), _ => Dia(f.into()) }
            }
            Ok(f)
        }
    }
    let mut p = P { t: lex(s)?, i: 0, depth: 0 };
    let f = p.imp()?;
    if p.i < p.t.len() { return Err(format!("unexpected {:?} after the formula", p.t[p.i])) }
    Ok(f)
}
