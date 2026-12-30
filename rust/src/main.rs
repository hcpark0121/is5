//! `is5 [-t] [-q] [-j] [--html out.html] [-l calls] [-c expected.txt] [file]`:
//! one formula per line, from a file or standard input.
use is5::{answer_json, check::Tree, decide, formula::parse, result_json, viewer, Verdict};
use std::io::{BufRead, Read};
use std::time::Instant;

fn show(t: &Tree, ind: usize) {
    let s = &t.state;
    let ctx = |l: &Vec<is5::formula::Fm>| l.iter().map(|f| f.pretty()).collect::<Vec<_>>().join(", ");
    let others: Vec<_> = s.worlds.iter().filter(|w| w.0 != s.here).map(|(w, l)| format!("{w}:{{{}}}", ctx(l))).collect();
    let here = &s.worlds.iter().find(|w| w.0 == s.here).unwrap().1;
    println!("{:ind$}{:<4} {} ⊢ {} ⊢ {}:{{{}}} ⊢ {}", "", t.rule, others.join("; "), ctx(&s.global), s.here, ctx(here), s.goal.pretty());
    for k in &t.kids { show(k, ind + 2) }
}

fn run() -> i32 {
    let (mut tree, mut quick, mut json, mut limit, mut expected, mut file, mut page) = (false, false, false, u64::MAX, None, None, None);
    let mut results = vec![];
    let mut args = std::env::args().skip(1);
    while let Some(a) = args.next() {
        match a.as_str() {
            "-t" => tree = true,
            "-q" => quick = true,
            "-j" => json = true,
            "--html" => page = Some(args.next().expect("--html needs a file name")),
            "-l" => limit = args.next().and_then(|x| x.parse().ok()).expect("-l needs a number"),
            "-c" => expected = args.next(),
            "-h" | "--help" => { println!("is5 [-t tree] [-q do not unfold the proof] [-j JSON] [--html out.html: also write a page to view the results in] [-l calls] [-c expected.txt] [file]"); return 0 }
            _ => file = Some(a),
        }
    }
    if let Some(p) = expected {
        // lines "1<tab>formula" or "0<tab>formula"
        let (mut n, mut bad, mut gave) = (0, 0, 0);
        for l in std::fs::read_to_string(&p).expect("cannot read file").lines() {
            let Some((want, f)) = l.split_once('\t') else { continue };
            let f = parse(f).unwrap_or_else(|e| panic!("{l}: {e}"));
            n += 1;
            let got = match decide(&f, limit, 1_000_000).0 { Verdict::Proved(..) => "1", Verdict::Unprovable => "0", _ => { gave += 1; continue } };
            if got != want { bad += 1; println!("wrong: expected {want}, got {got}: {f}") }
        }
        println!("{p}: {n} formulas, {bad} wrong, {gave} gave up");
        return (bad > 0) as i32;
    }
    let input: Box<dyn Read> = match &file { Some(p) => Box::new(std::fs::File::open(p).expect("cannot open file")), None => Box::new(std::io::stdin()) };
    for l in std::io::BufReader::new(input).lines() {
        let l = l.unwrap();
        if l.trim().is_empty() { continue }
        let f = match parse(&l) { Ok(f) => f, Err(e) => {
            let r = answer_json(&l, limit);
            if json { println!("{r}") } else { println!("error: {e}: {l}") }
            results.push(r);
            continue
        } };
        let t = Instant::now();
        let (v, calls) = decide(&f, limit, if quick { 0 } else { 5_000_000 });
        let dt = t.elapsed().as_secs_f64();
        if json || page.is_some() {
            let r = result_json(&f, &v, calls, 20_000);
            if json { println!("{r}") }
            if page.is_some() { results.push(r) }
            if json { continue }
        }
        match v {
            Verdict::Proved(Some((_, tr)), _) => { println!("{dt:.6}s proof found, checked ({calls} calls)"); if tree { show(&tr, 2) } }
            Verdict::Proved(None, n) => println!("{dt:.6}s proof found, checked with sharing, {} steps as a tree ({calls} calls)", if n == u64::MAX { "over 10^19".into() } else { n.to_string() }),
            Verdict::Unprovable => println!("{dt:.6}s proof not found ({calls} calls)"),
            Verdict::GaveUp => println!("{dt:.6}s gave up"),
        }
    }
    if let Some(p) = page {
        std::fs::write(&p, viewer(&results)).expect("cannot write the page");
        eprintln!("wrote {p}: open it in a browser");
    }
    0
}

fn main() {
    // the search is recursive; give it a large stack
    let r = std::thread::Builder::new().stack_size(4 << 30).spawn(run).unwrap().join();
    std::process::exit(r.unwrap_or(101));
}
