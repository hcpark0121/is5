# Re-examining my 2014 thesis with AI: Lean alongside Coq, Rust alongside OCaml

*Proof search for the intuitionistic modal logic IS5: the original, its errors, and a repaired version.*

[한국어](README.ko.md)

In 2014 I wrote a master's thesis at POSTECH about a logic called IS5: a set of rules, a program that searches for proofs, and Coq proofs about the rules. At the end of 2026, with AI systems proving mathematics in Lean, I wondered what would happen if I gave one my old thesis.

It found real errors. The Coq proofs hold, but the search procedure I had proved by hand does not always stop, and my program misses some proofs. This is what came out of it:

| | 2014 | 2026, with AI |
|---|---|---|
| Paper | search procedure proved by hand | re-examined: errors found, procedure replaced, [paper rewritten](docs/is5-revisited.pdf) |
| Machine-checked proofs | Coq: cut elimination | the Coq scripts still hold, and run on Rocq 9.3. New in **Lean**: the search procedure stops and is correct |
| Prover | OCaml | the OCaml program repaired, and a new one in **Rust** that also runs [in the browser](https://hcpark0121.github.io/is5/) |
| Tests | | [over 100,000 formulas](#test-results), three programs against each other |

The Lean proofs are not a translation of the Coq proofs. They cover the part that had only been proved by hand.

> **Who checked this?** I am the author of the thesis, and I made this revision with the AI system Claude. I have not checked every part of it myself, and nobody else has either. What was checked by machine and what was not is [listed below](#what-has-been-proved-and-by-what).

- **Try it:** [the prover in your browser](https://hcpark0121.github.io/is5/). Type a formula and see its proof, or a small situation where it fails.
- **Read it:** [the revised paper](docs/is5-revisited.pdf), with a list of the known errors in the thesis.

## Three versions

| | Version | What it is |
|---|---|---|
| 2014 | [Master's thesis](original/thesis-2014/thesis.pdf) | The calculus, a Coq proof of cut elimination, a search procedure proved by hand, and an OCaml prover |
| 2018 | [Manuscript with Hyeonseung Im and Sungwoo Park](http://pl.postech.ac.kr/IS5/submission.pdf), submitted for publication | Rewritten and corrected from the thesis. It refines the bookkeeping that is meant to stop the search and states the relation to earlier work. See the [project page](http://pl.postech.ac.kr/IS5/) and [its prover](https://github.com/hyeonseung/is5prover) |
| 2026 | [Revised paper](docs/is5-revisited.pdf), this repository | The thesis re-examined with an AI system. The bookkeeping is replaced, the new proofs are largely checked in Lean, and there is a new prover in Rust |

The 2018 manuscript is linked, not copied. It has other authors, and they have not reviewed the 2026 version.

## What the logic says

In ordinary logic a statement is true or not. In IS5 it is true *at a place*. Two symbols talk about places:

| | as a statement | as a program |
|---|---|---|
| `□A` (box) | A holds everywhere | code that can run on any machine |
| `◇A` (dia) | A holds somewhere | a value that lives on some machine |

```
□(A ⊃ B) ⊃ □A ⊃ □B      provable
◇(A ∨ B) ⊃ ◇A ∨ ◇B      provable
◇A ∧ ◇B ⊃ ◇(A ∧ B)      not provable: A and B may hold at different places
A ∨ ¬A                  not provable: nobody has said which side holds
```

"Not provable" does not mean "false". It means that the formula cannot be relied on in every situation. Such a situation, a few places with a note of what is true at each, is called a *model*, and the prover draws one in which the formula fails.

A proof can also be read as a program that does the job. If there is no proof, no such program exists. The logic is *intuitionistic*: to prove "A or B" you have to say which one, so proofs can be run. For example, suppose a database is on some machine, and we have a query that can run on any machine that has the database. Can we get the number here?

```
◇db ⊃ □(db ⊃  num) ⊃ num     not provable: the number stays on the other machine
◇db ⊃ □(db ⊃ □num) ⊃ num     provable: the result is something that can travel
```

## What the thesis was about

*Bidirectional Proof Search Procedure for Intuitionistic Modal Logic IS5* asked a computer to decide whether a formula has a proof, and to find one. It had three parts:

1. **A set of rules** (a sequent calculus) that keeps track of several places at once, with a separate list for what is true everywhere. A Coq proof showed that lemmas are never needed (*cut elimination*). So a search only has to look at pieces of the formula itself.
2. **Derived rules.** First look at the formula and work out which big steps are possible with it. Then search backwards from the goal with these big steps.
3. **Bookkeeping** meant to stop the search from going in circles.

Part 1 builds on the multi-context calculus and decision procedure of [Galmiche and Salhi (2010)](https://doi.org/10.1007/978-3-642-17511-4_15), and part 2 on the IS4 procedure of [Heilala and Pientka (2007)](https://doi.org/10.1007/978-3-540-73595-3_9). The thesis did not say clearly enough how much of part 1 was already in the former. The 2018 manuscript does.

## What was wrong in the thesis, and what is fixed

The thesis claims that its search procedure always stops and finds every proof. That claim is false as printed, and so is the hand proof I gave for it. The main idea, deciding IS5 by searching backwards with derived rules, survives.

The 2018 manuscript had already dealt with some of these points: it no longer refills the bookkeeping too early, and it allows a step to be repeated once new hypotheses arrive. The table compares the thesis with this version.

| Part | Verdict | Now |
|---|---|---|
| 1. Rules and cut elimination | right in Coq; one of the three statements is misprinted in the text | the 2013 Coq scripts run on Rocq 9.3 with every statement unchanged |
| 2. Derived rules | right idea; the forward calculus used to obtain them was misprinted and incomplete | derived directly from the formula, proved correct in Lean |
| 3. Bookkeeping | wrong: the printed procedure runs forever on `¬(A ∧ B) ⊃ B` | replaced |
| The 2013 program | avoided most loops but missed proofs, such as `¬¬□(◇A ∨ ¬◇A)` | repaired |
| Benefit of bookkeeping | the idea is right: recording what was tried avoids repeated work. The stated bound, a loop check in O(log n) instead of O(n) per step, does not hold, because those records do not catch every loop | only the bound is withdrawn; the new procedure also records the sequents it visits |

The mistake in one picture: a search is a walk through a maze. A door is the goal together with the place where you stand, and the keys are the hypotheses you hold. The old bookkeeping remembered only doors. Sometimes that failed to notice a circle, and sometimes it refused to try a door again after a new key had been found. The new procedure turns back only when both the door and all the keys are the same. There are finitely many combinations, so it always stops.

## What has been proved, and by what

| Statement | Checked by |
|---|---|
| Cut elimination for the calculus | Coq / Rocq |
| Derived rules prove exactly the same formulas | Lean 4 |
| The basic procedure always stops, and answers yes exactly for provable formulas | Lean 4 (`decideIS5_iff`) |
| Provable formulas are true in all Kripke models | Lean 4 |
| The shortcuts used by the fast programs lose no proofs | partly Lean 4, partly by hand (paper, Section 5) |
| Formulas true in all Kripke models are provable | by hand in the thesis, using Galmiche and Salhi |
| The OCaml and Rust programs implement the procedure correctly | tests only |

If a program says "provable", you do not have to trust the search. The proof is passed to a small separate checker. Very large proofs are an exception: the OCaml program reports them as unchecked, and the Rust program checks them in a compressed form with code that is closer to the search. If it says "not provable" and shows a countermodel, that settles it. Without one you rely on the argument above and on the [tests](#test-results).

**What is still open.** The basic procedure is proved correct in Lean for *every* formula. The fast programs take shortcuts. That no shortcut ever loses a proof rests partly on an argument by hand, so for formulas nobody has tested, "not provable" without a countermodel is only as good as that argument. Moving the rest of it to Lean would close the gap.

## Test results

No wrong answer was found in the current programs.

| Test | Formulas | Result |
|---|---:|---|
| Every formula with at most 4 connectives, over one atom and `F` | 80,306 | OCaml, Rust and an independent Python procedure agree |
| Random formulas | 12,000 | the same three agree |
| Every formula with at most 3 connectives | 4,146 | the procedure verified in Lean agrees with OCaml and Rust |
| Larger random formulas | 60,000 | OCaml and Rust agree |
| "Not provable" answers in the sets of 80,306, 12,000 and 60,000 | 102,971 | a finite countermodel was found for every one |
| Theorems from [a standard benchmark](https://doi.org/10.1023/A:1006249507577) | 53 | Rust proves all 53, OCaml 39 within 10 seconds each |
| The **2013** program on random formulas | 3,000 | misses 22 proofs, no answer within a second on 79, proves nothing false |

[tests/README.md](tests/README.md) has the full list, how to run each test, and which ones run automatically on GitHub.

Some formulas are out of reach. Deciding IS5 is at least as hard as deciding intuitionistic propositional logic (PSPACE-hard), and the known bound for this procedure is doubly exponential. Of the 53 benchmark theorems, the Rust program proves 51 in under a second each, and the hardest takes about five minutes. The browser version gives up earlier because it has less stack space.

## Repository

| Folder | Contents |
|---|---|
| `original/` | the thesis, the 2013 OCaml program and the 2013 Coq scripts, unchanged except that the PDF leaves out the pages with signatures, student number, acknowledgements and CV |
| `paper/` | source of the revised paper |
| `ocaml/` | the 2013 prover, repaired |
| `rust/` | a new and faster prover, also compiled for the browser |
| `coq/` | the Coq scripts for Rocq 9.3 |
| `lean/` | the new proofs |
| `examples/` | small formulas to start with |
| `tests/` | expected answers and the test program |
| `docs/` | the web page |

```sh
# Rust
(cd rust && cargo run --release -- -t ../examples/basic.txt)
# also write a page with the viewer of the web version; it works offline
rust/target/release/is5 --html result.html examples/basic.txt
# OCaml 5
make -C ocaml && ocaml/prover -t -i examples/basic.txt
ocaml/prover --html result.html -i examples/basic.txt
make -C tests test
# Rocq 9.3 and Lean 4
make -C coq -j8 && make -C coq check
(cd lean && lake build)
# rebuild the web page's prover
rustup target add wasm32-unknown-unknown
(cd rust && cargo build --release --lib --target wasm32-unknown-unknown && cp target/wasm32-unknown-unknown/release/is5.wasm ../docs/)
# finite countermodels for the hard cases; the benchmark, if you have the LWB files
uv run --with z3-solver python tests/countermodels.py tests/countermodels.txt
python3 tests/lwb.py <LWB folder> && rust/target/release/is5 -q tests/lwb_dn.txt
```

Formulas are written with `box`, `dia`, `&`, `v`, `->`, `<->`, `~`, `T`, `F`. The Rust program and the web page also accept `□ ◇ ∧ ∨ ⊃ ↔ ¬ ⊤ ⊥`.

## How the revision was made

Lean barely existed when I wrote the thesis: the project began in 2013, and Coq was the usual choice. Coq was where I put the rules, and the search procedure stayed on paper. That is where the errors were.

On 30 December 2026 I gave the thesis and the old code to Claude Opus 5.6. In about four hours it

- read the thesis and the code, and found the errors;
- replaced the faulty part of the procedure and rewrote the paper;
- repaired the OCaml program and wrote a new one in Rust, which also runs in the browser;
- wrote new proofs in Lean;
- built the tests, compared the programs with an independent decision procedure, and searched for countermodels.

OpenAI's Codex brought the Coq scripts to the current version and reviewed the revised proofs in three rounds. It found two gaps, which were then repaired. I set the goals, asked questions and decided what to publish. Anything said to be proved by machine you can run yourself. The hand proofs may still contain mistakes; please open an issue if you find one.

Sungwoo Park supervised the original thesis. The errors in it were mine.

## Looking back

What drew me to this subject as a student was the idea of a logical system together with a program that finds proofs and a program that checks them. I imagined that one day people would no longer carry out proofs in mathematics and logic by hand. Machines would work them out, and we would only need to run a checker. Every theory that can be stated in logic would be written in a logical system and handled by programs.

Then the age of AI arrived. Watching models solve hard mathematical problems and verify the answers in Lean, I was reminded of what I used to care about, and of this thesis.

So I tried it, and I was amazed. AI went through the whole thesis again, corrected it, checked the code, moved it to new languages, ran it, and packaged the result you see here.

A world is coming in which people put more of their effort into deciding what to do, and leave carrying it out and verifying it to AI. AI can now turn ideas into statements of a logical system and produce proofs of them, and a program can check those proofs. Put together, these open up new ground.

## Citing

```bibtex
@misc{park2026is5,
  author = {Hyungchul Park},
  title  = {Bidirectional Proof Search for the Intuitionistic Modal Logic {IS5}, Revisited},
  year   = {2026},
  note   = {Prepared with the AI system Claude; not every detail was checked by a person},
  url    = {https://github.com/hcpark0121/is5}
}
```

## References

- H. Park. *Bidirectional Proof Search Procedure for Intuitionistic Modal Logic IS5*. Master's thesis, POSTECH, 2014. [PDF](original/thesis-2014/thesis.pdf)
- S. Heilala and B. Pientka. Bidirectional decision procedures for the intuitionistic propositional modal logic IS4. CADE-21, 2007. [doi:10.1007/978-3-540-73595-3_9](https://doi.org/10.1007/978-3-540-73595-3_9)
- D. Galmiche and Y. Salhi. Label-free proof systems for intuitionistic modal logic IS5. LPAR-16, 2010. [doi:10.1007/978-3-642-17511-4_15](https://doi.org/10.1007/978-3-642-17511-4_15)
- A. Simpson. *The Proof Theory and Semantics of Intuitionistic Modal Logic*. PhD thesis, University of Edinburgh, 1994. [era.ed.ac.uk/handle/1842/407](https://era.ed.ac.uk/handle/1842/407)
- T. Murphy VII, K. Crary, R. Harper and F. Pfenning. A symmetric modal lambda calculus for distributed computing. LICS 2004. [doi:10.1109/LICS.2004.1319623](https://doi.org/10.1109/LICS.2004.1319623)
- P. Balsiger, A. Heuerding and S. Schwendimann. A benchmark method for the propositional modal logics K, KT, S4. *Journal of Automated Reasoning* 24, 2000. [doi:10.1023/A:1006249507577](https://doi.org/10.1023/A:1006249507577)

## License

Code is under the MIT license, except the 2013 OCaml prover in `original/prover-2013/` and its repaired version in `ocaml/`. The project page released that prover under the GNU LGPL 2.1, and both folders keep that license. The thesis and the paper are © Hyungchul Park.
