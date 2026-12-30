# Tests

No wrong answer was found in the current OCaml and Rust programs. Times are from an Apple M5 Ultra.

"Repeated" says when the numbers were last reproduced. **Final** means with the published programs on 30 December 2026. **Earlier** means during the revision, before the last changes to the programs, which concerned output and the record of the search.

## Answers

| Test | Size | Result | Repeated | Command |
|---|---:|---|---|---|
| Answers worked out by hand | 59 | all as expected | final, GitHub (Rust) | `make -C tests test`, `cargo test --release` |
| Every formula with at most 4 connectives over `a` and `F`, against a separate Python procedure (`reference.py`) | 80,306 | 25,107 provable, 55,199 not; all agree. About 1 second for each program | final, GitHub (Rust) | the same two |
| Random formulas against the same Python procedure | 12,000 | 6,000 provable, 6,000 not; all agree | final, GitHub (Rust) | the same two |
| The procedure verified in Lean, on every formula with at most 3 connectives | 4,146 | 1,218 provable, 2,928 not; Lean, OCaml and Rust agree | final | `cd lean && lake env lean --run Compare.lean 3` |
| Larger random formulas, OCaml against Rust | 60,000 | 18,228 provable, 41,772 not; all agree | final | `gen_large.py` with seeds 1, 2, 3 and 20000 |
| Classical S5 through double negation | 7,586 | all agree | final | `make -C tests test` |
| Changes that must keep a formula provable (cut, substitution, disjunction property and others) | 17,178 | all hold | final | `make -C tests test` |

## Evidence for each answer

| Test | Size | Result | Repeated | Command |
|---|---:|---|---|---|
| Countermodels for "not provable" in the 80,306 formulas | 55,199 | found for all | final, GitHub | `cargo test --release` |
| The same in the 12,000 random formulas | 6,000 | found for all | final, GitHub | `cargo test --release` |
| The same in the 60,000 larger formulas | 41,772 | found for all; 23 of them needed an SMT solver | earlier | `countermodels.py` for the hard cases |
| Provable formulas evaluated in finite Kripke models | 6,000 | true in all of them | final | `make -C tests test` |
| Damaged proofs given to the proof checkers | 20,000 in OCaml, 120,000 in Rust | none accepted for an unprovable formula | final, GitHub (Rust) | `make -C tests test`, `cargo test --release` |

## Benchmark

Theorems from the [Logics Workbench collection](https://doi.org/10.1023/A:1006249507577), translated by double negation. The files are not included; `lwb.py` rebuilds ours from the collection, and without them the OCaml test program skips this part.

| Program | Proved | Time | Repeated |
|---|---:|---|---|
| Rust | 53 of 53 | 51 in under 1 second each, one in 3 seconds, the hardest in about 5 minutes | 52 final, the hardest one earlier |
| OCaml | 39 of 53 | limit of 10 seconds each | earlier |

All of them are provable, and they have a similar shape, so they say little about speed on other formulas.

## The 2013 program

On 3,000 random formulas it proved nothing false, missed 22 provable formulas, and gave no answer within one second on 79 others.

## Machine-checked proofs

| | Checked | Repeated | Command |
|---|---|---|---|
| Coq scripts of 2013 on Rocq 9.3 | cut elimination, without axioms. 166 declarations in 22 files are identical to the originals | final | `make -C coq && make -C coq check` |
| Lean 4 | the search procedure stops and is correct, among others. No `sorry`; only the standard axioms `propext`, `Classical.choice` and `Quot.sound` | final, GitHub | `cd lean && lake build` |

## What is not covered

- GitHub runs the Rust tests and the Lean build. The OCaml tests and the Coq scripts were run by hand.
- The web page was tested in Chrome only.
- Tests cannot show that the programs are right on every formula. What is proved and what is not is listed in the [main README](../README.md#what-has-been-proved-and-by-what).
