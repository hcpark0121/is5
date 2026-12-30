(* Process a formula: labels → polarities → derived rules → search → check *)
open Formula
open Label
open Labellookup

(* The proof is too large to expand, so the independent checker cannot check it *)
exception Too_big
let max_steps = ref 100_000

type answer =
  | Proved of Check.term Lazy.t
  | Unprovable
  | Gave_up            (* Limit exceeded; does not mean unprovable *)

let solve ?limit f =
  let lmap = Label.labeling f in
  let lookup = LabelLookup.build f lmap in
  let rules = Rule.generate lmap lookup in
  Sequent.Bits.size := Label.size lmap / 8 + 1;
  match Sequent.search ?limit lookup rules (Label.find lmap f) with
  | Some p, st ->
      let size = Label.size lmap / 8 + 1 in
      Proved (lazy (if not (Sequent.fits !max_steps p) then raise Too_big; Sequent.Bits.size := size; Sequent.elaborate (Label.formulas lmap) p)), st
  | None, st -> Unprovable, st
  | exception Sequent.Limit -> Gave_up, { Sequent.calls = Option.value limit ~default:0; depth = 0; pruned = 0 }
