(* Derived rules: fully decompose a single focused assumption.
   twigs = formulas to prove along the focus, head = the trunk action. *)
open Label
open Labellookup

(* Path from the assumption to the head, used to build a proof for the checker. *)
type step = Fst | Snd | Arg of Label.t

type head =
  | Box of Label.t             (* Add to the global context *)
  | Dia of Label.t             (* Create a fresh world with this formula *)
  | Disj of Label.t * Label.t  (* Split into two branches *)
  | Init of Label.t            (* Close an atomic goal *)
  | Bot                        (* Close any goal *)

type t = { path : step list; twigs : Label.t list; head : head }

let rec derive lookup path l =
  let make head =
    let path = List.rev path in
    [{ path; head; twigs = List.filter_map (function Arg a -> Some a | _ -> None) path }] in
  match LabelLookup.find lookup l with
  | LabelLookup.Top, _ -> []
  | LabelLookup.Bot, _ -> make Bot
  | LabelLookup.Atom, LabelLookup.L _ -> []   (* An atom that cannot occur as a goal *)
  | LabelLookup.Atom, _ -> make (Init l)
  | LabelLookup.Conj (a, b), _ ->
      derive lookup (Fst :: path) a @ derive lookup (Snd :: path) b
  | LabelLookup.Imp (a, b), _ -> derive lookup (Arg a :: path) b
  | LabelLookup.Disj (a, b), _ -> make (Disj (a, b))
  | LabelLookup.Box a, _ -> make (Box a)
  | LabelLookup.Dia a, _ -> make (Dia a)

(* Label → rules for using that formula as an assumption; empty if it cannot be an assumption. *)
let generate lmap lookup =
  let rules = Array.make (Label.size lmap + 1) [] in
  Label.iter lmap () (fun l () ->
    match snd (LabelLookup.find lookup l) with
    | LabelLookup.L (s1, s2) | LabelLookup.LR (s1, s2)
      when s1 = LabelLookup.L1 || s2 = LabelLookup.L2 ->
        rules.(l) <- derive lookup [] l
    | _ -> ());
  rules
