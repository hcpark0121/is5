(* Independent proof checker. Uses only formulas (Formula.t), not the searcher's labels, polarities or derived rules.
   Tracks assumptions per world and checks each proof step against the connective's rule.
   If this checker is correct, search bugs cannot produce false proofs.
   The tree it returns shows every rule; init is allowed for any formula, not only for atoms. *)
open Formula

type world = int

type term =
  | Hyp of world * Formula.t * spine    (* Use an assumption from this world or the global context *)
  | TopR
  | AndR of term * term
  | OrR1 of term
  | OrR2 of term
  | ImpR of term
  | BoxR of world * term                (* Prove in a fresh world *)
  | DiaR of world * term                (* Choose an existing world for the proof *)
and spine =
  | Use                                 (* The assumption is the goal, in the current world *)
  | Absurd                              (* The assumption is ⊥ *)
  | Fst of spine
  | Snd of spine
  | App of term * spine
  | Case of term * term
  | Unbox of term
  | Open of world * term                (* Open a fresh world *)

exception Wrong of string

type state = { worlds : (world * Formula.t list) list; global : Formula.t list;
               here : world; goal : Formula.t }

(* Also return a proof tree: rule name, sequent, the assumption used by a left rule or init, premise trees *)
type tree = Node of string * state * (world * Formula.t) option * tree list

let wrong fmt = Printf.ksprintf (fun s -> raise (Wrong s)) fmt
let hyps st w = try List.assoc w st.worlds with Not_found -> wrong "no world %d" w
let fresh st w = if List.mem_assoc w st.worlds then wrong "world %d is not new" w
let add st w a =
  { st with worlds = List.map (fun (v, l) -> if v = w && not (List.mem a l) then (v, a :: l) else (v, l)) st.worlds }

let rec term st t =
  let node name kids = Node (name, st, None, kids) in
  match t, st.goal with
  | Hyp (w, a, s), _ ->
      if not (List.mem a (hyps st w) || List.mem a st.global) then
        wrong "%s is not available at %d" (Formula.print a) w;
      spine st w a s
  | TopR, Formula.Top -> node "TR" []
  | AndR (p, q), Formula.Conj (a, b) ->
      let p = term { st with goal = a } p in
      node "&R" [p; term { st with goal = b } q]
  | OrR1 p, Formula.Disj (a, _) -> node "vR1" [term { st with goal = a } p]
  | OrR2 p, Formula.Disj (_, b) -> node "vR2" [term { st with goal = b } p]
  | ImpR p, Formula.Imp (a, b) -> node "->R" [term { (add st st.here a) with goal = b } p]
  | BoxR (w, p), Formula.Box a ->
      fresh st w;
      node "boxR" [term { st with worlds = (w, []) :: st.worlds; here = w; goal = a } p]
  | DiaR (w, p), Formula.Dia a ->
      ignore (hyps st w); node "diaR" [term { st with here = w; goal = a } p]
  | _, g -> wrong "rule does not fit goal %s" (Formula.print g)

(* Prove the goal using a, which holds at world w *)
and spine st w a s =
  let node name kids = Node (name, st, Some (w, a), kids) in
  let known f = List.mem f st.global || List.mem f (hyps st w) in
  match s, a with
  | Use, _ -> if w = st.here && a = st.goal then node "init" [] else wrong "init mismatch"
  | Absurd, Formula.Bot -> node "FL" []
  (* the parts are already written down: no step needed *)
  | Fst s, Formula.Conj (a, b) when known a && known b -> spine st w a s
  | Snd s, Formula.Conj (a, b) when known a && known b -> spine st w b s
  | Fst s, Formula.Conj (a, b) -> node "&L" [spine (add (add st w a) w b) w a s]
  | Snd s, Formula.Conj (a, b) -> node "&L" [spine (add (add st w a) w b) w b s]
  | App (p, s), Formula.Imp (a, b) ->
      let p = term { st with here = w; goal = a } p in
      node "->L" [p; spine (add st w b) w b s]
  | Case (p, q), Formula.Disj (a, b) ->
      let p = term (add st w a) p in node "vL" [p; term (add st w b) q]
  | Unbox p, Formula.Box a -> node "boxL" [term { st with global = a :: st.global } p]
  | Open (v, p), Formula.Dia a ->
      fresh st v; node "diaL" [term { st with worlds = (v, [a]) :: st.worlds } p]
  | _, a -> wrong "spine does not fit %s" (Formula.print a)

let run goal t = term { worlds = [(0, [])]; global = []; here = 0; goal } t
