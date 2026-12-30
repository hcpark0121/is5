(* Backward search. A sequent is (other worlds, global context, current world, goal); contexts are sets of formula labels.

   Termination and completeness (paper/ch5-revised.tex):
   - Keep contexts normalized: remove global formulas from worlds and discard worlds contained in others.
   - Prune a branch when a sequent repeats on it.
     New assumptions change the sequent, allowing □A and ◇A to be proved again.
   The old version forbade reusing □A even after assumptions grew, missing proofs (old bug 3). *)
open Label
open Labellookup

(* Label sets: equal sets have equal strings *)
module Bits = struct
  let size = ref 1
  let empty () = String.make !size '\000'
  let mem s i = Char.code s.[i lsr 3] land (1 lsl (i land 7)) <> 0
  let add s i =
    if mem s i then s else begin
      let b = Bytes.of_string s in
      Bytes.set b (i lsr 3) (Char.chr (Char.code s.[i lsr 3] lor (1 lsl (i land 7))));
      Bytes.unsafe_to_string b end
  let remove s i =
    if not (mem s i) then s else begin
      let b = Bytes.of_string s in
      Bytes.set b (i lsr 3) (Char.chr (Char.code s.[i lsr 3] land lnot (1 lsl (i land 7)) land 255));
      Bytes.unsafe_to_string b end
  let is_empty s = let rec go i = i < 0 || (s.[i] = '\000' && go (i - 1)) in go (String.length s - 1)
  let subset a b =
    let rec go i = i < 0 || (Char.code a.[i] land lnot (Char.code b.[i]) = 0 && go (i - 1)) in
    a == b || go (String.length a - 1)
  (* a ⊆ b ∪ c *)
  let subset2 a b c =
    let rec go i = i < 0 || (Char.code a.[i] land lnot (Char.code b.[i] lor Char.code c.[i]) = 0 && go (i - 1)) in
    go (String.length a - 1)
  let diff a b =
    if is_empty b then a
    else String.init (String.length a) (fun i -> Char.chr (Char.code a.[i] land lnot (Char.code b.[i])))
  let elements s =
    let r = ref [] in
    for i = String.length s * 8 - 1 downto 0 do if mem s i then r := i :: !r done; !r
end

module Table = Hashtbl.Make (struct
  type t = string
  let equal = String.equal
  let hash s = let h = ref 5381 in String.iter (fun c -> h := !h * 33 + Char.code c) s; !h land max_int
end)

type seq = { frame : string list; global : string; here : string; goal : Label.t }

(* Search proofs. Worlds are identified by their contents at that step (None = current world). *)
type proof =
  | Id of Label.t
  | TopR
  | AndR of proof * proof
  | OrR1 of proof
  | OrR2 of proof
  | ImpR of Label.t * proof
  | BoxR of proof
  | DiaR of string option * proof
  | Left of string option * Label.t * Rule.t * proof list * proof list  (* twigs, trunks *)

type result = Yes of proof | No of int    (* No d: a branch was pruned at a repeated ancestor at depth d *)

exception Limit

let normalize s =
  let here = Bits.diff s.here s.global in
  let ws = List.sort_uniq compare (List.map (fun w -> Bits.diff w s.global) s.frame) in
  let ws = List.filter (fun w -> not (Bits.subset w here)) ws in
  let ws = List.filter (fun w -> not (List.exists (fun v -> v <> w && Bits.subset w v) ws)) ws in
  { s with frame = ws; here }

let key s = String.concat "" (string_of_int s.goal :: "|" :: s.global :: s.here :: s.frame)

type stats = { mutable calls : int; mutable depth : int; mutable pruned : int }

(* Maximum sequents per goal to keep for inclusion checks *)
let keep = try int_of_string (Sys.getenv "IS5_KEEP") with Not_found -> 64

let search ?(limit = max_int) lookup (rules : Rule.t list array) goal =
  let stats = { calls = 0; depth = 0; pruned = 0 } in
  let proved = Table.create 1024 and refuted = Table.create 1024 and path = Table.create 256 in
  let connective =
    let t = Array.init (Array.length rules) (fun l ->
      if l = 0 then LabelLookup.Top else fst (LabelLookup.find lookup l)) in
    fun l -> t.(l) in
  (* Is assumption a present or directly implied by smaller assumptions?
     B implies A⊃B and B∨C; global A implies □A; A in any world implies ◇A. *)
  let rec known s w a = Bits.mem w a || Bits.mem s.global a || implied s w a
  and implied s w a = match connective a with
    | LabelLookup.Top -> true
    | LabelLookup.Conj (b, c) -> known s w b && known s w c
    | LabelLookup.Disj (b, c) -> known s w b || known s w c
    | LabelLookup.Imp (_, b) -> known s w b
    | LabelLookup.Box b -> known s (Bits.empty ()) b
    | LabelLookup.Dia b -> somewhere s b
    | LabelLookup.Atom | LabelLookup.Bot -> false
  and somewhere s b = known s s.here b || List.exists (fun w -> known s w b) s.frame in
  (* Remove assumptions implied by smaller ones; they can be recovered, preserving provability. *)
  let reduce s =
    (* For goals ⊥, □A and ◇A, the current world does not affect the answer; use an empty world. *)
    let s = match connective s.goal with
      | LabelLookup.Bot | LabelLookup.Box _ | LabelLookup.Dia _ when not (Bits.is_empty s.here) ->
          { s with frame = s.here :: s.frame; here = Bits.empty () }
      | _ -> s in
    let s = normalize s in
    let clean in_global w =
      let w' = if in_global then Bits.empty () else w in
      List.fold_left (fun acc a -> if implied s w' a then Bits.remove acc a else acc) w (Bits.elements w) in
    let g = clean true s.global and h = clean false s.here and f = List.map (clean false) s.frame in
    let s = if g = s.global && h = s.here && f = s.frame then s
      else normalize { s with global = g; here = h; frame = f } in
    (* Drop a world if everything in it is known at another one. The completeness proof needs this (paper, Lemma 9). *)
    let covered w v = List.for_all (known s v) (Bits.elements w) in
    let keep w = not (covered w s.here) && not (List.exists (fun v -> v <> w && covered w v) s.frame) in
    if List.for_all keep s.frame then s else { s with frame = List.filter keep s.frame } in
  (* Reuse results by inclusion.
     Failure with more assumptions implies failure here; success with fewer implies success here. *)
  let n = Array.length rules in
  let expand s =   (* Add all directly implied formulas *)
    let fill w = let r = ref w in
      for a = 1 to n - 1 do if known s w a then r := Bits.add !r a done; !r in
    let ws = fill s.here :: List.map fill s.frame in
    { s with global = fill s.global; here = List.hd ws; frame = List.tl ws } in
  let below s t =  (* Each world of s fits in a world of t; current maps to current *)
    (* Worlds of t can also use its global assumptions *)
    let fits w v = Bits.subset2 w v t.global in
    Bits.subset s.global t.global && fits s.here t.here
    && List.for_all (fun w -> fits w t.here || List.exists (fits w) t.frame) s.frame in
  let failures = Array.make n [] and successes = Array.make n [] in
  let rec take k = function x :: t when k > 0 -> x :: take (k - 1) t | _ -> [] in
  let remember_failure s =
    let t = expand s in
    failures.(s.goal) <- t :: take keep (List.filter (fun u -> not (below u t)) failures.(s.goal)) in
  let remember_success s p =
    successes.(s.goal) <- (s, p) :: take keep (List.filter (fun (u, _) -> not (below s u)) successes.(s.goal)) in
  (* Tentative failure due to a repeated ancestor; the value is the shallowest dependency depth.
     Valid only while that ancestor remains on the branch.
     Confirm it if the ancestor fails; discard it if the ancestor is proved. *)
  let assumed : (int ref * seq) Table.t = Table.create 256 in
  let trail = ref [] and trail_size = ref 0 in
  let push k s d = let r = ref d in
    Table.replace assumed k (r, s); trail := (k, r) :: !trail; incr trail_size in
  let rec pop_to n f = if !trail_size > n then match !trail with
    | (k, r) :: t -> trail := t; decr trail_size; let s = snd (Table.find assumed k) in Table.remove assumed k; f k s; pop_to n f
    | [] -> () in
  let rec prove depth s =
    (* before reducing: that may leave the world where the goal is at hand *)
    if Bits.mem s.here s.goal || Bits.mem s.global s.goal then Yes (Id s.goal) else
    let s = reduce s in
    let k = key s in
    match Table.find_opt proved k with
    | Some p -> Yes p
    | None ->
    if Table.mem refuted k then No max_int else
    match Table.find_opt path k with
    | Some d -> stats.pruned <- stats.pruned + 1; No d
    | None ->
    match Table.find_opt assumed k with
    | Some (d, _) -> No !d
    | None ->
    if List.exists (below s) failures.(s.goal) then No max_int else
    match List.find_opt (fun (t, _) -> below t s) successes.(s.goal) with
    | Some (_, p) -> Yes p
    | None ->
      stats.calls <- stats.calls + 1;
      if stats.calls > limit then raise Limit;
      if depth > stats.depth then stats.depth <- depth;
      Table.add path k depth;
      let mark = !trail_size in
      let r = step depth s in
      Table.remove path k;
      (match r with
       | Yes p -> pop_to mark (fun _ _ -> ()); Table.replace proved k p; remember_success s p; r
       | No d when d >= depth ->
           let fix k s = Table.replace refuted k (); remember_failure s in
           pop_to mark fix; fix k s; No max_int
       | No d ->
           let rec lower n l = if n > mark then match l with
             | (_, r) :: t -> if !r > d then r := d; lower (n - 1) t | [] -> () in
           lower !trail_size !trail; push k s d; r)

  and step depth s =
    let lowest = ref max_int in
    let prove s = match prove (depth + 1) s with
      | Yes p -> Some p
      | No d -> if d < !lowest then lowest := d; None in
    let fail () = No !lowest in
    let worlds =
      let others = List.map (fun w -> (Some w, w)) s.frame in
      match connective s.goal with
      | LabelLookup.Bot | LabelLookup.Box _ | LabelLookup.Dia _ when others <> [] -> others
          (* reduce emptied the current world; only others contains actual worlds. *)
      | _ -> (None, s.here) :: others in
    let content = function None -> s.here | Some w -> w in
    let replace w c = match w with
      | None -> { s with here = c }
      | Some w -> { s with frame = c :: List.filter (fun v -> v <> w) s.frame } in
    let go_to w = match w with
      | None -> s
      | Some w -> { s with frame = s.here :: List.filter (fun v -> v <> w) s.frame; here = w } in
    (* Does the rule add a new assumption? *)
    let useful w (r : Rule.t) = match r.head with
      | Rule.Box a -> not (known s (Bits.empty ()) a)
      | Rule.Dia a -> not (somewhere s a)
      | Rule.Disj (a, b) -> not (known s (content w) a || known s (content w) b)
      | Rule.Init a -> w = None && a = s.goal
      | Rule.Bot -> true in
    let trunks w (r : Rule.t) = match r.head with
      | Rule.Box a -> [{ s with global = Bits.add s.global a }]
      | Rule.Dia a -> [{ s with frame = Bits.add (Bits.empty ()) a :: s.frame }]
      | Rule.Disj (a, b) ->
          [replace w (Bits.add (content w) a); replace w (Bits.add (content w) b)]
      | Rule.Init _ | Rule.Bot -> [] in
    let rec all = function
      | [] -> Some []
      | s :: t -> match prove s with
          | None -> None
          | Some p -> Option.map (fun ps -> p :: ps) (all t) in
    (* Try larger formulas first; this can cut LWB search calls by a factor of 100 *)
    let hyps w = List.rev (Bits.elements w) in
    let globals = hyps s.global in
    let candidates = List.concat_map (fun (w, c) ->
      List.concat_map (fun a -> List.filter_map (fun r -> if useful w r then Some (w, a, r) else None) rules.(a))
        (hyps c @ globals)) worlds in
    (* For goal ⊥, any rule may be invertible: deriving ⊥ here also proves each twig A.
       To avoid returning here while proving A, require its initial steps to add new assumptions. *)
    let rec grows new_world w a = match connective a with
      | LabelLookup.Top -> true
      | LabelLookup.Imp (b, c) -> not (if new_world then somewhere s b else known s w b) || grows new_world w c
      | LabelLookup.Conj (b, c) -> grows new_world w b && grows new_world w c
      | LabelLookup.Box b -> grows true (Bits.empty ()) b
      | _ -> false in
    let goal_is_bot = connective s.goal = LabelLookup.Bot in
    let free, costly = List.partition (fun (w, _, (r : Rule.t)) ->
      r.twigs = [] || (goal_is_bot && List.for_all (grows false (content w)) r.twigs)) candidates in
    (* Once all twigs are proved, commit to the trunks: new assumptions follow from the original one,
       so if a trunk fails, this sequent fails. No other rules need to be tried. *)
    let exception Dead in
    let apply (w, a, (r : Rule.t)) =
      match all (List.map (fun t -> { (go_to w) with goal = t }) r.twigs) with
      | None -> None
      | Some ps ->
          match all (trunks w r) with
          | None -> raise Dead
          | Some qs -> Some (Left (w, a, r, ps, qs)) in
    let commit = function Some p -> Yes p | None -> fail () in
    let one f s = Option.map f (prove s) in
    let rec first = function
      | [] -> fail ()
      | f :: t -> match f () with Some p -> Yes p | None -> first t in
    let weight (_, _, (r : Rule.t)) = match r.head with
      | Rule.Init _ | Rule.Bot -> if r.twigs = [] then 0 else 2
      | Rule.Box _ | Rule.Dia _ -> if r.twigs = [] then 1 else 4
      | Rule.Disj _ -> if r.twigs = [] then 3 else 5 in
    let free = List.stable_sort (fun a b -> compare (weight a) (weight b)) free in
    let goal_first = match connective s.goal with
      | LabelLookup.Imp _ | LabelLookup.Box _ | LabelLookup.Conj _ -> true | _ -> false in
    if Bits.mem s.here s.goal || Bits.mem s.global s.goal then Yes (Id s.goal)
    else try match connective s.goal, free with
    | LabelLookup.Top, _ -> Yes TopR
    (* Try only one invertible rule *)
    | _, x :: _ when weight x < 3 || not goal_first -> commit (apply x)
    | LabelLookup.Imp (a, b), _ ->
        commit (one (fun p -> ImpR (a, p)) { s with here = Bits.add s.here a; goal = b })
    | LabelLookup.Box a, _ ->
        commit (one (fun p -> BoxR p) { s with frame = s.here :: s.frame; here = Bits.empty (); goal = a })
    | LabelLookup.Conj (a, b), _ ->
        (match prove { s with goal = a } with
         | None -> fail ()
         | Some p -> commit (one (fun q -> AndR (p, q)) { s with goal = b }))
    | c, _ ->
        let right = match c with
          | LabelLookup.Disj (a, b) ->
              [(fun () -> one (fun p -> OrR1 p) { s with goal = a });
               (fun () -> one (fun p -> OrR2 p) { s with goal = b })]
          | LabelLookup.Dia a ->
              List.map (fun (w, _) () -> one (fun p -> DiaR (w, p)) { (go_to w) with goal = a }) worlds
          | _ -> [] in
        first (right @ List.map (fun x () -> apply x)
          (List.stable_sort (fun a b -> compare (weight a) (weight b)) costly))
    with Dead -> fail ()
  in
  let start = { frame = []; global = Bits.empty (); here = Bits.empty (); goal } in
  let r = prove 0 start in
  (match r with Yes p -> Some p | No _ -> None), stats

(* Does the expanded tree fit within max steps? Expanding shared proofs can cause exponential growth *)
let fits max proof =
  let n = ref 0 in
  let rec go p =
    incr n; if !n > max then raise Exit;
    match p with
    | Id _ | TopR -> ()
    | AndR (p, q) -> go p; go q
    | OrR1 p | OrR2 p | ImpR (_, p) | BoxR p | DiaR (_, p) -> go p
    | Left (_, _, _, ps, qs) -> List.iter go ps; List.iter go qs in
  try go proof; true with Exit -> false

(* Convert to a checker proof. Actual worlds may have more assumptions than during search,
   so match each search world to one containing all its assumptions. *)
let elaborate (formulas : Formula.Formula.t array) proof =
  let next = ref 0 in
  let fresh () = incr next; !next in
  let rec go worlds global here p =
    let content w = List.assoc w worlds in
    let locate = function
      | None -> here
      | Some c ->
          let ok (_, d) = List.for_all (fun a -> Bits.mem d a || Bits.mem global a) (Bits.elements c) in
          fst (List.find ok worlds) in
    let add w a = List.map (fun (v, c) -> if v = w then (v, Bits.add c a) else (v, c)) worlds in
    match p with
    | Id a -> Check.Hyp (here, formulas.(a), Check.Use)
    | TopR -> Check.TopR
    | AndR (p, q) -> let p = go worlds global here p in Check.AndR (p, go worlds global here q)
    | OrR1 p -> Check.OrR1 (go worlds global here p)
    | OrR2 p -> Check.OrR2 (go worlds global here p)
    | ImpR (a, p) -> Check.ImpR (go (add here a) global here p)
    | BoxR p -> let w = fresh () in Check.BoxR (w, go ((w, Bits.empty ()) :: worlds) global w p)
    | DiaR (w, p) -> let w = locate w in Check.DiaR (w, go worlds global w p)
    | Left (w, a, r, twigs, trunks) ->
        let w = locate w in
        ignore (content w);
        let rec along path twigs = match path, twigs with
          | Rule.Fst :: path, _ -> Check.Fst (along path twigs)
          | Rule.Snd :: path, _ -> Check.Snd (along path twigs)
          | Rule.Arg _ :: path, p :: twigs ->
              let p = go worlds global w p in Check.App (p, along path twigs)
          | [], [] -> (match r.head, trunks with
              | Rule.Init _, [] -> Check.Use
              | Rule.Bot, [] -> Check.Absurd
              | Rule.Box b, [p] -> Check.Unbox (go worlds (Bits.add global b) here p)
              | Rule.Dia b, [p] ->
                  let v = fresh () in
                  Check.Open (v, go ((v, Bits.add (Bits.empty ()) b) :: worlds) global here p)
              | Rule.Disj (b, c), [p; q] ->
                  let p = go (add w b) global here p in Check.Case (p, go (add w c) global here q)
              | _ -> assert false)
          | _ -> assert false in
        Check.Hyp (w, formulas.(a), along r.path twigs)
  in go [(0, Bits.empty ())] (Bits.empty ()) 0 proof
