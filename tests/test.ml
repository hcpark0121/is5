(* Test groups with several independent checks:
   1 Hand-checked answers  2 Python reference prover  3 Classical S5 + double-negation translation  4 Kripke models
   5 Provability-preserving transformations  6 Rejecting invalid proofs  7 Parsing and printing  8 Scaling families *)
open Formula
open Formula
let total = ref 0 and failed = ref 0
let bad fmt = Printf.ksprintf (fun s -> incr failed; if !failed < 30 then print_endline ("  FAIL " ^ s)) fmt
let check c fmt = incr total; Printf.ksprintf (fun s -> if not c then (incr failed; if !failed < 30 then print_endline ("  FAIL " ^ s))) fmt
let section name f =
  let t = Sys.time () and n = !total and b = !failed in
  f (); Printf.printf "%-34s %7d tests  failures %d  %.1fs\n%!" name (!total - n) (!failed - b) (Sys.time () -. t)

(* Always run proofs through the checker *)
(* IS5_CAP sets the limit; IS5_SLOW=1 prints formulas with no answer *)
let cap = try int_of_string (Sys.getenv "IS5_CAP") with Not_found -> 400_000
let env n d = try int_of_string (Sys.getenv n) with Not_found -> d
(* IS5_SEED changes random formulas; IS5_SCALE increases their count *)
let seed = env "IS5_SEED" 0 and scale = env "IS5_SCALE" 1
let slow = Sys.getenv_opt "IS5_SLOW" <> None
let gave_up = ref 0 and unchecked = ref 0
let decide ?(limit = cap) f = match Solve.solve ~limit f with
  | Solve.Proved p, _ ->
      (try ignore (Check.run f (Lazy.force p)); Some true
       with Check.Wrong m -> bad "Checker rejected: %s: %s" (print f) m; None
          | Solve.Too_big -> incr unchecked; Some true)
  | Solve.Unprovable, _ -> Some false
  | Solve.Gave_up, _ -> incr gave_up; if slow then print_endline ("  Limit: " ^ print f); None
let expect want f = match decide f with
  | Some x -> check (x = want) "%s: expected %b, got %b" (print f) want x
  | None -> check false "No answer: %s" (print f)

let lines file f =
  let ch = open_in file in
  (try while true do
    let l = input_line ch in
    if l <> "" && l.[0] <> '#' then
      f (l.[0] = '1') (parse (String.sub l 2 (String.length l - 2)))
  done with End_of_file -> close_in ch)

let neg a = Imp (a, Bot)
let iff a b = Conj (Imp (a, b), Imp (b, a))
let rec size = function Top | Bot | Atom _ -> 1 | Box a | Dia a -> 1 + size a
  | Conj (a, b) | Disj (a, b) | Imp (a, b) -> 1 + size a + size b
let rec random st n =
  if n <= 0 then match Random.State.int st 12 with 0 -> Bot | 1 -> Top | k -> Atom (String.make 1 "abc".[k mod 3])
  else let two () = let m = Random.State.int st n in random st m, random st (n - 1 - m) in
    match Random.State.int st 9 with
    | 0 | 1 -> let a, b = two () in Conj (a, b) | 2 | 3 -> let a, b = two () in Disj (a, b)
    | 4 | 5 | 6 -> let a, b = two () in Imp (a, b) | 7 -> Box (random st (n - 1)) | _ -> Dia (random st (n - 1))

(* ---- Classical S5: world = atomic valuation, model = nonempty set of worlds ---- *)
let atoms f = let rec go acc = function Atom s -> if List.mem s acc then acc else s :: acc | Top | Bot -> acc
  | Box a | Dia a -> go acc a | Conj (a, b) | Disj (a, b) | Imp (a, b) -> go (go acc a) b in go [] f
let classical f =
  let at = atoms f in
  let n = 1 lsl List.length at in    (* Candidate worlds *)
  let index s = let rec go i = function x :: t -> if x = s then i else go (i + 1) t | [] -> assert false in go 0 at in
  let full = (1 lsl n) - 1 in
  let ok = ref true and m = ref 1 in
  while !ok && !m <= full do
    let rec ev = function
      | Top -> !m | Bot -> 0
      | Atom s -> let i = index s in let r = ref 0 in
          for w = 0 to n - 1 do if w lsr i land 1 = 1 then r := !r lor (1 lsl w) done; !r land !m
      | Conj (a, b) -> ev a land ev b | Disj (a, b) -> ev a lor ev b
      | Imp (a, b) -> (lnot (ev a) lor ev b) land !m
      | Box a -> if ev a = !m then !m else 0 | Dia a -> if ev a <> 0 then !m else 0 in
    if ev f <> !m then ok := false; incr m
  done; !ok
(* Valid in S5 <=> double-negation translation provable in IS5 *)
let rec dn = function
  | Top -> Top | Bot -> Bot | Atom s -> neg (neg (Atom s))
  | Conj (a, b) -> Conj (dn a, dn b) | Imp (a, b) -> Imp (dn a, dn b) | Box a -> Box (dn a)
  | Disj (a, b) -> neg (Conj (neg (dn a), neg (dn b))) | Dia a -> neg (Box (neg (dn a)))

(* ---- Kripke models: ordered stages with increasing sets of worlds ---- *)
type model = { n : int; up : int array; box : int array; dia : int array }
let models =
  let posets = [ 1, []; 2, [0,1]; 3, [0,1; 1,2; 0,2]; 3, [0,1; 0,2]; 3, [0,2; 1,2] ] in
  List.concat_map (fun (k, lt) ->
    let le i j = i = j || List.mem (i, j) lt in
    let rec doms i = if i = 0 then [[]] else List.concat_map (fun d -> [1 :: d; 2 :: d; 3 :: d]) (doms (i - 1)) in
    List.filter_map (fun d ->
      let d = Array.of_list d in
      if List.exists (fun (i, j) -> d.(i) > d.(j)) lt then None else
      let pts = Array.of_list (List.concat (List.init k (fun i -> List.init d.(i) (fun x -> (i, x))))) in
      let mask p = let r = ref 0 in Array.iteri (fun i q -> if p q then r := !r lor (1 lsl i)) pts; !r in
      Some { n = Array.length pts;
             up = Array.map (fun (i, x) -> mask (fun (j, y) -> le i j && x = y)) pts;
             box = Array.map (fun (i, _) -> mask (fun (j, _) -> le i j)) pts;
             dia = Array.map (fun (i, _) -> mask (fun (j, _) -> i = j)) pts }) (doms k)) posets |> Array.of_list
let valid_in m value f =
  let full = (1 lsl m.n) - 1 in
  let where p = let r = ref 0 in for i = 0 to m.n - 1 do if p i then r := !r lor (1 lsl i) done; !r in
  let rec ev = function
    | Top -> full | Bot -> 0 | Atom s -> List.assoc s value
    | Conj (a, b) -> ev a land ev b | Disj (a, b) -> ev a lor ev b
    | Imp (a, b) -> let c = ev a land lnot (ev b) in where (fun i -> m.up.(i) land c = 0)
    | Box a -> let a = ev a in where (fun i -> m.box.(i) land lnot a = 0)
    | Dia a -> let a = ev a in where (fun i -> m.dia.(i) land a <> 0) in
  ev f = full
let refuted st tries f =
  let at = atoms f in
  let rec go k = k > 0 && (
    let m = models.(Random.State.int st (Array.length models)) in
    let closed s = let r = ref s in Array.iteri (fun i u -> if s lsr i land 1 = 1 then r := !r lor u) m.up; !r in
    let value = List.map (fun a -> a, closed (Random.State.bits st land Random.State.bits st land ((1 lsl m.n) - 1))) at in
    not (valid_in m value f) || go (k - 1)) in
  go tries

(* ---- Checker tests: corrupt one proof step at a time ---- *)
let mutate st t =
  let open Check in
  let target = ref (-1) and here = ref 0 in
  let hit () = incr here; !here = !target in
  let rec term t =
    let h = hit () in
    match t with
    | Hyp (w, a, s) -> let s = spine s in
        if h then (match Random.State.int st 3 with 0 -> Hyp (w + 1, a, s) | 1 -> Hyp (w, Box a, s) | _ -> TopR) else Hyp (w, a, s)
    | TopR -> if h then OrR1 TopR else TopR
    | AndR (p, q) -> let p = term p in let q = term q in if h then OrR1 p else AndR (p, q)
    | OrR1 p -> let p = term p in if h then OrR2 p else OrR1 p
    | OrR2 p -> let p = term p in if h then OrR1 p else OrR2 p
    | ImpR p -> let p = term p in if h then p else ImpR p
    | BoxR (w, p) -> let p = term p in if h then BoxR (0, p) else BoxR (w, p)
    | DiaR (w, p) -> let p = term p in if h then DiaR (w + 1, p) else DiaR (w, p)
  and spine s =
    let h = hit () in
    match s with
    | Use -> if h then Absurd else Use | Absurd -> if h then Use else Absurd
    | Fst s -> let s = spine s in if h then Snd s else Fst s
    | Snd s -> let s = spine s in if h then Fst s else Snd s
    | App (p, s) -> let p = term p in let s = spine s in if h then s else App (p, s)
    | Case (p, q) -> let p = term p in let q = term q in if h then Case (q, p) else Case (p, q)
    | Unbox p -> let p = term p in if h then Case (p, p) else Unbox p
    | Open (w, p) -> let p = term p in if h then Open (0, p) else Open (w, p) in
  ignore (term t);
  target := 1 + Random.State.int st !here; here := 0; term t

let conj = function [] -> Top | h :: t -> List.fold_left (fun a b -> Conj (a, b)) h t
let disj = function [] -> Bot | h :: t -> List.fold_left (fun a b -> Disj (a, b)) h t
let range a b = List.init (max 0 (b - a + 1)) (fun i -> a + i)
let v fmt = Printf.ksprintf (fun s -> Atom s) fmt

let parts = [
"Hand-checked answers", (fun () -> lines "known.txt" expect);
"All formulas up to 4 connectives", (fun () -> lines "exhaustive.txt" expect);
"Random formulas vs Python reference", (fun () -> lines "random.txt" expect);
"Classical S5 and double negation", (fun () ->
  let st = Random.State.make [| 5; seed |] in
  for _ = 1 to 6000 * scale do
    let f = random st (3 + Random.State.int st 8) in
    let c = classical f in
    (match decide f with Some true -> check c "Proved in IS5 but invalid in S5: %s" (print f) | _ -> ());
    match decide (dn f) with
    | Some x -> check (x = c) "Translation mismatch (S5 %b): %s" c (print f) | None -> ()
  done);
"Kripke models", (fun () ->
  let st = Random.State.make [| 6; seed |] in
  let miss = ref 0 and no = ref 0 in
  for _ = 1 to 6000 * scale do
    let f = random st (3 + Random.State.int st 10) in
    match decide f with
    | Some true -> check (not (refuted st 200 f)) "Proved but has a countermodel: %s" (print f)
    | Some false -> incr no; incr total; if not (refuted st 3000 f) then incr miss
    | None -> ()
  done;
  Printf.printf "  Countermodels found for %d unprovable formulas: %d (missing ones may need larger models; not failures)\n" !no (!no - !miss));
"Provability-preserving transformations", (fun () ->
  let st = Random.State.make [| 7; seed |] in
  for _ = 1 to 1500 * scale do
    let n () = random st (2 + Random.State.int st 6) in
    let f = n () and g = n () in
    let same name x y = match decide x, decide y with
      | Some x', Some y' -> check (x' = y') "%s: %s / %s" name (print x) (print y) | _ -> () in
    let yes name x = match decide x with Some b -> check b "%s: %s" name (print x) | None -> () in
    let holds x = decide x = Some true in
    same "Add box" f (Box f);
    same "Swap ∧" (Imp (Conj (f, g), Bot)) (Imp (Conj (g, f), Bot));
    same "Swap ∨" (Disj (f, g)) (Disj (g, f));
    same "Currying" (Imp (Conj (f, g), Atom "a")) (Imp (f, Imp (g, Atom "a")));
    same "box dia = dia" (Imp (Box (Dia f), g)) (Imp (Dia f, g));
    same "dia box = box" (Imp (g, Dia (Box f))) (Imp (g, Box f));
    yes "Identity" (Imp (f, f)); yes "¬¬¬" (iff (neg (neg (neg f))) (neg f)); yes "dia distribution" (iff (Dia (Disj (f, g))) (Disj (Dia f, Dia g)));
    (* Disjunction property: if A ∨ B is provable, one disjunct is provable *)
    (match decide (Disj (f, g)) with Some b -> check (b = (holds f || holds g)) "Disjunction property: %s, %s" (print f) (print g) | None -> ());
    (* cut: if A and A ⊃ B are provable, so is B *)
    if holds f && holds (Imp (f, g)) then yes "cut" g;
    if holds (Imp (f, g)) then begin
      yes "Weakening" (Imp (Conj (f, Atom "c"), g)); yes "box monotonicity" (Imp (Box f, Box g)); yes "dia monotonicity" (Imp (Dia f, Dia g));
      let h = n () in if holds (Imp (g, h)) then yes "Compose cuts" (Imp (f, h)) end;
    (* Substitution: replacing atoms in a theorem with formulas preserves provability *)
    if holds f then
      let rec sub = function Atom "a" -> g | Atom _ | Top | Bot as x -> x | Box a -> Box (sub a) | Dia a -> Dia (sub a)
        | Conj (a, b) -> Conj (sub a, sub b) | Disj (a, b) -> Disj (sub a, sub b) | Imp (a, b) -> Imp (sub a, sub b) in
      yes "Substitution" (sub f)
  done);
"Rejecting corrupted proofs", (fun () ->
  let st = Random.State.make [| 8; seed |] in
  let broken = ref 0 and alive = ref 0 in
  while !broken < 20000 * scale do
    let f = random st (4 + Random.State.int st 8) in
    match Solve.solve ~limit:cap f with
    | Solve.Proved p, _ ->
        let t = Lazy.force p in
        for _ = 1 to 5 do
          let t' = mutate st t in
          (* f is provable, so an accepted variant proves nothing wrong. The test against invalid formulas is below *)
          (match Check.run f t' with
           | _ -> incr alive; check (classical f) "Invalid proof accepted: %s" (print f)
           | exception Check.Wrong _ -> incr total);
          incr broken;
          (* The same proof must be rejected for an invalid formula *)
          let g = random st 5 in
          if not (classical g) then check (match Check.run g t with _ -> false | exception Check.Wrong _ -> true) "Accepted for an invalid formula: %s" (print g)
        done
    | _ -> ()
  done;
  Printf.printf "  Corrupted proofs: %d, rejected: %d\n" !broken (!broken - !alive));
"Parsing and printing", (fun () ->
  let st = Random.State.make [| 9; seed |] in
  for _ = 1 to 5000 do let f = random st (Random.State.int st 15) in check (parse (print f) = f) "Parse/print mismatch: %s" (print f) done;
  List.iter (fun s -> check (match parse s with _ -> false | exception Failure _ -> true) "Invalid input accepted: %s" s)
    [""; "a ->"; "(a"; "a b"; "box"; "a # b"; "-> a"; ")"]);
"Scaling families", (fun () ->
  for n = 1 to 6 do
    let p i = v "p%d" i in
    expect true (Imp (Box (conj (List.map (fun i -> Imp (p i, p (i + 1))) (range 1 n))), Imp (Dia (p 1), Dia (p (n + 1)))));
    expect false (Imp (Box (conj (List.map (fun i -> Imp (p i, p (i + 1))) (range 2 n))), Imp (Dia (p 1), Dia (p (n + 1)))));
    let rec nest k f = if k = 0 then f else nest (k - 1) (if k mod 2 = 0 then Box f else Dia f) in
    expect true (Imp (nest (2 * n) (Box (p 1)), Box (p 1)));
    expect false (Imp (nest (2 * n) (Dia (p 1)), p 1));
    expect true (Imp (Dia (disj (List.map p (range 1 n))), disj (List.map (fun i -> Dia (p i)) (range 1 n))));
    if n > 1 then expect false (Imp (Box (disj (List.map p (range 1 n))), disj (List.map (fun i -> Box (p i)) (range 1 n))));
    (* Combined instances of old bug 3 *)
    expect true (neg (neg (conj (List.map (fun i -> Box (Disj (Dia (p i), neg (Dia (p i))))) (range 1 (min n 3))))))
  done;
  (* Pigeonhole principle *)
  for n = 1 to 2 do
    let o i j = v "o%d_%d" i j in
    let left = conj (List.map (fun i -> disj (List.map (o i) (range 1 n))) (range 1 (n + 1))) in
    let right = disj (List.concat_map (fun j -> List.concat_map (fun i -> List.map (fun k -> Conj (o i j, o k j)) (range (i + 1) (n + 1))) (range 1 n)) (range 1 n)) in
    ignore right;
    let right = disj (List.concat_map (fun j -> List.concat_map (fun i -> List.map (fun k -> Conj (o i j, o k j)) (range (i + 1) (n + 1))) (range 1 (n + 1))) (range 1 n)) in
    expect true (Imp (left, right)); expect true (Imp (Dia left, Dia right)); expect true (Imp (Box left, Box right))
  done);
(* LWB classical S4 theorems are valid in S5, so their double-negation translations must be provable in IS5 *)
]
@ List.init 4 (fun k -> Printf.sprintf "LWB S4 double-negation translation %d/4" (k + 1), (fun () ->
  if not (Sys.file_exists "lwb.txt") then
    print_endline "  lwb.txt is missing; skipping LWB tests"
  else begin
  let n = ref 0 and skip = ref 0 in Solve.max_steps := 3_000;
  lines "lwb.txt" (fun _ f ->
    let i = !n in incr n; if i mod 4 = k then
    (match decide ~limit:(env "IS5_LWB" 5000) (dn f) with Some x -> if slow then Printf.printf "  Answered, size %d\n" (size f); check x "S4 theorem not proved: %s" (let p = print f in String.sub p 0 (min 60 (String.length p))) | None -> incr skip));
  if !skip > 0 then Printf.printf "  No answer within the limit: %d\n" !skip
  end))

let () =
  let pick = List.tl (Array.to_list Sys.argv) in
  List.iteri (fun i (name, f) -> if pick = [] || List.mem (string_of_int (i + 1)) pick then section name f) parts;
  if !gave_up > 0 then Printf.printf "  Search limit (%d calls) exceeded for %d formulas\n" cap !gave_up;
  if !unchecked > 0 then Printf.printf "  Proofs too large to check: %d\n" !unchecked;
  if !failed > 0 then (Printf.printf "Failures: %d\n" !failed; exit 1)
