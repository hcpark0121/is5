open Formula

let input = ref "" and tex = ref "" and tree = ref false and quick = ref false and json = ref false and html = ref ""
let limit = ref max_int
let usage = "usage: prover [-i file] [-t] [-j] [--html out.html] [-o proof.tex] [-q] [-l calls]\nOne formula per line. Example: box(a -> b) -> (dia a -> dia b)"
let spec = Arg.align [
  "-i", Arg.Set_string input, "file Read formulas from file (default: standard input)";
  "-t", Arg.Set tree, " Print the proof tree as text";
  "-j", Arg.Set json, " Print the result as JSON";
  "--html", Arg.Set_string html, "file Also write a page to view the results in";
  "-o", Arg.Set_string tex, "file Write the proof tree as TeX";
  "-q", Arg.Set quick, " Skip proof checking";
  "-l", Arg.Set_int limit, "n Limit search calls (report gave up if exceeded)" ]

let sequent show semi turn (s : Check.state) =
  let ctx l = String.concat ", " (List.rev_map show l) in
  let others = List.filter (fun (w, _) -> w <> s.here) s.worlds in
  Printf.sprintf "%s %s %s %s %s %s %s"
    (String.concat semi (List.rev_map (fun (w, l) -> Printf.sprintf "%d:{%s}" w (ctx l)) others)) turn
    (ctx s.global) turn (Printf.sprintf "%d:{%s}" s.here (ctx (List.assoc s.here s.worlds))) turn (show s.goal)

let rec text ind (Check.Node (name, s, _, kids)) =
  Printf.printf "%s%-5s %s\n" ind name (sequent Formula.print "; " "|-" s);
  List.iter (text (ind ^ "  ")) kids

let rec tex_formula f =
  let two a op b = "(" ^ tex_formula a ^ op ^ tex_formula b ^ ")" in
  match f with
  | Formula.Top -> "\\top" | Formula.Bot -> "\\bot"
  | Formula.Atom s -> "\\mathit{" ^ String.concat "\\_" (String.split_on_char '_' s) ^ "}"
  | Formula.Conj (a, b) -> two a "\\wedge " b | Formula.Disj (a, b) -> two a "\\vee " b
  | Formula.Imp (a, b) -> two a "\\supset " b
  | Formula.Box a -> "\\Box " ^ tex_formula a | Formula.Dia a -> "\\Diamond " ^ tex_formula a

let tex_rule n = List.assoc n
  ["init","\\mathit{Id}"; "FL","\\bot L"; "TR","\\top R"; "&R","\\wedge R"; "vR1","\\vee R_1"; "vR2","\\vee R_2";
   "->R","\\supset R"; "boxR","\\Box R"; "diaR","\\Diamond R"; "&L","\\wedge L"; "->L","\\supset L"; "vL","\\vee L"; "boxL","\\Box L"; "diaL","\\Diamond L"]

let rec tex_tree (Check.Node (name, s, _, kids)) =
  let braces = String.concat "\\{" (String.split_on_char '{' (sequent tex_formula ";\\ " "\\vdash" { s with worlds = s.worlds })) in
  Printf.sprintf "\\infer[%s]{%s}{%s}" (tex_rule name) braces (String.concat " & " (List.map tex_tree kids))

(* The same JSON as the Rust program, without the search record and countermodels *)
let pretty f =
  let rec go prec f =
    let two p l op r lp rp = let s = go lp l ^ op ^ go rp r in if prec > p then "(" ^ s ^ ")" else s in
    match f with
    | Formula.Top -> "⊤" | Formula.Bot -> "⊥" | Formula.Atom s -> s
    | Formula.Box a -> "□" ^ go 4 a | Formula.Dia a -> "◇" ^ go 4 a
    | Formula.Imp (a, Formula.Bot) -> "¬" ^ go 4 a
    | Formula.Conj (a, b) -> two 3 a " ∧ " b 3 4 | Formula.Disj (a, b) -> two 2 a " ∨ " b 2 3
    | Formula.Imp (a, b) -> two 1 a " ⊃ " b 2 1 in
  go 0 f
let rule n = List.assoc n
  ["init","Id"; "FL","⊥L"; "TR","⊤R"; "&R","∧R"; "vR1","∨R₁"; "vR2","∨R₂"; "->R","⊃R"; "boxR","□R"; "diaR","◇R";
   "&L","∧L"; "->L","⊃L"; "vL","∨L"; "boxL","□L"; "diaL","◇L"]
let rec tree_json b (Check.Node (name, (s : Check.state), on, kids)) =
  let ctx l = "[" ^ String.concat "," (List.rev_map (fun f -> "\"" ^ pretty f ^ "\"") l) ^ "]" in
  Printf.bprintf b {|{"rule":"%s","here":%d,"goal":"%s","global":%s,"worlds":[%s],"on":%s,"kids":[|} (rule name) s.here (pretty s.goal) (ctx s.global)
    (String.concat "," (List.rev_map (fun (w, l) -> Printf.sprintf "[%d,%s]" w (ctx l)) s.worlds))
    (match on with None -> "null" | Some (w, f) -> Printf.sprintf {|[%d,"%s"]|} w (pretty f));
  List.iteri (fun i k -> if i > 0 then Buffer.add_char b ','; tree_json b k) kids;
  Buffer.add_string b "]}"
let rec tree_size (Check.Node (_, _, _, kids)) = List.fold_left (fun n k -> n + tree_size k) 1 kids
let json_text s =
  let b = Buffer.create (String.length s) in
  String.iter (function
    | '"' | '\\' as c -> Buffer.add_char b '\\'; Buffer.add_char b c
    | c when c < ' ' -> Printf.bprintf b "\\u%04x" (Char.code c)
    | c -> Buffer.add_char b c) s;
  Buffer.contents b

let result_json f calls checked =
  let b = Buffer.create 4096 in
  let head status = Printf.bprintf b {|{"status":"%s","formula":"%s","calls":%d|} status (pretty f) calls in
  (match checked with
   | `Unprovable -> head "unprovable"
   | `Gave_up -> head "gave_up"
   | `Unchecked -> head "proved"; Buffer.add_string b {|,"checked":false|}
   | `Proved tr -> head "proved"; if tree_size tr <= 20_000 then (Buffer.add_string b {|,"proof":|}; tree_json b tr));
  Buffer.add_char b '}'; Buffer.contents b

(* The web page of ../docs with the results inside, as one file; page.ml is made from those files by the Makefile *)
let viewer results =
  let site = "https://hcpark0121.github.io/is5/" in
  let replace a b s =
    let n = String.length a in
    let rec at i = if String.sub s i n = a then i else at (i + 1) in
    let i = at 0 in String.sub s 0 i ^ b ^ String.sub s (i + n) (String.length s - i - n) in
  let script name text = replace (Printf.sprintf {|<script src="%s"></script>|} name) ("<script>\n" ^ text ^ "</script>") in
  (* no result may close the script element *)
  let data = String.concat "\\u003c" (String.split_on_char '<' (String.concat ",\n" results)) in
  Page.index
  |> replace {|<link rel="stylesheet" href="app.css">|} ("<style>\n" ^ Page.css ^ "</style>")
  |> replace {|href="about.html"|} (Printf.sprintf {|href="%sabout.html"|} site)
  |> script "text.js" ("const RESULTS = [" ^ data ^ "];\n" ^ Page.text)
  |> script "formula.js" Page.formula |> script "app.js" Page.app

let results = ref []
let run out line =
  let keep r = if !json then Printf.printf "%s\n%!" r; results := r :: !results in
  let say fmt = Printf.ksprintf (fun s -> if not !json then Printf.printf "%s\n%!" s) fmt in
  match Formula.parse line with
  | exception Failure m -> say "error: %s: %s" m line; keep (Printf.sprintf {|{"status":"error","message":"%s","input":"%s"}|} m (json_text line))
  | f ->
    let t = Sys.time () in
    let answer, st = Solve.solve ~limit:!limit f in
    let dt = Sys.time () -. t in
    let checked = match answer with
      | Solve.Unprovable -> say "%fs proof not found (%d calls)" dt st.calls; `Unprovable
      | Solve.Gave_up -> say "%fs gave up" dt; `Gave_up
      | Solve.Proved _ when !quick -> say "%fs proof found (%d calls)" dt st.calls; `Unchecked
      | Solve.Proved p ->
          match Check.run f (Lazy.force p) with
          | exception Solve.Too_big -> say "%fs proof found, too large to check (%d calls)" dt st.calls; `Unchecked
          | tr ->
              say "%fs proof found, checked (%d calls)" dt st.calls;
              if !tree && not !json then text "  " tr;
              Option.iter (fun ch -> Printf.fprintf ch "$$\n%s\n$$\n\n" (tex_tree tr)) out;
              `Proved tr in
    if !json || !html <> "" then keep (result_json f st.calls checked)

let () =
  Arg.parse spec (fun x -> raise (Arg.Bad ("Unknown argument: " ^ x))) usage;
  let ch = if !input = "" then stdin else open_in !input in
  let out = if !tex = "" then None else Some (open_out !tex) in
  Option.iter (fun o -> output_string o "\\documentclass{article}\n\\usepackage[a2paper,landscape]{geometry}\n\\usepackage{proof,amsmath,amssymb}\n\\begin{document}\n") out;
  let prompt () = if not !json && !input = "" && Unix.isatty Unix.stdin then print_string "> "; flush stdout in
  (try while true do
      prompt ();
      let l = String.trim (input_line ch) in
      if l = "q" || l = "quit" then raise End_of_file;
      if l <> "" then run out l
    done with End_of_file -> ());
  Option.iter (fun o -> output_string o "\\end{document}\n"; close_out o) out;
  if !html <> "" then begin
    let o = open_out_bin !html in
    output_string o (viewer (List.rev !results)); close_out o;
    prerr_endline ("wrote " ^ !html ^ ": open it in a browser")
  end
