open Formula
open Label
open Labellookup
open Rule
open Sequent


let target_path = ref "./result.tex"
let no_proof = ref false
let script = ref ""
let input_path = ref ""

let usage = "usage: " ^ Sys.argv.(0) ^ " [-i input_file] [-o output_tex] [-n] [-s shell_script]"

let speclist = [
  ("-i", Arg.String (fun s -> input_path := s), ": set optional input file path");
  ("-o", Arg.String (fun s -> target_path := s), ": set optional file path for tex file");
  ("-n", Arg.Set no_proof, ": this switch prevent proof search");
  ("-s", Arg.String (fun s -> script := s), ": shell scripts which runs after generating tex output file")]

let () = 
  Arg.parse speclist (fun x -> raise (Arg.Bad ("Bad arguments : " ^ x))) usage;;

let quit_loop = ref false;;

let prove str = 
  let outfile = open_out (! target_path) in

  let f = try Formula.parse str 
          with Parsing.Parse_error -> raise (Failure "Parsing.Parse_error") in
  let lmap = Label.labeling f in
  let l = Label.find lmap f in
  let lookup = LabelLookup.build f lmap in
  let rule_map = Rule.rule_gen lmap lookup in
  let seq = Sequent.create l in

  let formula_tex = "\n" ^ (Label.print_tex f lmap) ^ "\n\n" in
  let rules_tex = Rule.print_map lmap rule_map in
  let proof_tex = 
    if !no_proof then "" else
    let t = Sys.time() in 
    try 
      ("$$\n" ^ (
        let proof = Sequent.prove_fun seq lookup rule_map in
        let _ = Printf.printf "%fs proof found.\n" (Sys.time() -. t) in
        Sequent.print_proof seq proof lookup rule_map
       ) ^ "\n$$\n\n")
    with Sequent.No_proof -> 
      let _ = Printf.printf "%fs proof not found\n" (Sys.time() -. t) in
        "proof not found"
  in
  let _ = output_string outfile (Latex.template formula_tex rules_tex proof_tex) in
  let _ = close_out outfile in
    ();;

let trim_last_slash str =
  let last = if str="" then "" else (String.sub str (String.length str - 1) 1) in
  let trunc_last str = if str="" then "" else (String.sub str 0 (String.length str - 1)) in
    if last = "\\" then (trunc_last str)
    else str;;

let is_last_slash str = 
  let last = if str="" then "" else (String.sub str (String.length str - 1) 1) in
    last = "\\";;


let input_from_file _ = 
  let infile = open_in (!input_path) in
  let quit_loop = ref false in
    while not !quit_loop do
      let str = try input_line infile with End_of_file -> quit_loop:=true; "q" in
      if str="q" or str="quit" then 
        quit_loop:=true
      else (if !quit_loop then () else (
        try 
          let _ = prove str in
          let _ = if !script="" then 0 else (Sys.command (!script)) in
            ()
        with Failure str -> print_endline str
      ))
    done;;

let input_from_typing _ =
  while not !quit_loop do
    print_string "> ";
    let str = ref "" in
    let cont_input = ref true in
      while !cont_input do
        let input = read_line () in
          str := !str ^ (trim_last_slash input);
          cont_input := is_last_slash input 
      done;
    let str = !str in
    if str="q" or str="quit" then
      quit_loop := true
    else
      try
        let _ =  prove str in
        let _ = if !script="" then 0 else (Sys.command (!script)) in
          ()
      with Failure str -> print_endline str
  done;;


if !input_path="" then input_from_typing () else input_from_file ()
