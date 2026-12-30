
module type FormulaSig = sig
  type atom = string
  type t = Top | Bot | Atom of atom | Conj of t*t
         | Disj of t*t | Imp of t*t | Box of t | Dia of t 
  val parse : string -> t
  val print : t -> string
  val prec : t -> int
end;;

module Formula : FormulaSig = struct
  type atom = string
  type t = Top | Bot | Atom of atom | Conj of t*t
         | Disj of t*t | Imp of t*t | Box of t | Dia of t

  (* parser produce Def.t type AST which needs to be converted into Formula.t
		 The conversion is straight forward *)
  let rec convert f = 
    match f with
      Def.Top -> Top
    | Def.Bot -> Bot
    | Def.Atom s -> Atom s
    | Def.Conj (a, b) -> Conj (convert a, convert b)
    | Def.Disj (a, b) -> Disj (convert a, convert b)
    | Def.Imp  (a, b) -> Imp (convert a, convert b)
    | Def.Box a -> Box (convert a)
    | Def.Dia a -> Dia (convert a)
		| Def.Neg a -> Imp (convert a, Bot)

  let parse s =
		let s = s ^ "\n" in 
    try
      let lexbuf = Lexing.from_string s in
        convert (Parser.main Lexer.token lexbuf)
    with Lexer.Eof -> failwith "unexpected end of input"
       | Parsing.Parse_error -> failwith "parse error"

  (* Separate tokens for parsing (the old version printed box a as the atom boxa) *)
  let rec print f =
    let two a op b = "(" ^ print a ^ " " ^ op ^ " " ^ print b ^ ")" in
    match f with
      Top -> Def.top
    | Bot -> Def.bot
    | Atom s -> s
    | Conj (a,b) -> two a Def.conj b
    | Disj (a,b) -> two a Def.disj b
    | Imp (a,b) -> two a Def.imp b
    | Box a -> Def.box ^ " " ^ print a
    | Dia a -> Def.dia ^ " " ^ print a

  let prec f =
    match f with
      Top -> 1
    | Bot -> 1
    | Atom p -> 1
    | Box f1 -> 2
    | Dia f1 -> 2
    | Conj (f1, f2) -> 3
    | Disj (f1, f2) -> 4
    | Imp (f1, f2) -> 5
end;;


