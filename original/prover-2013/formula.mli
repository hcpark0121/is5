module type FormulaSig = sig
  type atom 
  type t = Top | Bot | Atom of atom | Conj of t*t
         | Disj of t*t | Imp of t*t | Box of t | Dia of t
  val parse : string -> t
  val print : t -> string
  val prec : t -> int
end;;

module Formula : FormulaSig


