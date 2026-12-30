module type LabelSig = sig
  type t
  type map

  val compare : t -> t -> comparison
  val empty : map

  val add : map -> Formula.t -> map
  val find : map -> Formula.t -> t
  val iter : map -> 'a -> (t -> 'a -> 'a) -> 'a
end;;

module Label : LabelSig


