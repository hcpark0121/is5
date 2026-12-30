/- Runs the verified procedure on every formula with at most `n` connectives over `a` and F.
   Output format is that of tests/exhaustive.txt. -/
import Is5.Search
open Is5
def shw : Fm → String
  | .top => "T" | .bot => "F" | .atom s => s
  | .and a b => s!"({shw a} & {shw b})" | .or a b => s!"({shw a} v {shw b})" | .imp a b => s!"({shw a} -> {shw b})"
  | .box a => s!"box {shw a}" | .dia a => s!"dia {shw a}"
partial def all (n : Nat) : List Fm := if n = 0 then [.atom "a", .bot] else
  ((all (n-1)).flatMap fun a => [Fm.box a, .dia a]) ++ (List.range n).flatMap fun i =>
    (all i).flatMap fun a => (all (n-1-i)).flatMap fun b => [Fm.and a b, .or a b, .imp a b]
def main (args : List String) : IO Unit := do
  let n := (args[0]?.bind String.toNat?).getD 2
  for i in List.range (n+1) do for f in all i do
    IO.println s!"{if decideIS5 f then 1 else 0}\t{shw f}"
