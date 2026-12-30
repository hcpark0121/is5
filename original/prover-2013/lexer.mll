{
open Parser
open Def
exception Eof
}
rule token = parse
  [' ' '\t']	{token lexbuf}
| ['\n']	{EOL}
| 'T' {TOP}
| 'F' {BOT}
| "true" {TOP}
| "false" {BOT}
| '~' {NEG}
| "&" {CONJ}
| "v" {DISJ}
| "->" {IMP}
| "<->" {LEQ}
| "box" {BOX}
| "dia" {DIA}
| '(' {LPAREN}
| ')' {RPAREN}
| ['a'-'z' 'A'-'Z'] ['a'-'z' 'A'-'Z' '0'-'9' '_']* as lxm {ATOM(lxm)}
| eof		{raise Eof}

