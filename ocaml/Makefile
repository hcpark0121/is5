LIB = def.ml parser.mli parser.ml lexer.ml formula.ml label.ml labellookup.mli labellookup.ml rule.ml check.ml sequent.ml solve.ml
OPT = ocamlopt -O3 -w +a-4-9-26-27-32..42-44-45-48-70 -I +unix unix.cmxa
all: prover
page.ml: embed.sh $(wildcard ../docs/*.html ../docs/*.css ../docs/*.js)
	@sh embed.sh > page.ml
gen: lexer.mll parser.mly
	@ocamllex -q lexer.mll; ocamlyacc parser.mly
prover: gen page.ml $(wildcard *.ml)
	@$(OPT) $(LIB) page.ml prover.ml -o prover 2>&1 | grep -v "O3" || true
clean:
	rm -f *.cm* *.o prover lexer.ml parser.ml parser.mli page.ml
.PHONY: all gen clean
