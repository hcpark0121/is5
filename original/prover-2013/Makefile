
CMOS1 = lexer.cmo parser.cmo def.cmo formula.cmo label.cmo labellookup.cmo 

prover: prover.ml sequent.cmo rule.cmo latex.cmo
	ocamlc -c prover.ml
	ocamlc -o prover $(CMOS1) latex.cmo rule.cmo sequent.cmo unix.cma prover.cmo 

sequent.cmo: sequent.mli sequent.ml rule.cmo latex.cmo
	ocamlc -c sequent.mli
	ocamlc -c sequent.ml

result_output: docs/result.tex
	pdflatex -output-directory=docs docs/result.tex; sudo cp docs/result.pdf /var/www/

doc: docs/research_note.tex
	pdflatex -output-directory=docs docs/research_note.tex; sudo cp docs/research_note.pdf /var/www/
 
rule.cmo: rule.mli rule.ml labellookup.cmo label.cmo formula.cmo
	ocamlc -c rule.mli
	ocamlc -c rule.ml

labellookup.cmo: labellookup.mli labellookup.ml label.cmo
	ocamlc -c labellookup.mli
	ocamlc -c labellookup.ml

label.cmo: label.mli label.ml formula.mli formula.cmo
	ocamlc -c label.mli
	ocamlc -c label.ml

formula.cmo: formula.mli formula.ml parser.cmo lexer.cmo def.cmo
	ocamlc -c formula.mli
	ocamlc -c formula.ml

parser.cmo: lexer.mll parser.mly def.cmo
	ocamllex lexer.mll 
	ocamlyacc parser.mly
	ocamlc -c parser.mli
	ocamlc -c lexer.ml
	ocamlc -c parser.ml

def.cmo: def.ml
	ocamlc -c def.ml

latex.cmo: latex.mli latex.ml
	ocamlc -c latex.mli
	ocamlc -c latex.ml

clean:
	rm -f *.cmo *.cma lexer.ml parser.ml parser.mli

cleanswp:
	rm -f *.swp


