# make test: run 13 groups in parallel. make rust: test Rust against the same expected answers
PARTS = 1 2 3 4 5 6 7 8 9 10 11 12 13
P = ../ocaml
LIB = $(P)/def.ml $(P)/parser.mli $(P)/parser.ml $(P)/lexer.ml $(P)/formula.ml $(P)/label.ml $(P)/labellookup.mli $(P)/labellookup.ml $(P)/rule.ml $(P)/check.ml $(P)/sequent.ml $(P)/solve.ml
test: run
	@for i in $(PARTS); do (./run $$i > .out$$i 2>&1; echo $$? > .rc$$i) & done; wait; for i in $(PARTS); do cat .out$$i; done; ! cat .rc* | grep -qv '^0$$'
run: test.ml $(wildcard $(P)/*.ml)
	@$(MAKE) -s -C $(P) prover
	@mkdir -p build; ocamlopt -w -a -I $(P) $(LIB) test.ml -o run
expected:
	python3 gen_expected.py
clean:
	rm -rf run .out* .rc* build *.cm* *.o
rust:
	cd ../rust && cargo test --release -q
.PHONY: rust test expected clean
