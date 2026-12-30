# Rocq 9.3 (ported from Coq 8.3pl4). Run make to check everything.
FILES = Basic.v list_mani.v sequent.v exchange.v weakening.v \
	inversion.v weakening_imp.v contraction.v contraction_global.v \
	structural.v properties.v patterns.v \
	cut_top.v cut_p.v cut_bot.v cut_conj.v cut_disj.v cut_imp.v cut_box.v cut_dia.v \
	cut_elimination.v assumptions.v
all: rocq.mk
	$(MAKE) -f rocq.mk
rocq.mk: Makefile
	rocq makefile -R . Cut -arg "-w -all" $(FILES) --no-rocq-package-warning -o rocq.mk
check: all
	python3 compare_statements.py
	coqc -R . Cut -w -all assumptions.v
clean:
	-$(MAKE) -f rocq.mk cleanall
	rm -f rocq.mk rocq.mk.conf
.PHONY: all check clean
