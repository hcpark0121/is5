COQC = coqc
COQDEP = coqdep
COQDOC = coqdoc

OUTPUT = /var/www

COQFILES = Basic.v list_mani.v sequent.v exchange.v weakening.v \
	inversion.v weakening_imp.v contraction.v contraction_global.v \
	structural.v properties.v patterns.v \
	cut_top.v cut_p.v cut_bot.v cut_conj.v cut_disj.v cut_imp.v cut_box.v cut_dia.v \
	cut_elimination.v

all: coqdev

graph: graph.dot
	sudo dot -Tsvg graph.dot -o $(OUTPUT)/graph.svg

doc: $(COQFILES)
	sudo $(COQDOC) --html -d $(OUTPUT) $(COQFILES)

coqdev: $(COQFILES:.v=.vo)

%.vo %.glob: %.v
	$(COQC) -I . $*.v

depend:
	$(COQDEP) -I . $(COQFILES) > .depend

clean:
	rm -f *.vo *.glob

include .depend
