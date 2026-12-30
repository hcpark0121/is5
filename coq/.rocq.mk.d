Basic.vo Basic.glob Basic.v.beautified Basic.required_vo: Basic.v /opt/homebrew/lib/ocaml/rocq-runtime/rocqworker
Basic.vos Basic.vok Basic.required_vos: Basic.v /opt/homebrew/lib/ocaml/rocq-runtime/rocqworker
list_mani.vo list_mani.glob list_mani.v.beautified list_mani.required_vo: list_mani.v Basic.vo /opt/homebrew/lib/ocaml/rocq-runtime/rocqworker
list_mani.vos list_mani.vok list_mani.required_vos: list_mani.v Basic.vos /opt/homebrew/lib/ocaml/rocq-runtime/rocqworker
sequent.vo sequent.glob sequent.v.beautified sequent.required_vo: sequent.v list_mani.vo /opt/homebrew/lib/ocaml/rocq-runtime/rocqworker
sequent.vos sequent.vok sequent.required_vos: sequent.v list_mani.vos /opt/homebrew/lib/ocaml/rocq-runtime/rocqworker
exchange.vo exchange.glob exchange.v.beautified exchange.required_vo: exchange.v Basic.vo sequent.vo /opt/homebrew/lib/ocaml/rocq-runtime/rocqworker
exchange.vos exchange.vok exchange.required_vos: exchange.v Basic.vos sequent.vos /opt/homebrew/lib/ocaml/rocq-runtime/rocqworker
weakening.vo weakening.glob weakening.v.beautified weakening.required_vo: weakening.v exchange.vo /opt/homebrew/lib/ocaml/rocq-runtime/rocqworker
weakening.vos weakening.vok weakening.required_vos: weakening.v exchange.vos /opt/homebrew/lib/ocaml/rocq-runtime/rocqworker
inversion.vo inversion.glob inversion.v.beautified inversion.required_vo: inversion.v weakening.vo /opt/homebrew/lib/ocaml/rocq-runtime/rocqworker
inversion.vos inversion.vok inversion.required_vos: inversion.v weakening.vos /opt/homebrew/lib/ocaml/rocq-runtime/rocqworker
weakening_imp.vo weakening_imp.glob weakening_imp.v.beautified weakening_imp.required_vo: weakening_imp.v exchange.vo /opt/homebrew/lib/ocaml/rocq-runtime/rocqworker
weakening_imp.vos weakening_imp.vok weakening_imp.required_vos: weakening_imp.v exchange.vos /opt/homebrew/lib/ocaml/rocq-runtime/rocqworker
contraction.vo contraction.glob contraction.v.beautified contraction.required_vo: contraction.v inversion.vo weakening_imp.vo /opt/homebrew/lib/ocaml/rocq-runtime/rocqworker
contraction.vos contraction.vok contraction.required_vos: contraction.v inversion.vos weakening_imp.vos /opt/homebrew/lib/ocaml/rocq-runtime/rocqworker
contraction_global.vo contraction_global.glob contraction_global.v.beautified contraction_global.required_vo: contraction_global.v contraction.vo /opt/homebrew/lib/ocaml/rocq-runtime/rocqworker
contraction_global.vos contraction_global.vok contraction_global.required_vos: contraction_global.v contraction.vos /opt/homebrew/lib/ocaml/rocq-runtime/rocqworker
structural.vo structural.glob structural.v.beautified structural.required_vo: structural.v contraction.vo contraction_global.vo /opt/homebrew/lib/ocaml/rocq-runtime/rocqworker
structural.vos structural.vok structural.required_vos: structural.v contraction.vos contraction_global.vos /opt/homebrew/lib/ocaml/rocq-runtime/rocqworker
properties.vo properties.glob properties.v.beautified properties.required_vo: properties.v contraction.vo structural.vo /opt/homebrew/lib/ocaml/rocq-runtime/rocqworker
properties.vos properties.vok properties.required_vos: properties.v contraction.vos structural.vos /opt/homebrew/lib/ocaml/rocq-runtime/rocqworker
patterns.vo patterns.glob patterns.v.beautified patterns.required_vo: patterns.v contraction.vo properties.vo structural.vo /opt/homebrew/lib/ocaml/rocq-runtime/rocqworker
patterns.vos patterns.vok patterns.required_vos: patterns.v contraction.vos properties.vos structural.vos /opt/homebrew/lib/ocaml/rocq-runtime/rocqworker
cut_top.vo cut_top.glob cut_top.v.beautified cut_top.required_vo: cut_top.v exchange.vo patterns.vo sequent.vo /opt/homebrew/lib/ocaml/rocq-runtime/rocqworker
cut_top.vos cut_top.vok cut_top.required_vos: cut_top.v exchange.vos patterns.vos sequent.vos /opt/homebrew/lib/ocaml/rocq-runtime/rocqworker
cut_p.vo cut_p.glob cut_p.v.beautified cut_p.required_vo: cut_p.v exchange.vo patterns.vo /opt/homebrew/lib/ocaml/rocq-runtime/rocqworker
cut_p.vos cut_p.vok cut_p.required_vos: cut_p.v exchange.vos patterns.vos /opt/homebrew/lib/ocaml/rocq-runtime/rocqworker
cut_bot.vo cut_bot.glob cut_bot.v.beautified cut_bot.required_vo: cut_bot.v exchange.vo patterns.vo /opt/homebrew/lib/ocaml/rocq-runtime/rocqworker
cut_bot.vos cut_bot.vok cut_bot.required_vos: cut_bot.v exchange.vos patterns.vos /opt/homebrew/lib/ocaml/rocq-runtime/rocqworker
cut_conj.vo cut_conj.glob cut_conj.v.beautified cut_conj.required_vo: cut_conj.v exchange.vo inversion.vo patterns.vo /opt/homebrew/lib/ocaml/rocq-runtime/rocqworker
cut_conj.vos cut_conj.vok cut_conj.required_vos: cut_conj.v exchange.vos inversion.vos patterns.vos /opt/homebrew/lib/ocaml/rocq-runtime/rocqworker
cut_disj.vo cut_disj.glob cut_disj.v.beautified cut_disj.required_vo: cut_disj.v exchange.vo inversion.vo patterns.vo weakening_imp.vo /opt/homebrew/lib/ocaml/rocq-runtime/rocqworker
cut_disj.vos cut_disj.vok cut_disj.required_vos: cut_disj.v exchange.vos inversion.vos patterns.vos weakening_imp.vos /opt/homebrew/lib/ocaml/rocq-runtime/rocqworker
cut_imp.vo cut_imp.glob cut_imp.v.beautified cut_imp.required_vo: cut_imp.v exchange.vo inversion.vo patterns.vo weakening_imp.vo /opt/homebrew/lib/ocaml/rocq-runtime/rocqworker
cut_imp.vos cut_imp.vok cut_imp.required_vos: cut_imp.v exchange.vos inversion.vos patterns.vos weakening_imp.vos /opt/homebrew/lib/ocaml/rocq-runtime/rocqworker
cut_box.vo cut_box.glob cut_box.v.beautified cut_box.required_vo: cut_box.v exchange.vo inversion.vo patterns.vo /opt/homebrew/lib/ocaml/rocq-runtime/rocqworker
cut_box.vos cut_box.vok cut_box.required_vos: cut_box.v exchange.vos inversion.vos patterns.vos /opt/homebrew/lib/ocaml/rocq-runtime/rocqworker
cut_dia.vo cut_dia.glob cut_dia.v.beautified cut_dia.required_vo: cut_dia.v exchange.vo inversion.vo patterns.vo /opt/homebrew/lib/ocaml/rocq-runtime/rocqworker
cut_dia.vos cut_dia.vok cut_dia.required_vos: cut_dia.v exchange.vos inversion.vos patterns.vos /opt/homebrew/lib/ocaml/rocq-runtime/rocqworker
cut_elimination.vo cut_elimination.glob cut_elimination.v.beautified cut_elimination.required_vo: cut_elimination.v cut_bot.vo cut_box.vo cut_conj.vo cut_dia.vo cut_disj.vo cut_imp.vo cut_p.vo cut_top.vo patterns.vo sequent.vo /opt/homebrew/lib/ocaml/rocq-runtime/rocqworker
cut_elimination.vos cut_elimination.vok cut_elimination.required_vos: cut_elimination.v cut_bot.vos cut_box.vos cut_conj.vos cut_dia.vos cut_disj.vos cut_imp.vos cut_p.vos cut_top.vos patterns.vos sequent.vos /opt/homebrew/lib/ocaml/rocq-runtime/rocqworker
assumptions.vo assumptions.glob assumptions.v.beautified assumptions.required_vo: assumptions.v cut_elimination.vo /opt/homebrew/lib/ocaml/rocq-runtime/rocqworker
assumptions.vos assumptions.vok assumptions.required_vos: assumptions.v cut_elimination.vos /opt/homebrew/lib/ocaml/rocq-runtime/rocqworker
