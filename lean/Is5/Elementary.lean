/-
Theorem 1: derived rules prove exactly what the one-step rules of G_IS5 prove.
`E` is G_IS5 with the principal hypothesis kept in the premises.
-/
import Is5.Inversion
namespace Is5

/-- `f` can be used at place `p`. -/
def At (S : Seq) (p : Place) (f : Fm) : Prop := p ∈ S.places ∧ (f ∈ S.cont p ∨ f ∈ S.D)

inductive E : Seq → Prop
  | id {S s} : At S none (.atom s) → S.C = .atom s → E S
  | botL {S p} : At S p .bot → E S
  | andL1 {S p a b} : At S p (.and a b) → E (S.add p a) → E S
  | andL2 {S p a b} : At S p (.and a b) → E (S.add p b) → E S
  | orL {S p a b} : At S p (.or a b) → E (S.add p a) → E (S.add p b) → E S
  | impL {S p a b} : At S p (.imp a b) → E (S.go p a) → E (S.add p b) → E S
  | boxL {S p a} : At S p (.box a) → E { S with D := a :: S.D } → E S
  | diaL {S p a} : At S p (.dia a) → E { S with W := [a] :: S.W } → E S
  | topR {S} : S.C = .top → E S
  | andR {S a b} : S.C = .and a b → E { S with C := a } → E { S with C := b } → E S
  | orR1 {S a b} : S.C = .or a b → E { S with C := a } → E S
  | orR2 {S a b} : S.C = .or a b → E { S with C := b } → E S
  | impR {S a b} : S.C = .imp a b → E { S with G := a :: S.G, C := b } → E S
  | boxR {S a} : S.C = .box a → E ⟨S.G :: S.W, S.D, [], a⟩ → E S
  | diaR {S p a} : S.C = .dia a → p ∈ S.places → E (S.go p a) → E S

/-! ### One-step rules are admissible for derived rules -/

/-- `T` is contained in `S`, except that at a world where `X` holds `T` may also have `b`. -/
structure Ext (b : Fm) (X : Seq → Place → Prop) (T S : Seq) : Prop where
  glob : ∀ f ∈ T.D, f ∈ S.D
  place : ∀ q ∈ T.places, ∃ q' ∈ S.places, (q = none → q' = none) ∧
    ∀ f ∈ T.cont q, f ∈ S.cont q' ∨ f ∈ S.D ∨ (f = b ∧ X S q')
  goal : T.C = S.C

/-- Worlds only grow from `S` to `S'`, and `p` becomes `p'`. -/
def Up (S S' : Seq) (p p' : Place) : Prop :=
  CR S S' ∧ (∀ f ∈ S.D, f ∈ S'.D) ∧ p' ∈ S'.places ∧ ∀ f ∈ S.cont p, f ∈ S'.cont p' ∨ f ∈ S'.D

section
variable {b : Fm} {X : Seq → Place → Prop}

theorem Ext.build (mono : ∀ {S S' p p'}, X S p → Up S S' p p' → X S' p') {T S T' S'}
    (h : Ext b X T S) (k : CR S S') (kD : ∀ f ∈ S.D, f ∈ S'.D)
    (mv : ∀ q ∈ S.places, ∃ q' ∈ S'.places, ∀ f ∈ S.cont q, f ∈ S'.cont q')
    (hD : ∀ f ∈ T'.D, f ∈ T.D ∨ f ∈ S'.D)
    (hp : ∀ q ∈ T'.places, q ≠ none → (∃ r ∈ T.places, ∀ f ∈ T'.cont q, f ∈ T.cont r) ∨
      ∃ q' ∈ S'.places, ∀ f ∈ T'.cont q, f ∈ S'.cont q' ∨ f ∈ S'.D ∨ (f = b ∧ X S' q'))
    (hn : ∀ f ∈ T'.G, f ∈ S'.G ∨ f ∈ S'.D ∨ (f = b ∧ X S' none)) (hC : T'.C = S'.C) : Ext b X T' S' where
  glob f hf := (hD f hf).elim (fun h' => kD f (h.glob f h')) id
  goal := hC
  place q hq := by
    by_cases e : q = none
    · subst e; exact ⟨none, none_mem_places _, fun _ => rfl, hn⟩
    · rcases hp q hq e with ⟨r, hr, hh⟩ | ⟨q', hq', hh⟩
      · obtain ⟨r', hr', _, h1⟩ := h.place r hr
        obtain ⟨q', hq', h2⟩ := mv r' hr'
        refine ⟨q', hq', fun x => absurd x e, fun f hf => ?_⟩
        rcases h1 f (hh f hf) with a | a | ⟨a, c⟩
        · exact Or.inl (h2 f a)
        · exact Or.inr (Or.inl (kD f a))
        · exact Or.inr (Or.inr ⟨a, mono c ⟨k, kD, hq', fun f hf => Or.inl (h2 f hf)⟩⟩)
      · exact ⟨q', hq', fun x => absurd x e, hh⟩

theorem mv_go {S : Seq} {p c} : ∀ q ∈ S.places, ∃ q' ∈ (S.go p c).places, ∀ f ∈ S.cont q, f ∈ (S.go p c).cont q' := by
  intro q hq
  cases p with
  | none => exact ⟨q, by simpa [Seq.places, Seq.go] using hq, fun f hf => by cases q <;> exact hf⟩
  | some w =>
    cases q with
    | none => exact ⟨some S.G, by simp [Seq.places, Seq.go], fun f hf => hf⟩
    | some v => exact ⟨some v, by simp_all [Seq.places, Seq.go], fun f hf => hf⟩

theorem mv_add {S : Seq} {p a} : ∀ q ∈ S.places, ∃ q' ∈ (S.add p a).places, ∀ f ∈ S.cont q, f ∈ (S.add p a).cont q' := by
  intro q hq
  refine ⟨q, ?_, ?_⟩
  · cases p <;> cases q <;> simp_all [Seq.places, Seq.add]
  · intro f hf; cases p <;> cases q <;> simp_all [Seq.cont, Seq.add]

theorem Ext.go (mono : ∀ {S S' p p'}, X S p → Up S S' p p' → X S' p') {T S p p' c}
    (h : Ext b X T S) (_hp : p ∈ T.places) (hp' : p' ∈ S.places)
    (hc : ∀ f ∈ T.cont p, f ∈ S.cont p' ∨ f ∈ S.D ∨ (f = b ∧ X S p')) :
    Ext b X (T.go p c) (S.go p' c) := by
  have dD : ∀ f ∈ S.D, f ∈ (S.go p' c).D := by intro f hf; cases p' <;> exact hf
  refine h.build mono (CR.go hp') dD mv_go ?_ ?_ ?_ (by cases p <;> cases p' <;> rfl)
  · intro f hf; left; cases p <;> exact hf
  · intro q hq e
    left
    cases q with
    | none => exact absurd rfl e
    | some v =>
      cases p with
      | none => exact ⟨some v, by simpa [Seq.places, Seq.go] using hq, fun f hf => hf⟩
      | some w =>
        have : v = T.G ∨ v ∈ T.W := by simpa [Seq.places, Seq.go] using hq
        rcases this with rfl | hv
        · exact ⟨none, none_mem_places _, fun f hf => hf⟩
        · exact ⟨some v, some_mem_places.2 hv, fun f hf => hf⟩
  · intro f hf
    have h1 : f ∈ T.cont p := by cases p <;> exact hf
    have g : ∀ f ∈ S.cont p', f ∈ (S.go p' c).G := by intro f hf; cases p' <;> exact hf
    rcases hc f h1 with a | a | ⟨a, d⟩
    · exact Or.inl (g f a)
    · exact Or.inr (Or.inl (dD f a))
    · exact Or.inr (Or.inr ⟨a, mono d ⟨CR.go hp', dD, none_mem_places _, fun f hf => Or.inl (g f hf)⟩⟩)

theorem Ext.add (mono : ∀ {S S' p p'}, X S p → Up S S' p p' → X S' p') {T S p p' a}
    (h : Ext b X T S) (hp' : p' ∈ S.places) (hn : p = none → p' = none)
    (hc : ∀ f ∈ T.cont p, f ∈ S.cont p' ∨ f ∈ S.D ∨ (f = b ∧ X S p')) :
    Ext b X (T.add p a) (S.add p' a) := by
  have dD : ∀ f ∈ S.D, f ∈ (S.add p' a).D := by intro f hf; cases p' <;> exact hf
  have lift : ∀ {q q' : Place} {f : Fm}, q' ∈ (S.add p' a).places → (∀ f ∈ S.cont q, f ∈ (S.add p' a).cont q') →
      (f ∈ S.cont q ∨ f ∈ S.D ∨ (f = b ∧ X S q)) →
      f ∈ (S.add p' a).cont q' ∨ f ∈ (S.add p' a).D ∨ (f = b ∧ X (S.add p' a) q') := by
    intro q q' f hq' hh hf
    rcases hf with x | x | ⟨x, d⟩
    · exact Or.inl (hh f x)
    · exact Or.inr (Or.inl (dD f x))
    · exact Or.inr (Or.inr ⟨x, mono d ⟨CR.add, dD, hq', fun f hf => Or.inl (hh f hf)⟩⟩)
  refine h.build mono CR.add dD mv_add ?_ ?_ ?_ ((show (T.add p a).C = T.C by cases p <;> rfl).trans (h.goal.trans (by cases p' <;> rfl)))
  · intro f hf; left; cases p <;> exact hf
  · intro q hq e
    cases q with
    | none => exact absurd rfl e
    | some v =>
      cases p with
      | none => exact Or.inl ⟨some v, by simpa [Seq.places, Seq.add] using hq, fun f hf => hf⟩
      | some w =>
        have : v = a :: w ∨ v ∈ T.W := by simpa [Seq.places, Seq.add] using hq
        rcases this with rfl | hv
        · right
          refine ⟨(match p' with | none => none | some w => some (a :: w)), by cases p' <;> simp [Seq.places, Seq.add], ?_⟩
          intro f hf
          rcases List.mem_cons.1 hf with rfl | hf
          · left; cases p' <;> simp [Seq.cont, Seq.add]
          · refine lift (q := p') (by cases p' <;> simp [Seq.places, Seq.add]) ?_ (hc f hf)
            intro f hf; cases p' <;> simp_all [Seq.cont, Seq.add]
        · exact Or.inl ⟨some v, some_mem_places.2 hv, fun f hf => hf⟩
  · intro f hf
    cases p with
    | none =>
      cases hn rfl
      rcases List.mem_cons.1 hf with rfl | hf
      · exact Or.inl List.mem_cons_self
      · exact lift (q := none) (q' := none) (none_mem_places _) (fun f hf => List.mem_cons_of_mem _ hf) (hc f hf)
    | some w =>
      obtain ⟨q', _, e, hh⟩ := h.place none (none_mem_places _)
      cases e rfl
      refine lift (q := none) (q' := none) (none_mem_places _) ?_ (hh f hf)
      intro f hf; cases p' <;> simp_all [Seq.cont, Seq.add]

/-- If every spine of `b` can be started at `a` with at most one more twig `x`, and `x` is
    provable wherever `X` holds, then the extra hypothesis `b` is not needed. -/
theorem Prov.shift (mono : ∀ {S S' p p'}, X S p → Up S S' p p' → X S' p') {a x : Fm}
    (hX : ∀ {S p}, X S p → (a ∈ S.cont p ∨ a ∈ S.D) ∧ Pr (S.go p x))
    (hs : ∀ t h, (t, h) ∈ spines b → ∃ t', (t', h) ∈ spines a ∧ ∀ y ∈ t', y ∈ t ∨ y = x) :
    ∀ {n T S}, Prov n T → Ext b X T S → Pr S
  | 0, _, _, h, _ => h.elim
  | n + 1, T, S, ⟨ps, hm, hp⟩, i => by
    have ih : ∀ {T S}, Prov n T → Ext b X T S → Pr S := fun h k => Prov.shift mono hX hs h k
    have gl : ∀ {T S : Seq} {c}, Ext b X T S → Ext b X { T with C := c } { S with C := c } :=
      fun i => i.go mono (p := none) (p' := none) (none_mem_places _) (none_mem_places _) (by
        obtain ⟨q', _, e, hh⟩ := i.place none (none_mem_places _); cases e rfl; exact hh)
    obtain ⟨n0, _, en, hn⟩ := i.place none (none_mem_places _)
    cases en rfl
    rcases List.mem_append.1 hm with hm | hm
    · have use : ∀ ps', ps' ∈ right S → (∀ r ∈ ps', Pr r) → Pr S := fun _ a b => Pr.of_rule (List.mem_append_left _ a) b
      cases e : T.C with
      | top => exact use [] (by simp [right, ← i.goal, e]) (by simp)
      | bot => simp [right, e] at hm
      | atom s => simp [right, e] at hm
      | and c d =>
        simp only [right, e, List.mem_cons, List.not_mem_nil, or_false] at hm; subst hm
        refine use [{ S with C := c }, { S with C := d }] (by simp [right, ← i.goal, e]) ?_
        intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact ih (hp _ List.mem_cons_self) (gl i)
        · exact ih (hp { T with C := d } (by simp)) (gl i)
      | or c d =>
        simp only [right, e, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl
        · refine use [{ S with C := c }] (by simp [right, ← i.goal, e]) ?_
          intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
          exact ih (hp _ List.mem_cons_self) (gl i)
        · refine use [{ S with C := d }] (by simp [right, ← i.goal, e]) ?_
          intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
          exact ih (hp _ List.mem_cons_self) (gl i)
      | imp c d =>
        simp only [right, e, List.mem_cons, List.not_mem_nil, or_false] at hm; subst hm
        refine use [{ S with G := c :: S.G, C := d }] (by simp [right, ← i.goal, e]) ?_
        intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
        exact ih (hp _ List.mem_cons_self) (gl (i.add mono (p := none) (p' := none) (none_mem_places _) (fun _ => rfl) hn))
      | box c =>
        simp only [right, e, List.mem_cons, List.not_mem_nil, or_false] at hm; subst hm
        refine use [⟨S.G :: S.W, S.D, [], c⟩] (by simp [right, ← i.goal, e]) ?_
        intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
        refine ih (hp _ List.mem_cons_self) (i.build mono CR.box (fun _ h => h) ?_ (fun f hf => Or.inl hf) ?_ (by simp) rfl)
        · intro q hq
          cases q with
          | none => exact ⟨some S.G, by simp [Seq.places], fun f hf => hf⟩
          | some v => exact ⟨some v, by simp_all [Seq.places], fun f hf => hf⟩
        · intro q hq e
          cases q with
          | none => exact absurd rfl e
          | some v =>
            have : v = T.G ∨ v ∈ T.W := by simpa [Seq.places] using hq
            rcases this with rfl | hv
            · exact Or.inl ⟨none, none_mem_places _, fun f hf => hf⟩
            · exact Or.inl ⟨some v, some_mem_places.2 hv, fun f hf => hf⟩
      | dia c =>
        simp only [right, e, List.mem_map] at hm
        obtain ⟨p, hpl, rfl⟩ := hm
        obtain ⟨p', hp', _, hc⟩ := i.place p hpl
        refine use [S.go p' c] (by simp only [right, ← i.goal, e, List.mem_map]; exact ⟨p', hp', rfl⟩) ?_
        intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
        exact ih (hp _ List.mem_cons_self) (i.go mono hpl hp' hc)
    · obtain ⟨p, hpl, f, hf, t, hd, hsp, q, hq, rfl⟩ := mem_left.1 hm
      obtain ⟨p', hp', e, hc⟩ := i.place p hpl
      -- the hypothesis in S where the rule starts
      have ⟨g, hg, t', hsp', ht⟩ : ∃ g, (g ∈ S.cont p' ∨ g ∈ S.D) ∧ ∃ t', (t', hd) ∈ spines g ∧
          ∀ y ∈ t', y ∈ t ∨ Pr (S.go p' y) := by
        have old : (f ∈ S.cont p' ∨ f ∈ S.D) → ∃ g, (g ∈ S.cont p' ∨ g ∈ S.D) ∧ ∃ t', (t', hd) ∈ spines g ∧
            ∀ y ∈ t', y ∈ t ∨ Pr (S.go p' y) := fun h => ⟨f, h, t, hsp, fun y hy => Or.inl hy⟩
        rcases hf with hf | hf
        · rcases hc f hf with x | x | ⟨rfl, d⟩
          · exact old (Or.inl x)
          · exact old (Or.inr x)
          · obtain ⟨t', h1, h2⟩ := hs t hd hsp
            exact ⟨a, (hX d).1, t', h1, fun y hy => (h2 y hy).imp_right fun (e : y = x) => by rw [e]; exact (hX d).2⟩
        · exact old (Or.inr (i.glob f hf))
      have ⟨q', hq', hr⟩ : ∃ q', trunks S p' hd = some q' ∧ ∀ r' ∈ q', ∃ r ∈ q, Ext b X r r' := by
        cases hd with
        | top => simp [trunks] at hq
        | and => simp [trunks] at hq
        | imp => simp [trunks] at hq
        | bot => exact ⟨[], rfl, by simp⟩
        | atom s =>
          simp only [trunks] at hq
          split at hq
          · next hh => exact ⟨[], by simp [trunks, e hh.1, ← i.goal, hh.2], by simp⟩
          · cases hq
        | or c d =>
          simp only [trunks, Option.some.injEq] at hq; subst hq
          refine ⟨_, rfl, fun r' hr' => ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
          rcases hr' with rfl | rfl
          · exact ⟨T.add p c, by simp, i.add mono hp' e hc⟩
          · exact ⟨T.add p d, by simp, i.add mono hp' e hc⟩
        | box c =>
          simp only [trunks, Option.some.injEq] at hq; subst hq
          refine ⟨_, rfl, fun r' hr' => ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'; subst hr'
          refine ⟨_, List.mem_cons_self, i.build mono CR.glb (by simp +contextual) (fun q hq => ⟨q, hq, fun f hf => by cases q <;> exact hf⟩) ?_ ?_ ?_ i.goal⟩
          · intro f hf; rcases List.mem_cons.1 hf with rfl | hf
            · exact Or.inr List.mem_cons_self
            · exact Or.inl hf
          · intro q hq _; exact Or.inl ⟨q, hq, fun f hf => by cases q <;> exact hf⟩
          · intro f hf
            rcases hn f hf with x | x | ⟨x, d⟩
            · exact Or.inl x
            · exact Or.inr (Or.inl (List.mem_cons_of_mem _ x))
            · exact Or.inr (Or.inr ⟨x, mono d ⟨CR.glb, by simp +contextual, none_mem_places _, fun f hf => Or.inl hf⟩⟩)
        | dia c =>
          simp only [trunks, Option.some.injEq] at hq; subst hq
          refine ⟨_, rfl, fun r' hr' => ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'; subst hr'
          refine ⟨_, List.mem_cons_self, i.build mono CR.new (fun _ h => h)
            (fun q hq => ⟨q, by cases q <;> simp_all [Seq.places], fun f hf => by cases q <;> exact hf⟩) (fun f hf => Or.inl hf) ?_ ?_ i.goal⟩
          · intro q hq e
            cases q with
            | none => exact absurd rfl e
            | some v =>
              have : v = [c] ∨ v ∈ T.W := by simpa [Seq.places] using hq
              rcases this with rfl | hv
              · exact Or.inr ⟨some [c], by simp [Seq.places], fun f hf => Or.inl hf⟩
              · exact Or.inl ⟨some v, some_mem_places.2 hv, fun f hf => hf⟩
          · intro f hf
            rcases hn f hf with x | x | ⟨x, d⟩
            · exact Or.inl x
            · exact Or.inr (Or.inl x)
            · exact Or.inr (Or.inr ⟨x, mono d ⟨CR.new, fun _ h => h, none_mem_places _, fun f hf => Or.inl hf⟩⟩)
      refine Pr.of_rule (List.mem_append_right _ (mem_left.2 ⟨p', hp', g, hg, t', hd, hsp', q', hq', rfl⟩)) ?_
      intro r hr0
      rcases List.mem_append.1 hr0 with hr0 | hr0
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hr0
        rcases ht y hy with hy | hy
        · exact ih (hp _ (List.mem_append_left _ (List.mem_map_of_mem hy))) (i.go mono hpl hp' hc)
        · exact hy
      · obtain ⟨r1, h1, h2⟩ := hr r hr0
        exact ih (hp _ (List.mem_append_right _ h1)) h2
end

theorem Pr.covered {T S} (h : Pr T) (a : CR T S) (b : Cur T S) (c : T.C = S.C) : Pr S :=
  let ⟨n, h⟩ := h; ⟨n, h.covered a b c⟩

/-- Left rules of G_IS5 with a principal formula `a` that exposes `b`. -/
theorem Pr.expose {S : Seq} {p a b x} (ha : At S p a) (hx : Pr (S.go p x))
    (hs : ∀ t h, (t, h) ∈ spines b → ∃ t', (t', h) ∈ spines a ∧ ∀ y ∈ t', y ∈ t ∨ y = x)
    (h : Pr (S.add p b)) : Pr S := by
  obtain ⟨n, h⟩ := h
  refine Prov.shift (b := b) (X := fun S p => (a ∈ S.cont p ∨ a ∈ S.D) ∧ p ∈ S.places ∧ Pr (S.go p x)) ?_
    (fun h => ⟨h.1, h.2.2⟩) hs h ?_
  · intro S S' p p' ⟨h1, h2, h3⟩ ⟨u1, u2, u3, u4⟩
    refine ⟨h1.elim (u4 a) fun h => Or.inr (u2 a h), u3, ?_⟩
    have := go_rel u1 (c := x) h2 u3 fun f hf => .mem (u4 f hf)
    exact h3.covered this.1 this.2 (by cases p <;> cases p' <;> rfl)
  · refine ⟨fun f hf => by cases p <;> exact hf, fun q hq => ?_, by cases p <;> rfl⟩
    have X0 : (a ∈ S.cont p ∨ a ∈ S.D) ∧ p ∈ S.places ∧ Pr (S.go p x) := ⟨ha.2, ha.1, hx⟩
    cases p with
    | none =>
      cases q with
      | none =>
        refine ⟨none, none_mem_places _, fun _ => rfl, fun f hf => ?_⟩
        rcases List.mem_cons.1 hf with rfl | hf
        · exact Or.inr (Or.inr ⟨rfl, X0⟩)
        · exact Or.inl hf
      | some v => exact ⟨some v, by simpa [Seq.places, Seq.add] using hq, (fun e => by cases e), fun f hf => Or.inl hf⟩
    | some w =>
      cases q with
      | none => exact ⟨none, none_mem_places _, fun _ => rfl, fun f hf => Or.inl hf⟩
      | some v =>
        have : v = b :: w ∨ v ∈ S.W := by simpa [Seq.places, Seq.add] using hq
        rcases this with rfl | hv
        · refine ⟨some w, ha.1, (fun e => by cases e), fun f hf => ?_⟩
          rcases List.mem_cons.1 hf with rfl | hf
          · exact Or.inr (Or.inr ⟨rfl, X0⟩)
          · exact Or.inl hf
        · exact ⟨some v, some_mem_places.2 hv, (fun e => by cases e), fun f hf => Or.inl hf⟩

theorem Pr.top {S : Seq} (h : S.C = .top) : Pr S := ⟨1, [], by simp [rules, right, h], by simp⟩

theorem Pr.direct {S : Seq} {p f h q} (ha : At S p f) (hs : ([], h) ∈ spines f) (hq : trunks S p h = some q)
    (hp : ∀ r ∈ q, Pr r) : Pr S :=
  Pr.of_rule (List.mem_append_right _ (mem_left.2 ⟨p, ha.1, f, ha.2, [], h, hs, q, hq, rfl⟩)) (by simpa using hp)

theorem Pr.byRight {S ps} (h : ps ∈ right S) (hp : ∀ r ∈ ps, Pr r) : Pr S := Pr.of_rule (List.mem_append_left _ h) hp

theorem E.toPr {S} (h : E S) : Pr S := by
  induction h with
  | @id S s ha hc => exact Pr.direct ha (h := .atom s) (q := []) (by simp [spines]) (by simp [trunks, hc]) (by simp)
  | botL ha => exact Pr.direct ha (h := .bot) (q := []) (by simp [spines]) rfl (by simp)
  | @andL1 S p a b ha _ ih =>
    exact Pr.expose ha (x := .top) (Pr.top (by cases p <;> rfl)) (fun t h hs => ⟨t, List.mem_append_left _ hs, fun y hy => Or.inl hy⟩) ih
  | @andL2 S p a b ha _ ih =>
    exact Pr.expose ha (x := .top) (Pr.top (by cases p <;> rfl)) (fun t h hs => ⟨t, List.mem_append_right _ hs, fun y hy => Or.inl hy⟩) ih
  | @impL S p a b ha _ _ ih1 ih2 =>
    refine Pr.expose ha ih1 (fun t h hs => ⟨a :: t, ?_, ?_⟩) ih2
    · simp only [spines, List.mem_map]; exact ⟨(t, h), hs, rfl⟩
    · intro y hy; exact (List.mem_cons.1 hy).symm
  | @orL S p a b ha _ _ ih1 ih2 =>
    exact Pr.direct ha (h := .or a b) (by simp [spines]) rfl (by simp [ih1, ih2])
  | @boxL S p a ha _ ih => exact Pr.direct ha (h := .box a) (by simp [spines]) rfl (by simpa using ih)
  | @diaL S p a ha _ ih => exact Pr.direct ha (h := .dia a) (by simp [spines]) rfl (by simpa using ih)
  | topR h => exact Pr.top h
  | andR h _ _ ih1 ih2 => exact Pr.byRight (by rw [right, h]; exact List.mem_cons_self) (by simp [ih1, ih2])
  | orR1 h _ ih => exact Pr.byRight (by rw [right, h]; exact List.mem_cons_self) (by simpa using ih)
  | orR2 h _ ih => exact Pr.byRight (by rw [right, h]; exact List.mem_cons_of_mem _ List.mem_cons_self) (by simpa using ih)
  | impR h _ ih => exact Pr.byRight (by rw [right, h]; exact List.mem_cons_self) (by simpa using ih)
  | boxR h _ ih => exact Pr.byRight (by rw [right, h]; exact List.mem_cons_self) (by simpa using ih)
  | @diaR S p a h hp _ ih =>
    exact Pr.byRight (ps := [S.go p a]) (by rw [right, h]; exact List.mem_map.2 ⟨p, hp, rfl⟩) (by simpa using ih)
/-! ### Derived rules are sequences of one-step rules -/

/-- The place `p` after adding `a` to it. -/
def Place.plus (p : Place) (a : Fm) : Place := match p with
  | none => none
  | some w => some (a :: w)

theorem trunk_sim {T S : Seq} (h : CR T S) (hcur : Cur T S) (e : T.C = S.C) {p p' hd q}
    (hp : p ∈ T.places) (hc : Cov T S p p') (hn : p = none → p' = none) (hq : trunks T p hd = some q) :
    ∃ q', trunks S p' hd = some q' ∧ ∀ r' ∈ q', ∃ r ∈ q, CR r r' ∧ Cur r r' ∧ r.C = r'.C := by
  have addCur : ∀ a, Cur (T.add p a) (S.add p' a) := by
    intro a
    cases p with
    | none =>
      cases hn rfl
      intro g hg
      rcases List.mem_cons.1 hg with rfl | hg
      · exact .mem (Or.inl List.mem_cons_self)
      · exact hcur.grow (CR.add (p := none) (a := a)) (fun f hf => List.mem_cons_of_mem _ hf) g hg
    | some w => exact hcur.grow (CR.add (p := p') (a := a)) (by cases p' <;> simp +contextual [Seq.add])
  have goals : ∀ a, (T.add p a).C = (S.add p' a).C := by intro a; cases p <;> cases p' <;> exact e
  cases hd with
  | top => simp [trunks] at hq
  | and => simp [trunks] at hq
  | imp => simp [trunks] at hq
  | bot => exact ⟨[], rfl, by simp⟩
  | atom s =>
    simp only [trunks] at hq
    split at hq
    · next hh => exact ⟨[], by simp [trunks, hn hh.1, ← e, hh.2], by simp⟩
    · cases hq
  | or a b =>
    simp only [trunks, Option.some.injEq] at hq; subst hq
    refine ⟨_, rfl, fun r' hr' => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl
    · exact ⟨T.add p a, by simp, add_rel h hp hc, addCur a, goals a⟩
    · exact ⟨T.add p b, by simp, add_rel h hp hc, addCur b, goals b⟩
  | box a =>
    simp only [trunks, Option.some.injEq] at hq; subst hq
    refine ⟨_, rfl, fun r' hr' => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'; subst hr'
    exact ⟨_, List.mem_cons_self, glb_rel h, hcur.grow CR.glb (fun _ h => h), e⟩
  | dia a =>
    simp only [trunks, Option.some.injEq] at hq; subst hq
    refine ⟨_, rfl, fun r' hr' => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'; subst hr'
    exact ⟨_, List.mem_cons_self, new_rel h, hcur.grow CR.new (fun _ h => h), e⟩

/-- Unfold one derived rule into one-step rules, along the path from `f` to the head. -/
theorem E.unfold {n} (ih : ∀ S, Prov n S → E S) : ∀ (f : Fm) {S : Seq} {p : Place} {t : List Fm} {hd : Fm} {q : List Seq}, At S p f → (t, hd) ∈ spines f →
    (∀ x ∈ t, Prov n (S.go p x)) → trunks S p hd = some q → (∀ r ∈ q, Prov n r) → E S := by
  -- moving to the sequent with one more hypothesis exposed
  have step : ∀ {S : Seq} {p : Place} {a : Fm} {t : List Fm} {hd : Fm} {q : List Seq}, p ∈ S.places → (∀ x ∈ t, Prov n (S.go p x)) → trunks S p hd = some q →
      (∀ r ∈ q, Prov n r) →
      ∃ q', At (S.add p a) (p.plus a) a ∧ (∀ x ∈ t, Prov n ((S.add p a).go (p.plus a) x)) ∧
        trunks (S.add p a) (p.plus a) hd = some q' ∧ ∀ r ∈ q', Prov n r := by
    intro S p a t hd q hp ht hq hr
    have hp' : p.plus a ∈ (S.add p a).places := by cases p <;> simp [Place.plus, Seq.places, Seq.add]
    have hc : Cov S (S.add p a) p (p.plus a) := by
      intro f hf; refine .mem (Or.inl ?_)
      cases p <;> exact List.mem_cons_of_mem _ hf
    have hcur : Cur S (S.add p a) := by
      intro f hf; refine .mem (Or.inl ?_)
      cases p with
      | none => exact List.mem_cons_of_mem _ hf
      | some w => exact hf
    obtain ⟨q', hq', hh⟩ := trunk_sim (CR.add (p := p) (a := a)) hcur (by cases p <;> rfl) hp hc (by rintro rfl; rfl) hq
    refine ⟨q', ⟨hp', Or.inl (by cases p <;> exact List.mem_cons_self)⟩, ?_, hq', ?_⟩
    · intro x hx
      have := go_rel (CR.add (p := p) (a := a)) (c := x) hp hp' hc
      exact (ht x hx).covered this.1 this.2 (by cases p <;> rfl)
    · intro r hr'
      obtain ⟨r0, h0, a1, a2, a3⟩ := hh r hr'
      exact (hr r0 h0).covered a1 a2 a3
  intro f
  induction f with
  | top => intro S p t hd q _ hs; simp [spines] at hs
  | bot => intro S p t hd q ha _ _ _ _; exact E.botL ha
  | atom s =>
    intro S p t hd q ha hs _ hq _
    simp only [spines, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hs
    obtain ⟨rfl, rfl⟩ := hs
    simp only [trunks] at hq
    split at hq
    · next hh => exact E.id (hh.1 ▸ ha) hh.2
    · cases hq
  | and a b iha ihb =>
    intro S p t hd q ha hs ht hq hr
    rcases List.mem_append.1 hs with hs | hs
    · obtain ⟨q', h1, h2, h3, h4⟩ := step (a := a) ha.1 ht hq hr
      exact E.andL1 ha (iha h1 hs h2 h3 h4)
    · obtain ⟨q', h1, h2, h3, h4⟩ := step (a := b) ha.1 ht hq hr
      exact E.andL2 ha (ihb h1 hs h2 h3 h4)
  | imp a b _ ihb =>
    intro S p t hd q ha hs ht hq hr
    simp only [spines, List.mem_map, Prod.mk.injEq] at hs
    obtain ⟨⟨t0, h0⟩, hs, rfl, rfl⟩ := hs
    obtain ⟨q', h1, h2, h3, h4⟩ := step (a := b) ha.1 (fun x hx => ht x (List.mem_cons_of_mem _ hx)) hq hr
    exact E.impL ha (ih _ (ht a List.mem_cons_self)) (ihb h1 hs h2 h3 h4)
  | or a b _ _ =>
    intro S p t hd q ha hs _ hq hr
    simp only [spines, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hs
    obtain ⟨rfl, rfl⟩ := hs
    simp only [trunks, Option.some.injEq] at hq; subst hq
    exact E.orL ha (ih _ (hr _ (by simp))) (ih _ (hr _ (by simp)))
  | box a _ =>
    intro S p t hd q ha hs _ hq hr
    simp only [spines, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hs
    obtain ⟨rfl, rfl⟩ := hs
    simp only [trunks, Option.some.injEq] at hq; subst hq
    exact E.boxL ha (ih _ (hr _ (by simp)))
  | dia a _ =>
    intro S p t hd q ha hs _ hq hr
    simp only [spines, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hs
    obtain ⟨rfl, rfl⟩ := hs
    simp only [trunks, Option.some.injEq] at hq; subst hq
    exact E.diaL ha (ih _ (hr _ (by simp)))

theorem Prov.toE : ∀ {n S}, Prov n S → E S
  | 0, _, h => h.elim
  | n + 1, S, ⟨ps, hm, hp⟩ => by
    have ih : ∀ S, Prov n S → E S := fun _ h => h.toE
    rcases List.mem_append.1 hm with hm | hm
    · cases e : S.C with
      | top => exact E.topR e
      | bot => simp [right, e] at hm
      | atom s => simp [right, e] at hm
      | and a b =>
        simp only [right, e, List.mem_cons, List.not_mem_nil, or_false] at hm; subst hm
        exact E.andR e (ih _ (hp _ (by simp))) (ih _ (hp _ (by simp)))
      | or a b =>
        simp only [right, e, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl
        · exact E.orR1 e (ih _ (hp _ (by simp)))
        · exact E.orR2 e (ih _ (hp _ (by simp)))
      | imp a b =>
        simp only [right, e, List.mem_cons, List.not_mem_nil, or_false] at hm; subst hm
        exact E.impR e (ih _ (hp _ (by simp)))
      | box a =>
        simp only [right, e, List.mem_cons, List.not_mem_nil, or_false] at hm; subst hm
        exact E.boxR e (ih _ (hp _ (by simp)))
      | dia a =>
        simp only [right, e, List.mem_map] at hm
        obtain ⟨p, hpl, rfl⟩ := hm
        exact E.diaR e hpl (ih _ (hp _ (by simp)))
    · obtain ⟨p, hpl, f, hf, t, hd, hs, q, hq, rfl⟩ := mem_left.1 hm
      exact E.unfold ih f ⟨hpl, hf⟩ hs
        (fun x hx => hp _ (List.mem_append_left _ (List.mem_map_of_mem hx))) hq
        (fun r hr => hp _ (List.mem_append_right _ hr))

/-- **Theorem 1.** Derived rules and one-step rules prove the same sequents. -/
theorem pr_iff_E (S : Seq) : Pr S ↔ E S := ⟨fun ⟨_, h⟩ => h.toE, E.toPr⟩

end Is5
