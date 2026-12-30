/-
Lemmas 2–4: weakening, merging worlds, removing implied hypotheses, right inversion and
changing the current world. None of them increases the height of a proof.
-/
import Is5.Calculus
namespace Is5

/-- `f` is present at a world with contents `w`, or follows from smaller hypotheses. -/
def Known (S : Seq) : List Fm → Fm → Prop
  | _, .top => True
  | w, .bot => Fm.bot ∈ w ∨ Fm.bot ∈ S.D
  | w, .atom s => Fm.atom s ∈ w ∨ Fm.atom s ∈ S.D
  | w, .and a b => (Fm.and a b ∈ w ∨ Fm.and a b ∈ S.D) ∨ (Known S w a ∧ Known S w b)
  | w, .or a b => (Fm.or a b ∈ w ∨ Fm.or a b ∈ S.D) ∨ (Known S w a ∨ Known S w b)
  | w, .imp a b => (Fm.imp a b ∈ w ∨ Fm.imp a b ∈ S.D) ∨ Known S w b
  | w, .box a => (Fm.box a ∈ w ∨ Fm.box a ∈ S.D) ∨ Known S [] a
  | w, .dia a => (Fm.dia a ∈ w ∨ Fm.dia a ∈ S.D) ∨ ∃ q ∈ S.places, Known S (S.cont q) a

theorem Known.mem {S w f} (h : f ∈ w ∨ f ∈ S.D) : Known S w f := by
  cases f <;> simp only [Known] <;> first | trivial | exact h | exact Or.inl h

/-- Every world of `T` is covered by a world of `S`. Nothing is said about the current world. -/
structure CR (T S : Seq) : Prop where
  glob : ∀ f ∈ T.D, Known S [] f
  place : ∀ q ∈ T.places, ∃ q' ∈ S.places, ∀ f ∈ T.cont q, Known S (S.cont q') f

def Cur (T S : Seq) : Prop := ∀ f ∈ T.G, Known S S.G f

theorem Known.weaken {S} : ∀ {f : Fm} {w w' : List Fm}, (∀ g ∈ w, g ∈ w') → Known S w f → Known S w' f
  | .top, _, _, _, _ => trivial
  | .bot, _, _, h, k => k.imp_left (h _)
  | .atom _, _, _, h, k => k.imp_left (h _)
  | .and _ _, _, _, h, k => k.imp (Or.imp_left (h _)) fun k => ⟨k.1.weaken h, k.2.weaken h⟩
  | .or _ _, _, _, h, k => k.imp (Or.imp_left (h _)) (Or.imp (Known.weaken h) (Known.weaken h))
  | .imp _ _, _, _, h, k => k.imp (Or.imp_left (h _)) (Known.weaken h)
  | .box _, _, _, h, k => k.imp_left (Or.imp_left (h _))
  | .dia _, _, _, h, k => k.imp_left (Or.imp_left (h _))

theorem Known.mono {T S} (h : CR T S) : ∀ {f : Fm} {w w' : List Fm}, (∀ g ∈ w, Known S w' g) → Known T w f → Known S w' f := by
  have base : ∀ {f : Fm} {w w' : List Fm}, (∀ g ∈ w, Known S w' g) → (f ∈ w ∨ f ∈ T.D) → Known S w' f :=
    fun hw k => k.elim (hw _) fun k => (h.glob _ k).weaken (by simp)
  intro f
  induction f with
  | top => intros; trivial
  | bot => intro w w' hw k; exact base hw k
  | atom s => intro w w' hw k; exact base hw k
  | and a b iha ihb =>
    intro w w' hw k; exact k.elim (base hw) fun k => Or.inr ⟨iha hw k.1, ihb hw k.2⟩
  | or a b iha ihb =>
    intro w w' hw k; exact k.elim (base hw) fun k => Or.inr (k.imp (iha hw) (ihb hw))
  | imp a b _ ihb => intro w w' hw k; exact k.elim (base hw) fun k => Or.inr (ihb hw k)
  | box a ih => intro w w' hw k; exact k.elim (base hw) fun k => Or.inr (ih (by simp) k)
  | dia a ih =>
    intro w w' hw k
    refine k.elim (base hw) fun ⟨q, hq, k⟩ => Or.inr ?_
    obtain ⟨q', hq', hh⟩ := h.place q hq
    exact ⟨q', hq', ih hh k⟩

theorem CR.trans {A B C} (h : CR A B) (k : CR B C) : CR A C where
  glob f hf := (h.glob f hf).mono k (by simp)
  place q hq := by
    obtain ⟨q', hq', h1⟩ := h.place q hq
    obtain ⟨r, hr, h2⟩ := k.place q' hq'
    exact ⟨r, hr, fun f hf => (h1 f hf).mono k h2⟩

/-- Plain inclusion. -/
theorem CR.of_sub {T S : Seq} (hD : ∀ f ∈ T.D, f ∈ S.D)
    (hp : ∀ q ∈ T.places, ∃ q' ∈ S.places, ∀ f ∈ T.cont q, f ∈ S.cont q' ∨ f ∈ S.D) : CR T S where
  glob f hf := .mem (Or.inr (hD f hf))
  place q hq := let ⟨q', hq', h⟩ := hp q hq; ⟨q', hq', fun f hf => .mem (h f hf)⟩

theorem CR.go {S : Seq} {p c} (_ : p ∈ S.places) : CR S (S.go p c) := by
  refine .of_sub ?_ ?_
  · cases p <;> simp [Seq.go]
  · intro q hq
    cases p with
    | none => exact ⟨q, by simpa [Seq.places, Seq.go] using hq, fun f hf => Or.inl (by cases q <;> simpa [Seq.cont, Seq.go] using hf)⟩
    | some w =>
      cases q with
      | none => exact ⟨some S.G, by simp [Seq.places, Seq.go], fun f hf => Or.inl hf⟩
      | some v => exact ⟨some v, by simp_all [Seq.places, Seq.go], fun f hf => Or.inl hf⟩

theorem CR.add {S : Seq} {p a} : CR S (S.add p a) := by
  refine .of_sub ?_ ?_
  · cases p <;> simp [Seq.add]
  · intro q hq
    cases p with
    | none =>
      refine ⟨q, by simpa [Seq.places, Seq.add] using hq, fun f hf => Or.inl ?_⟩
      cases q <;> simp_all [Seq.cont, Seq.add]
    | some w =>
      refine ⟨q, by cases q <;> simp_all [Seq.places, Seq.add], fun f hf => Or.inl ?_⟩
      cases q <;> simp_all [Seq.cont, Seq.add]

theorem CR.glb {S : Seq} {a} : CR S { S with D := a :: S.D } := by
  refine .of_sub (by simp +contextual) fun q hq => ⟨q, hq, fun f hf => Or.inl ?_⟩
  cases q <;> exact hf

theorem CR.new {S : Seq} {w} : CR S { S with W := w :: S.W } := by
  refine .of_sub (by simp) fun q hq => ⟨q, by cases q <;> simp_all [Seq.places], fun f hf => Or.inl ?_⟩
  cases q <;> exact hf

theorem CR.box {S : Seq} {c} : CR S ⟨S.G :: S.W, S.D, [], c⟩ := by
  refine .of_sub (by simp) fun q hq => ?_
  cases q with
  | none => exact ⟨some S.G, by simp [Seq.places], fun f hf => Or.inl hf⟩
  | some v => exact ⟨some v, by simp_all [Seq.places], fun f hf => Or.inl hf⟩

/-- Build `CR T' S'` from `CR T S` when the worlds of `T'` are old ones or covered directly. -/
theorem CR.build {T S T' S'} (h : CR T S) (k : CR S S')
    (hD : ∀ f ∈ T'.D, f ∈ T.D ∨ Known S' [] f)
    (hp : ∀ q ∈ T'.places, (∃ r ∈ T.places, ∀ f ∈ T'.cont q, f ∈ T.cont r) ∨
      ∃ q' ∈ S'.places, ∀ f ∈ T'.cont q, Known S' (S'.cont q') f) : CR T' S' where
  glob f hf := (hD f hf).elim ((h.trans k).glob f) id
  place q hq := (hp q hq).elim (fun ⟨r, hr, hh⟩ =>
    let ⟨q', hq', h'⟩ := (h.trans k).place r hr; ⟨q', hq', fun f hf => h' f (hh f hf)⟩) id

/-- `p` in `T` is covered by `p'` in `S`. -/
def Cov (T S : Seq) (p p' : Place) : Prop := ∀ f ∈ T.cont p, Known S (S.cont p') f

theorem go_rel {T S : Seq} (h : CR T S) {p p' c} (hp : p ∈ T.places) (hp' : p' ∈ S.places)
    (hc : Cov T S p p') : CR (T.go p c) (S.go p' c) ∧ Cur (T.go p c) (S.go p' c) := by
  have key : ∀ f ∈ (T.go p c).G, Known (S.go p' c) (S.go p' c).G f := by
    intro f hf
    have h1 : f ∈ T.cont p := by cases p <;> exact hf
    refine (hc f h1).mono (CR.go hp') fun g hg => .mem (Or.inl ?_)
    cases p' <;> exact hg
  refine ⟨h.build (CR.go hp') ?_ ?_, key⟩
  · intro f hf; left; cases p <;> exact hf
  · intro q hq
    cases q with
    | none => right; exact ⟨none, none_mem_places _, key⟩
    | some v =>
      left
      cases p with
      | none => exact ⟨some v, by simpa [Seq.places, Seq.go] using hq, fun f hf => hf⟩
      | some w =>
        have : v = T.G ∨ v ∈ T.W := by simpa [Seq.places, Seq.go] using hq
        rcases this with rfl | hv
        · exact ⟨none, none_mem_places _, fun f hf => hf⟩
        · exact ⟨some v, some_mem_places.2 hv, fun f hf => hf⟩

theorem add_rel {T S : Seq} (h : CR T S) {p p' a} (hp : p ∈ T.places) (hc : Cov T S p p') :
    CR (T.add p a) (S.add p' a) := by
  have ex : ∃ q' ∈ (S.add p' a).places, ∀ f ∈ a :: T.cont p, Known (S.add p' a) ((S.add p' a).cont q') f := by
    refine ⟨(match p' with | none => none | some w => some (a :: w)), ?_, ?_⟩
    · cases p' <;> simp [Seq.places, Seq.add]
    · intro f hf
      rcases List.mem_cons.1 hf with rfl | hf
      · exact .mem (Or.inl (by cases p' <;> simp [Seq.cont, Seq.add]))
      · refine (hc f hf).mono CR.add fun g hg => .mem (Or.inl ?_)
        cases p' <;> simp_all [Seq.cont, Seq.add]
  refine h.build CR.add ?_ ?_
  · intro f hf; left; cases p <;> exact hf
  · intro q hq
    cases p with
    | none =>
      cases q with
      | none => exact Or.inr ex
      | some v => exact Or.inl ⟨some v, by simpa [Seq.places, Seq.add] using hq, fun f hf => hf⟩
    | some w =>
      cases q with
      | none => exact Or.inl ⟨none, none_mem_places _, fun f hf => hf⟩
      | some v =>
        have : v = a :: w ∨ v ∈ T.W := by simpa [Seq.places, Seq.add] using hq
        rcases this with rfl | hv
        · exact Or.inr ex
        · exact Or.inl ⟨some v, some_mem_places.2 hv, fun f hf => hf⟩

theorem glb_rel {T S : Seq} (h : CR T S) {a} : CR { T with D := a :: T.D } { S with D := a :: S.D } := by
  refine h.build CR.glb ?_ ?_
  · intro f hf
    rcases List.mem_cons.1 hf with rfl | hf
    · exact Or.inr (.mem (Or.inr List.mem_cons_self))
    · exact Or.inl hf
  · intro q hq; exact Or.inl ⟨q, hq, fun f hf => by cases q <;> exact hf⟩

theorem new_rel {T S : Seq} (h : CR T S) {w} : CR { T with W := w :: T.W } { S with W := w :: S.W } := by
  refine h.build CR.new (fun f hf => Or.inl hf) ?_
  intro q hq
  cases q with
  | none => exact Or.inl ⟨none, none_mem_places _, fun f hf => hf⟩
  | some v =>
    have : v = w ∨ v ∈ T.W := by simpa [Seq.places] using hq
    rcases this with rfl | hv
    · exact Or.inr ⟨some v, by simp [Seq.places], fun f hf => .mem (Or.inl hf)⟩
    · exact Or.inl ⟨some v, some_mem_places.2 hv, fun f hf => hf⟩

theorem Cur.grow {T S S'} (h : Cur T S) (k : CR S S') (hG : ∀ f ∈ S.G, f ∈ S'.G) : Cur T S' :=
  fun f hf => (h f hf).mono k fun g hg => .mem (Or.inl (hG g hg))

/-- `S'` has at least the hypotheses of `S`, also at the current world. -/
def Grow (S S' : Seq) : Prop := CR S S' ∧ ∀ f ∈ S.G, f ∈ S'.G

/-- The head of a derived rule adds nothing new. -/
def Useless (S : Seq) (w : List Fm) : Fm → Prop
  | .or a b => Known S w a ∨ Known S w b
  | .box a => Known S [] a
  | .dia a => ∃ q ∈ S.places, Known S (S.cont q) a
  | _ => False

/-- A rule that starts at a known hypothesis can start at one that is really there
    (with no more twigs), or it is useless. -/
theorem Known.spine {S} : ∀ {f w t h}, Known S w f → (t, h) ∈ spines f →
    (∃ g, (g ∈ w ∨ g ∈ S.D) ∧ ∃ t', (∀ x ∈ t', x ∈ t) ∧ (t', h) ∈ spines g) ∨ Useless S w h := by
  have real : ∀ {f : Fm} {w : List Fm} {t : List Fm} {h : Fm}, (f ∈ w ∨ f ∈ S.D) → (t, h) ∈ spines f →
      (∃ g, (g ∈ w ∨ g ∈ S.D) ∧ ∃ t', (∀ x ∈ t', x ∈ t) ∧ (t', h) ∈ spines g) ∨ Useless S w h :=
    fun k hs => Or.inl ⟨_, k, _, fun _ hx => hx, hs⟩
  intro f
  induction f with
  | top => intro w t h _ hs; simp [spines] at hs
  | bot => intro w t h k hs; exact real k hs
  | atom s => intro w t h k hs; exact real k hs
  | and a b iha ihb =>
    intro w t h k hs
    rcases k with k | ⟨ka, kb⟩
    · exact real k hs
    · rcases List.mem_append.1 hs with hs | hs
      · exact iha ka hs
      · exact ihb kb hs
  | or a b _ _ =>
    intro w t h k hs
    rcases k with k | k
    · exact real k hs
    · right; simp [spines] at hs; rw [hs.2]; exact k
  | imp a b _ ihb =>
    intro w t h k hs
    rcases k with k | k
    · exact real k hs
    · simp only [spines, List.mem_map, Prod.mk.injEq] at hs
      obtain ⟨⟨t0, h0⟩, hs, rfl, rfl⟩ := hs
      rcases ihb k hs with ⟨g, hg, t', ht, hs'⟩ | u
      · exact Or.inl ⟨g, hg, t', fun x hx => List.mem_cons_of_mem _ (ht x hx), hs'⟩
      · exact Or.inr u
  | box a _ =>
    intro w t h k hs
    rcases k with k | k
    · exact real k hs
    · right; simp [spines] at hs; rw [hs.2]; exact k
  | dia a _ =>
    intro w t h k hs
    rcases k with k | k
    · exact real k hs
    · right; simp [spines] at hs; rw [hs.2]; exact k

/-- Simulation of left rules. Twigs become related sequents with the same goal, trunks keep the
    two original goals; or one trunk of `T` is already covered by `S`. -/
theorem left_sim {T S : Seq} (h : CR T S)
    (hat : ∀ s, T.C = .atom s → S.C = .atom s ∧ Cur T S) {ps} (hm : ps ∈ left T) :
    (∃ ps' ∈ left S, ∀ r' ∈ ps', ∃ r ∈ ps,
        (CR r r' ∧ Cur r r' ∧ r.C = r'.C) ∨
        (CR r r' ∧ (Cur T S → Cur r r') ∧ r.C = T.C ∧ r'.C = S.C ∧ Grow S r')) ∨
    (∃ r ∈ ps, CR r S ∧ (Cur T S → Cur r S) ∧ r.C = T.C) := by
  obtain ⟨p, hp, f, hf, t, hd, hs, q, hq, rfl⟩ := mem_left.1 hm
  have ⟨p', hp', hc, hn⟩ : ∃ p' ∈ S.places, Cov T S p p' ∧ (Cur T S → p = none → p' = none) := by
    by_cases hcur : Cur T S ∧ p = none
    · obtain ⟨hcur, rfl⟩ := hcur
      exact ⟨none, none_mem_places _, hcur, fun _ _ => rfl⟩
    · obtain ⟨p', hp', hc⟩ := h.place p hp
      exact ⟨p', hp', hc, fun a b => absurd ⟨a, b⟩ hcur⟩
  have kf : Known S (S.cont p') f := hf.elim (hc f) fun hf => (h.glob f hf).weaken (by simp)
  have addCur : ∀ a, Cur T S → Cur (T.add p a) (S.add p' a) := by
    intro a hcur
    cases p with
    | none =>
      cases hn hcur rfl
      intro g hg
      rcases List.mem_cons.1 hg with rfl | hg
      · exact .mem (Or.inl List.mem_cons_self)
      · exact hcur.grow (CR.add (p := none) (a := a)) (fun f hf => List.mem_cons_of_mem _ hf) g hg
    | some w =>
      have := hcur.grow (CR.add (p := p') (a := a)) (by cases p' <;> simp +contextual [Seq.add])
      exact this
  rcases kf.spine hs with ⟨g, hg, t', ht, hs'⟩ | u
  · -- the same head, started at a hypothesis of S
    left
    have ⟨q', hq', hr⟩ : ∃ q', trunks S p' hd = some q' ∧ ∀ r' ∈ q', ∃ r ∈ q,
        CR r r' ∧ (Cur T S → Cur r r') ∧ r.C = T.C ∧ r'.C = S.C ∧ Grow S r' := by
      cases hd with
      | top => simp [trunks] at hq
      | and => simp [trunks] at hq
      | imp => simp [trunks] at hq
      | bot => exact ⟨[], rfl, by simp⟩
      | atom s =>
        simp only [trunks] at hq
        split at hq
        · next hh =>
          obtain ⟨e, hcur⟩ := hat s hh.2
          exact ⟨[], by simp [trunks, hn hcur hh.1, e], by simp⟩
        · cases hq
      | or a b =>
        simp only [trunks, Option.some.injEq] at hq; subst hq
        refine ⟨_, rfl, ?_⟩
        have goals : ∀ x, (T.add p x).C = T.C ∧ (S.add p' x).C = S.C ∧ Grow S (S.add p' x) := by
          intro x; refine ⟨?_, ?_, CR.add, ?_⟩
          · cases p <;> rfl
          · cases p' <;> rfl
          · cases p' <;> simp +contextual [Seq.add]
        intro r' hr'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
        rcases hr' with rfl | rfl
        · exact ⟨T.add p a, by simp, add_rel h hp hc, addCur a, goals a⟩
        · exact ⟨T.add p b, by simp, add_rel h hp hc, addCur b, goals b⟩
      | box a =>
        simp only [trunks, Option.some.injEq] at hq; subst hq
        refine ⟨_, rfl, ?_⟩
        intro r' hr'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'; subst hr'
        exact ⟨_, List.mem_cons_self, glb_rel h, fun c => c.grow CR.glb (fun _ h => h), rfl, rfl, CR.glb, fun _ h => h⟩
      | dia a =>
        simp only [trunks, Option.some.injEq] at hq; subst hq
        refine ⟨_, rfl, ?_⟩
        intro r' hr'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'; subst hr'
        exact ⟨_, List.mem_cons_self, new_rel h, fun c => c.grow CR.new (fun _ h => h), rfl, rfl, CR.new, fun _ h => h⟩
    refine ⟨t'.map (S.go p') ++ q', mem_left.2 ⟨p', hp', g, hg, t', hd, hs', q', hq', rfl⟩, ?_⟩
    intro r' hr'
    rcases List.mem_append.1 hr' with hr' | hr'
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr'
      refine ⟨T.go p x, List.mem_append_left _ (List.mem_map_of_mem (ht x hx)), Or.inl ?_⟩
      have := go_rel h (c := x) hp hp' hc
      exact ⟨this.1, this.2, by cases p <;> cases p' <;> rfl⟩
    · obtain ⟨r, hr0, hh⟩ := hr r' hr'
      exact ⟨r, List.mem_append_right _ hr0, Or.inr hh⟩
  · -- the trunk is covered by S already
    right
    have addK : ∀ a, Known S (S.cont p') a → CR (T.add p a) S ∧ (Cur T S → Cur (T.add p a) S) ∧ (T.add p a).C = T.C := by
      intro a ka
      have refl : CR S S := .of_sub (fun _ h => h) fun q hq => ⟨q, hq, fun _ h => Or.inl h⟩
      have ex : ∀ f ∈ a :: T.cont p, Known S (S.cont p') f := by
        intro f hf; rcases List.mem_cons.1 hf with rfl | hf
        · exact ka
        · exact hc f hf
      refine ⟨h.build refl (fun f hf => Or.inl (by cases p <;> exact hf)) ?_, ?_, by cases p <;> rfl⟩
      · intro q hq
        cases p with
        | none =>
          cases q with
          | none => exact Or.inr ⟨p', hp', ex⟩
          | some v => exact Or.inl ⟨some v, by simpa [Seq.places, Seq.add] using hq, fun f hf => hf⟩
        | some w =>
          cases q with
          | none => exact Or.inl ⟨none, none_mem_places _, fun f hf => hf⟩
          | some v =>
            have : v = a :: w ∨ v ∈ T.W := by simpa [Seq.places, Seq.add] using hq
            rcases this with rfl | hv
            · exact Or.inr ⟨p', hp', ex⟩
            · exact Or.inl ⟨some v, some_mem_places.2 hv, fun f hf => hf⟩
      · intro hcur
        cases p with
        | none => cases hn hcur rfl; exact ex
        | some w => exact hcur
    have refl : CR S S := .of_sub (fun _ h => h) fun q hq => ⟨q, hq, fun _ h => Or.inl h⟩
    cases hd with
    | or a b =>
      simp only [trunks, Option.some.injEq] at hq; subst hq
      rcases u with u | u
      · exact ⟨T.add p a, by simp, addK a u⟩
      · exact ⟨T.add p b, by simp, addK b u⟩
    | box a =>
      simp only [trunks, Option.some.injEq] at hq; subst hq
      refine ⟨_, List.mem_append_right _ List.mem_cons_self, h.build refl ?_ ?_, fun c => c, rfl⟩
      · intro f hf; rcases List.mem_cons.1 hf with rfl | hf
        · exact Or.inr u
        · exact Or.inl hf
      · intro q hq; exact Or.inl ⟨q, hq, fun f hf => by cases q <;> exact hf⟩
    | dia a =>
      simp only [trunks, Option.some.injEq] at hq; subst hq
      obtain ⟨r, hr, kr⟩ := u
      refine ⟨_, List.mem_append_right _ List.mem_cons_self, h.build refl (fun f hf => Or.inl hf) ?_, fun c => c, rfl⟩
      intro q hq
      cases q with
      | none => exact Or.inl ⟨none, none_mem_places _, fun f hf => hf⟩
      | some v =>
        have : v = [a] ∨ v ∈ T.W := by simpa [Seq.places] using hq
        rcases this with rfl | hv
        · refine Or.inr ⟨r, hr, fun f hf => ?_⟩
          simp only [Seq.cont, List.mem_cons, List.not_mem_nil, or_false] at hf; subst hf; exact kr
        · exact Or.inl ⟨some v, some_mem_places.2 hv, fun f hf => hf⟩
    | _ => exact u.elim

theorem box_rel {T S : Seq} (h : CR T S) {c} :
    CR ⟨T.G :: T.W, T.D, [], c⟩ ⟨S.G :: S.W, S.D, [], c⟩ := by
  refine h.build CR.box (fun f hf => Or.inl hf) ?_
  intro q hq
  cases q with
  | none => exact Or.inr ⟨none, none_mem_places _, by simp [Seq.cont]⟩
  | some v =>
    have : v = T.G ∨ v ∈ T.W := by simpa [Seq.places] using hq
    rcases this with rfl | hv
    · exact Or.inl ⟨none, none_mem_places _, fun f hf => hf⟩
    · exact Or.inl ⟨some v, some_mem_places.2 hv, fun f hf => hf⟩

theorem CR.setGoal {S : Seq} {d : Fm} : CR S { S with C := d } :=
  .of_sub (fun _ h => h) fun q hq => ⟨q, hq, fun f hf => Or.inl (by cases q <;> exact hf)⟩

theorem CR.goal {T S : Seq} (h : CR T S) (c d : Fm) : CR { T with C := c } { S with C := d } :=
  h.build CR.setGoal (fun _ hf => Or.inl hf) fun q hq => Or.inl ⟨q, hq, fun f hf => by cases q <;> exact hf⟩

theorem Cur.goal {T S : Seq} (h : Cur T S) (c d : Fm) : Cur { T with C := c } { S with C := d } :=
  h.grow (S' := { S with C := d }) (.of_sub (fun _ h => h) fun q hq => ⟨q, hq, fun f hf => Or.inl (by cases q <;> exact hf)⟩) fun _ h => h

/-- Lemmas 2, 4a and 4b: weakening, merging, and removing implied hypotheses. -/
theorem Prov.covered : ∀ {n T S}, Prov n T → CR T S → Cur T S → T.C = S.C → Prov n S
  | 0, _, _, h, _, _, _ => h.elim
  | n + 1, T, S, ⟨ps, hm, hp⟩, h, hcur, hC => by
    rcases List.mem_append.1 hm with hm | hm
    · -- right rules
      have fin : ∀ ps', ps' ∈ right S → (∀ r' ∈ ps', ∃ r ∈ ps, CR r r' ∧ Cur r r' ∧ r.C = r'.C) → Prov (n + 1) S :=
        fun ps' hm' hh => ⟨ps', List.mem_append_left _ hm', fun r' hr' =>
          let ⟨r, hr, a, b, c⟩ := hh r' hr'; (hp r hr).covered a b c⟩
      cases e : T.C with
      | top => exact fin [] (by simp [right, ← hC, e]) (by simp)
      | bot => simp [right, e] at hm
      | atom s => simp [right, e] at hm
      | and a b =>
        simp only [right, e, List.mem_cons, List.not_mem_nil, or_false] at hm; subst hm
        refine fin [{ S with C := a }, { S with C := b }] (by simp [right, ← hC, e]) ?_
        intro r' hr'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
        rcases hr' with rfl | rfl
        · exact ⟨_, List.mem_cons_self, h.goal _ _, hcur.goal _ _, rfl⟩
        · exact ⟨{ T with C := b }, by simp, h.goal _ _, hcur.goal _ _, rfl⟩
      | or a b =>
        simp only [right, e, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl
        · refine fin [{ S with C := a }] (by simp [right, ← hC, e]) ?_
          intro r' hr'
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'; subst hr'
          exact ⟨_, List.mem_cons_self, h.goal _ _, hcur.goal _ _, rfl⟩
        · refine fin [{ S with C := b }] (by simp [right, ← hC, e]) ?_
          intro r' hr'
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'; subst hr'
          exact ⟨_, List.mem_cons_self, h.goal _ _, hcur.goal _ _, rfl⟩
      | imp a b =>
        simp only [right, e, List.mem_cons, List.not_mem_nil, or_false] at hm; subst hm
        refine fin [{ S with G := a :: S.G, C := b }] (by simp [right, ← hC, e]) ?_
        intro r' hr'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'; subst hr'
        have h1 := (add_rel h (a := a) (none_mem_places T) (p' := none) hcur).goal b b
        refine ⟨_, List.mem_cons_self, h1, ?_, rfl⟩
        intro f hf
        rcases List.mem_cons.1 hf with rfl | hf
        · exact .mem (Or.inl List.mem_cons_self)
        · exact (hcur.grow (CR.add (p := none) (a := a)) (fun f hf => List.mem_cons_of_mem _ hf)).goal b b f hf
      | box a =>
        simp only [right, e, List.mem_cons, List.not_mem_nil, or_false] at hm; subst hm
        refine fin [⟨S.G :: S.W, S.D, [], a⟩] (by simp [right, ← hC, e]) ?_
        intro r' hr'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'; subst hr'
        exact ⟨_, List.mem_cons_self, box_rel h, by simp [Cur], rfl⟩
      | dia a =>
        simp only [right, e, List.mem_map] at hm
        obtain ⟨p, hpl, rfl⟩ := hm
        obtain ⟨p', hp', hc⟩ := h.place p hpl
        refine fin [S.go p' a] (by simp only [right, ← hC, e, List.mem_map]; exact ⟨p', hp', rfl⟩) ?_
        intro r' hr'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'; subst hr'
        have := go_rel h (c := a) hpl hp' hc
        exact ⟨_, List.mem_cons_self, this.1, this.2, by cases p <;> cases p' <;> rfl⟩
    · rcases left_sim h (fun s e => ⟨hC ▸ e, hcur⟩) hm with ⟨ps', hm', hh⟩ | ⟨r, hr, a, b, c⟩
      · refine ⟨ps', List.mem_append_right _ hm', fun r' hr' => ?_⟩
        obtain ⟨r, hr, ⟨a, b, c⟩ | ⟨a, b, c, d, _⟩⟩ := hh r' hr'
        · exact (hp r hr).covered a b c
        · exact (hp r hr).covered a (b hcur) (by rw [c, d, hC])
      · exact ((hp r hr).covered a (b hcur) (c.trans hC)).succ

end Is5
