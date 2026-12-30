/-
Theorems 5–7 for the plain procedure: search with a loop check on canonical sequents.
It always answers, a `true` answer means provable and a `false` answer means not provable.
-/
import Is5.Kripke
namespace Is5

/-! ### Canonical sequents over a finite list of formulas -/

def sublists : List α → List (List α)
  | [] => [[]]
  | a :: l => sublists l ++ (sublists l).map (a :: ·)

theorem filter_mem_sublists (p : α → Bool) : ∀ l : List α, l.filter p ∈ sublists l
  | [] => by simp [sublists]
  | a :: l => by
    have := filter_mem_sublists p l
    by_cases h : p a <;> simp [sublists, h, this]

/-- Keep the members of `F`, in the order of `F`. Sets with the same members become equal lists. -/
def cset [DecidableEq α] (F l : List α) : List α := F.filter fun a => decide (a ∈ l)

theorem mem_cset [DecidableEq α] {F l : List α} {a : α} : a ∈ cset F l ↔ a ∈ F ∧ a ∈ l := by simp [cset]

def canon (F : List Fm) (S : Seq) : Seq :=
  ⟨cset (sublists F) (S.W.map (cset F)), cset F S.D, cset F S.G, S.C⟩

def Within (F : List Fm) (S : Seq) : Prop :=
  (∀ w ∈ S.W, ∀ f ∈ w, f ∈ F) ∧ (∀ f ∈ S.D, f ∈ F) ∧ (∀ f ∈ S.G, f ∈ F) ∧ S.C ∈ F

/-- All canonical sequents over `F`. -/
def allSeqs (F : List Fm) : List Seq :=
  (sublists (sublists F)).flatMap fun W => (sublists F).flatMap fun D => (sublists F).flatMap fun G => F.map fun C => ⟨W, D, G, C⟩

theorem canon_mem {F S} (h : Within F S) : canon F S ∈ allSeqs F := by
  simp only [allSeqs, List.mem_flatMap, List.mem_map]
  exact ⟨_, filter_mem_sublists _ _, _, filter_mem_sublists _ _, _, filter_mem_sublists _ _, _, h.2.2.2, rfl⟩

theorem canon_within {F S} (h : Within F S) : Within F (canon F S) := by
  refine ⟨?_, fun f hf => (mem_cset.1 hf).1, fun f hf => (mem_cset.1 hf).1, h.2.2.2⟩
  intro w hw f hf
  obtain ⟨_, hw⟩ := mem_cset.1 hw
  obtain ⟨v, _, rfl⟩ := List.mem_map.1 hw
  exact (mem_cset.1 hf).1

theorem canon_to {F S n} (h : Within F S) (k : Prov n S) : Prov n (canon F S) := by
  have g : ∀ f ∈ S.G, f ∈ (canon F S).G := fun f hf => mem_cset.2 ⟨h.2.2.1 f hf, hf⟩
  refine k.covered (.of_sub (fun f hf => mem_cset.2 ⟨h.2.1 f hf, hf⟩) ?_) (fun f hf => .mem (Or.inl (g f hf))) rfl
  intro q hq
  cases q with
  | none => exact ⟨none, none_mem_places _, fun f hf => Or.inl (g f hf)⟩
  | some w =>
    have hw := some_mem_places.1 hq
    exact ⟨some (cset F w), some_mem_places.2 (mem_cset.2 ⟨filter_mem_sublists _ _, List.mem_map_of_mem hw⟩),
      fun f hf => Or.inl (mem_cset.2 ⟨h.1 w hw f hf, hf⟩)⟩

theorem canon_from {F S n} (k : Prov n (canon F S)) : Prov n S := by
  refine k.covered (.of_sub (fun f hf => (mem_cset.1 hf).2) ?_) (fun f hf => .mem (Or.inl (mem_cset.1 hf).2)) rfl
  intro q hq
  cases q with
  | none => exact ⟨none, none_mem_places _, fun f hf => Or.inl (mem_cset.1 hf).2⟩
  | some w =>
    obtain ⟨_, hw⟩ := mem_cset.1 (some_mem_places.1 hq)
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hw
    exact ⟨some v, some_mem_places.2 hv, fun f hf => Or.inl (mem_cset.1 hf).2⟩

/-! ### The search stays inside the subformulas -/

/-- Subformula closed. -/
def Closed (F : List Fm) : Prop := ∀ f ∈ F, match f with
  | .and a b | .or a b | .imp a b => a ∈ F ∧ b ∈ F
  | .box a | .dia a => a ∈ F
  | _ => True

def subs : Fm → List Fm
  | .and a b => .and a b :: (subs a ++ subs b)
  | .or a b => .or a b :: (subs a ++ subs b)
  | .imp a b => .imp a b :: (subs a ++ subs b)
  | .box a => .box a :: subs a
  | .dia a => .dia a :: subs a
  | f => [f]

theorem self_mem_subs (f : Fm) : f ∈ subs f := by cases f <;> simp [subs]

theorem subs_closed : ∀ f, Closed (subs f)
  | .top | .bot | .atom _ => by simp [Closed, subs]
  | .and a b | .or a b | .imp a b => by
    have ha := subs_closed a; have hb := subs_closed b
    intro g hg
    simp only [subs, List.mem_cons, List.mem_append] at hg
    rcases hg with rfl | hg | hg
    · simp [subs, self_mem_subs]
    · have := ha g hg; cases g <;> simp_all [subs]
    · have := hb g hg; cases g <;> simp_all [subs]
  | .box a | .dia a => by
    have ha := subs_closed a
    intro g hg
    simp only [subs, List.mem_cons] at hg
    rcases hg with rfl | hg
    · simp [subs, self_mem_subs]
    · have := ha g hg; cases g <;> simp_all [subs]

theorem spines_closed {F} (hF : Closed F) : ∀ {f t h}, f ∈ F → (t, h) ∈ spines f → (∀ x ∈ t, x ∈ F) ∧ h ∈ F := by
  intro f
  induction f with
  | top => intro t h _ hs; simp [spines] at hs
  | bot => intro t h hf hs; simp [spines] at hs; simp [hs, hf]
  | atom s => intro t h hf hs; simp [spines] at hs; simp [hs, hf]
  | or a b _ _ => intro t h hf hs; simp [spines] at hs; simp [hs, hf]
  | box a _ => intro t h hf hs; simp [spines] at hs; simp [hs, hf]
  | dia a _ => intro t h hf hs; simp [spines] at hs; simp [hs, hf]
  | and a b iha ihb =>
    intro t h hf hs
    have := hF _ hf
    exact (List.mem_append.1 hs).elim (iha this.1) (ihb this.2)
  | imp a b _ ihb =>
    intro t h hf hs
    have := hF _ hf
    simp only [spines, List.mem_map, Prod.mk.injEq] at hs
    obtain ⟨⟨t0, h0⟩, hs, rfl, rfl⟩ := hs
    have k := ihb this.2 hs
    exact ⟨fun x hx => (List.mem_cons.1 hx).elim (fun e => e ▸ this.1) (k.1 x), k.2⟩

theorem within_go {F S p c} (h : Within F S) (hp : p ∈ S.places) (hc : c ∈ F) : Within F (S.go p c) := by
  obtain ⟨h1, h2, h3, _⟩ := h
  cases p with
  | none => exact ⟨h1, h2, h3, hc⟩
  | some w => exact ⟨fun v hv => (List.mem_cons.1 hv).elim (fun e => e ▸ h3) (h1 v), h2, h1 w (some_mem_places.1 hp), hc⟩

theorem within_cons {F : List Fm} {a : Fm} {l : List Fm} (ha : a ∈ F) (h : ∀ f ∈ l, f ∈ F) : ∀ f ∈ a :: l, f ∈ F :=
  fun _ hf => (List.mem_cons.1 hf).elim (fun e => e ▸ ha) (h _)

theorem within_add {F S p a} (h : Within F S) (hp : p ∈ S.places) (ha : a ∈ F) : Within F (S.add p a) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  cases p with
  | none => exact ⟨h1, h2, within_cons ha h3, h4⟩
  | some w =>
    exact ⟨fun v hv => (List.mem_cons.1 hv).elim (fun e => e ▸ within_cons ha (h1 w (some_mem_places.1 hp))) (h1 v), h2, h3, h4⟩

theorem within_rules {F S ps} (hF : Closed F) (h : Within F S) (hm : ps ∈ rules S) : ∀ p ∈ ps, Within F p := by
  have ⟨h1, h2, h3, h4⟩ := h
  rcases List.mem_append.1 hm with hm | hm
  · have hC := hF _ h4
    cases e : S.C <;> simp only [e] at hC <;>
      simp only [right, e, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hm
    · subst hm; simp
    · subst hm; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨⟨h1, h2, h3, hC.1⟩, ⟨h1, h2, h3, hC.2⟩⟩
    · rcases hm with rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]
      · exact ⟨h1, h2, h3, hC.1⟩
      · exact ⟨h1, h2, h3, hC.2⟩
    · subst hm; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]
      exact ⟨h1, h2, within_cons hC.1 h3, hC.2⟩
    · subst hm; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]
      exact ⟨fun v hv => (List.mem_cons.1 hv).elim (fun e => e ▸ h3) (h1 v), h2, by simp, hC⟩
    · obtain ⟨p, hp, rfl⟩ := hm
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]
      exact within_go h hp hC
  · obtain ⟨p, hp, f, hf, t, hd, hs, q, hq, rfl⟩ := mem_left.1 hm
    have hfF : f ∈ F := by
      rcases hf with hf | hf
      · cases p with
        | none => exact h3 f hf
        | some w => exact h1 w (some_mem_places.1 hp) f hf
      · exact h2 f hf
    have ⟨ht, hh⟩ := spines_closed hF hfF hs
    intro r hr
    rcases List.mem_append.1 hr with hr | hr
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr
      exact within_go h hp (ht x hx)
    · have hhF := hF _ hh
      cases hd with
      | top | and | imp => simp [trunks] at hq
      | bot => simp only [trunks, Option.some.injEq] at hq; subst hq; simp at hr
      | atom s => simp only [trunks] at hq; split at hq <;> simp at hq; subst hq; simp at hr
      | or a b =>
        simp only [trunks, Option.some.injEq] at hq; subst hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact within_add h hp hhF.1
        · exact within_add h hp hhF.2
      | box a =>
        simp only [trunks, Option.some.injEq] at hq; subst hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
        exact ⟨h1, within_cons hhF h2, h3, h4⟩
      | dia a =>
        simp only [trunks, Option.some.injEq] at hq; subst hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
        exact ⟨fun v hv => (List.mem_cons.1 hv).elim (fun e => e ▸ within_cons hhF (by simp)) (h1 v), h2, h3, h4⟩

/-! ### The procedure -/

/-- Backward search. `path` holds the open sequents; meeting one of them again is a failure. -/
def search (F : List Fm) : Nat → List Seq → Seq → Bool
  | 0, _, _ => false
  | n + 1, path, S =>
    let S := canon F S
    if S ∈ path then false
    else (rules S).any fun ps => ps.all fun p => search F n (S :: path) p

/-- Theorem 6 (soundness). -/
theorem search_sound {F} : ∀ {n path S}, search F n path S = true → Prov n S
  | 0, _, _, h => by simp [search] at h
  | n + 1, path, S, h => by
    simp only [search] at h
    split at h
    · cases h
    · simp only [List.any_eq_true, List.all_eq_true] at h
      obtain ⟨ps, hm, hp⟩ := h
      exact canon_from ⟨ps, hm, fun p hh => search_sound (hp p hh)⟩

theorem length_le_of_nodup [DecidableEq α] : ∀ {l u : List α}, l.Nodup → (∀ x ∈ l, x ∈ u) → l.length ≤ u.length
  | [], _, _, _ => by simp
  | a :: l, u, hn, h => by
    have ⟨h1, h2⟩ := List.nodup_cons.1 hn
    have ha := h a List.mem_cons_self
    have : l.length ≤ (u.erase a).length := length_le_of_nodup h2 fun x hx =>
      (List.mem_erase_of_ne (by rintro rfl; exact h1 hx)).2 (h x (List.mem_cons_of_mem _ hx))
    have := List.length_erase_of_mem ha
    have := List.length_pos_of_mem ha
    simp only [List.length_cons]; omega

/-- Theorem 5 (termination): a path without repetition cannot be longer than the finite allSeqs,
    so `fuel` steps are always enough. Theorem 7 (completeness) uses this: if S is provable with
    height at most n and nothing on the path is, the search finds a proof. -/
theorem search_complete {F} (hF : Closed F) : ∀ {n fuel path S}, Within F S → Prov n S →
    path.Nodup → (∀ A ∈ path, A ∈ allSeqs F) → (∀ A ∈ path, ¬ Prov n A) →
    (allSeqs F).length < fuel + path.length → search F fuel path S = true := by
  intro n
  induction n with
  | zero => intro _ _ _ _ h; exact h.elim
  | succ n ih =>
    intro fuel path S hS h hnd hu hpath hfuel
    -- if a smaller height is enough, use it
    by_cases hs : Prov n S
    · exact ih hS hs hnd hu (fun A hA k => hpath A hA k.succ) hfuel
    have hc : Prov (n + 1) (canon F S) := canon_to hS h
    have hnp : canon F S ∉ path := fun hm => hpath _ hm hc
    have hlen : (canon F S :: path).length ≤ (allSeqs F).length :=
      length_le_of_nodup (List.nodup_cons.2 ⟨hnp, hnd⟩) fun x hx =>
        (List.mem_cons.1 hx).elim (fun e => e ▸ canon_mem hS) (hu x)
    simp only [List.length_cons] at hlen
    cases fuel with
    | zero => omega
    | succ fuel =>
      obtain ⟨ps, hm, hp⟩ := hc
      simp only [search, ite_eq_right hnp, List.any_eq_true, List.all_eq_true]
      refine ⟨ps, hm, fun p hpm => ih (within_rules hF (canon_within hS) hm p hpm) (hp p hpm)
        (List.nodup_cons.2 ⟨hnp, hnd⟩) ?_ ?_ (by simp only [List.length_cons]; omega)⟩
      · intro A hA; exact (List.mem_cons.1 hA).elim (fun e => e ▸ canon_mem hS) (hu A)
      · intro A hA k
        rcases List.mem_cons.1 hA with rfl | hA
        · exact hs (canon_from k)
        · exact hpath A hA k.succ

theorem length_sublists : ∀ l : List α, (sublists l).length = 2 ^ l.length
  | [] => rfl
  | a :: l => by simp [sublists, length_sublists l, Nat.pow_succ]; omega

theorem length_flatMap_const (l : List α) (f : α → List β) (k : Nat) (h : ∀ a, (f a).length = k) :
    (l.flatMap f).length = l.length * k := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, h, Nat.succ_mul]; omega

/-- The number of canonical sequents: doubly exponential in the number of subformulas. -/
def bound (n : Nat) : Nat := 2 ^ 2 ^ n * (2 ^ n * (2 ^ n * n))

theorem length_allSeqs (F : List Fm) : (allSeqs F).length = bound F.length := by
  unfold allSeqs bound
  rw [length_flatMap_const _ _ (2 ^ F.length * (2 ^ F.length * F.length)), length_sublists, length_sublists]
  intro W
  rw [length_flatMap_const _ _ (2 ^ F.length * F.length), length_sublists]
  intro D
  rw [length_flatMap_const _ _ F.length, length_sublists]
  intro G; simp

/-- The decision procedure for a formula. -/
def decideIS5 (C : Fm) : Bool :=
  let F := (subs C).eraseDups
  search F (bound F.length + 1) [] ⟨[], [], [], C⟩

theorem closed_eraseDups {F : List Fm} (h : Closed F) : Closed F.eraseDups := by
  intro f hf
  have := h f (List.mem_eraseDups.1 hf)
  cases f <;> simp_all

/-- **The procedure is correct**: it answers `true` exactly for the provable formulas. -/
theorem decideIS5_iff (C : Fm) : decideIS5 C = true ↔ E ⟨[], [], [], C⟩ := by
  rw [← pr_iff_E]
  refine ⟨fun h => ⟨_, search_sound h⟩, fun ⟨n, h⟩ => ?_⟩
  exact search_complete (closed_eraseDups (subs_closed C))
    ⟨by simp, by simp, by simp, List.mem_eraseDups.2 (self_mem_subs C)⟩ h List.nodup_nil (by simp) (by simp)
    (by simp [length_allSeqs])

/-- Corollary 8: IS5 provability is decidable. -/
instance (C : Fm) : Decidable (E ⟨[], [], [], C⟩) := decidable_of_iff _ (decideIS5_iff C)

end Is5
