/- Soundness for Kripke models of IS5: a preorder of stages, each with a growing set of worlds. -/
import Is5.Elementary
namespace Is5

structure Model where
  P : Type
  D : Type
  le : P → P → Prop
  refl : ∀ p, le p p
  trans : ∀ {p q r}, le p q → le q r → le p r
  ex : P → D → Prop
  ex_mono : ∀ {p q d}, le p q → ex p d → ex q d
  val : P → D → String → Prop
  val_mono : ∀ {p q d s}, le p q → val p d s → val q d s

def Model.force (M : Model) : M.P → M.D → Fm → Prop
  | _, _, .top => True
  | _, _, .bot => False
  | p, d, .atom s => M.val p d s
  | p, d, .and a b => M.force p d a ∧ M.force p d b
  | p, d, .or a b => M.force p d a ∨ M.force p d b
  | p, d, .imp a b => ∀ q, M.le p q → M.force q d a → M.force q d b
  | p, _, .box a => ∀ q, M.le p q → ∀ e, M.ex q e → M.force q e a
  | p, _, .dia a => ∃ e, M.ex p e ∧ M.force p e a

theorem Model.mono (M : Model) : ∀ {f p q d}, M.le p q → M.force p d f → M.force q d f
  | .top, _, _, _, _, _ => trivial
  | .bot, _, _, _, _, h => h
  | .atom _, _, _, _, l, h => M.val_mono l h
  | .and _ _, _, _, _, l, h => ⟨M.mono l h.1, M.mono l h.2⟩
  | .or _ _, _, _, _, l, h => h.imp (M.mono l) (M.mono l)
  | .imp _ _, _, _, _, l, h => fun r lr => h r (M.trans l lr)
  | .box _, _, _, _, l, h => fun r lr => h r (M.trans l lr)
  | .dia _, _, _, _, l, ⟨e, x, h⟩ => ⟨e, M.ex_mono l x, M.mono l h⟩

/-- A sequent holds at stage `p`, current world `d`. -/
def Model.sat (M : Model) (S : Seq) (p : M.P) (d : M.D) : Prop :=
  M.ex p d → (∀ f ∈ S.G, M.force p d f) →
  (∀ f ∈ S.D, ∀ q, M.le p q → ∀ e, M.ex q e → M.force q e f) →
  (∀ w ∈ S.W, ∃ e, M.ex p e ∧ ∀ f ∈ w, M.force p e f) → M.force p d S.C

theorem E.sound {S} (h : E S) (M : Model) : ∀ p d, M.sat S p d := by
  -- the element that interprets a place
  have pick : ∀ {S : Seq} {p d q}, q ∈ S.places → M.ex p d → (∀ f ∈ S.G, M.force p d f) →
      (∀ w ∈ S.W, ∃ e, M.ex p e ∧ ∀ f ∈ w, M.force p e f) →
      ∃ e, M.ex p e ∧ (∀ f ∈ S.cont q, M.force p e f) ∧ (q = none → e = d) := by
    intro S p d q hq hd hG hW
    cases q with
    | none => exact ⟨d, hd, hG, fun _ => rfl⟩
    | some w => obtain ⟨e, h1, h2⟩ := hW w (some_mem_places.1 hq); exact ⟨e, h1, h2, by simp⟩
  have use : ∀ {S : Seq} {p d q f}, At S q f → M.ex p d → (∀ f ∈ S.G, M.force p d f) →
      (∀ f ∈ S.D, ∀ q, M.le p q → ∀ e, M.ex q e → M.force q e f) →
      (∀ w ∈ S.W, ∃ e, M.ex p e ∧ ∀ f ∈ w, M.force p e f) →
      ∃ e, M.ex p e ∧ (∀ g ∈ S.cont q, M.force p e g) ∧ (q = none → e = d) ∧ M.force p e f := by
    intro S p d q f ha hd hG hD hW
    obtain ⟨e, h1, h2, h3⟩ := pick ha.1 hd hG hW
    exact ⟨e, h1, h2, h3, ha.2.elim (h2 f) fun h => hD f h p (M.refl p) e h1⟩
  -- adding a true hypothesis at a place
  have added : ∀ {S : Seq} {p d q a e}, M.sat (S.add q a) p d → M.ex p e → (∀ g ∈ S.cont q, M.force p e g) →
      (q = none → e = d) → M.force p e a → M.sat S p d := by
    intro S p d q a e h he hq hn ha hd hG hD hW
    cases q with
    | none =>
      cases hn rfl
      exact h hd (fun f hf => (List.mem_cons.1 hf).elim (fun x => x ▸ ha) (hG f)) hD hW
    | some w =>
      refine h hd hG hD fun v hv => ?_
      rcases List.mem_cons.1 hv with rfl | hv
      · exact ⟨e, he, fun f hf => (List.mem_cons.1 hf).elim (fun x => x ▸ ha) (hq f)⟩
      · exact hW v hv
  induction h with
  | @id S s ha hc =>
    intro p d hd hG hD hW
    obtain ⟨e, _, _, h3, h4⟩ := use ha hd hG hD hW
    rw [hc]; exact h3 rfl ▸ h4
  | botL ha => intro p d hd hG hD hW; obtain ⟨_, _, _, _, h⟩ := use ha hd hG hD hW; exact h.elim
  | andL1 ha _ ih =>
    intro p d hd hG hD hW; obtain ⟨e, h1, h2, h3, h4⟩ := use ha hd hG hD hW
    exact added (ih p d) h1 h2 h3 h4.1 hd hG hD hW
  | andL2 ha _ ih =>
    intro p d hd hG hD hW; obtain ⟨e, h1, h2, h3, h4⟩ := use ha hd hG hD hW
    exact added (ih p d) h1 h2 h3 h4.2 hd hG hD hW
  | @orL S q a b ha _ _ ih1 ih2 =>
    intro p d hd hG hD hW; obtain ⟨e, h1, h2, h3, h4⟩ := use ha hd hG hD hW
    have goal : ∀ c, (S.add q c).C = S.C := by intro c; cases q <;> rfl
    rcases h4 with h4 | h4
    · exact added (ih1 p d) h1 h2 h3 h4 hd hG hD hW
    · exact added (ih2 p d) h1 h2 h3 h4 hd hG hD hW
  | @impL S q a b ha _ _ ih1 ih2 =>
    intro p d hd hG hD hW; obtain ⟨e, h1, h2, h3, h4⟩ := use ha hd hG hD hW
    have hae : M.force p e a := by
      cases q with
      | none => cases h3 rfl; exact ih1 p d hd hG hD hW
      | some w =>
        refine ih1 p e h1 h2 hD fun v hv => ?_
        rcases List.mem_cons.1 hv with rfl | hv
        · exact ⟨d, hd, hG⟩
        · exact hW v hv
    exact added (ih2 p d) h1 h2 h3 (h4 p (M.refl p) hae) hd hG hD hW
  | boxL ha _ ih =>
    intro p d hd hG hD hW; obtain ⟨e, _, _, _, h4⟩ := use ha hd hG hD hW
    exact ih p d hd hG (fun f hf => (List.mem_cons.1 hf).elim (fun x => x ▸ h4) (hD f)) hW
  | diaL ha _ ih =>
    intro p d hd hG hD hW; obtain ⟨_, _, _, _, e, h5, h6⟩ := use ha hd hG hD hW
    refine ih p d hd hG hD fun v hv => ?_
    rcases List.mem_cons.1 hv with rfl | hv
    · exact ⟨e, h5, fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; exact hf ▸ h6⟩
    · exact hW v hv
  | topR h => intro p d _ _ _ _; rw [h]; trivial
  | andR h _ _ ih1 ih2 => intro p d a b c e; rw [h]; exact ⟨ih1 p d a b c e, ih2 p d a b c e⟩
  | orR1 h _ ih => intro p d a b c e; rw [h]; exact Or.inl (ih p d a b c e)
  | orR2 h _ ih => intro p d a b c e; rw [h]; exact Or.inr (ih p d a b c e)
  | impR h _ ih =>
    intro p d hd hG hD hW; rw [h]; intro q l ha
    refine ih q d (M.ex_mono l hd) (fun f hf => (List.mem_cons.1 hf).elim (fun x => x ▸ ha) fun hf => M.mono l (hG f hf))
      (fun f hf r lr => hD f hf r (M.trans l lr)) fun w hw => ?_
    obtain ⟨e, h1, h2⟩ := hW w hw; exact ⟨e, M.ex_mono l h1, fun f hf => M.mono l (h2 f hf)⟩
  | boxR h _ ih =>
    intro p d hd hG hD hW; rw [h]; intro q l e he
    refine ih q e he (by simp) (fun f hf r lr => hD f hf r (M.trans l lr)) fun w hw => ?_
    rcases List.mem_cons.1 hw with rfl | hw
    · exact ⟨d, M.ex_mono l hd, fun f hf => M.mono l (hG f hf)⟩
    · obtain ⟨e, h1, h2⟩ := hW w hw; exact ⟨e, M.ex_mono l h1, fun f hf => M.mono l (h2 f hf)⟩
  | @diaR S q a h hq _ ih =>
    intro p d hd hG hD hW; rw [h]
    obtain ⟨e, h1, h2, h3⟩ := pick hq hd hG hW
    refine ⟨e, h1, ?_⟩
    cases q with
    | none => cases h3 rfl; exact ih p d hd hG hD hW
    | some w =>
      refine ih p e h1 h2 hD fun v hv => ?_
      rcases List.mem_cons.1 hv with rfl | hv
      · exact ⟨d, hd, hG⟩
      · exact hW v hv

/-- What is provable is true in every model. -/
theorem Pr.sound {C : Fm} (h : Pr ⟨[], [], [], C⟩) (M : Model) (p : M.P) (d : M.D) (hd : M.ex p d) : M.force p d C :=
  ((pr_iff_E _).1 h).sound M p d hd (by simp) (by simp) (by simp)

end Is5
