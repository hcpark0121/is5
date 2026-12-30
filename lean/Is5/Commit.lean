/-
Theorem 7 for the fast procedure: it commits to some rules and caches failures.
`U` is the set of failed sequents when the search ends.
-/
import Is5.Search
namespace Is5

/-- Why a sequent `S` is allowed in the failed set.
    `red p T` in the program becomes: `T` is provable with no greater height than `p`. -/
inductive Failed (U : Seq → Prop) (μ : Seq → Nat) (S : Seq) : Prop
  /-- every rule instance has a failed premise, or a premise that is `S` itself in disguise -/
  | all (h : ∀ ps ∈ rules S, ∃ p ∈ ps, (∃ T, U T ∧ ∀ n, Prov n p → Prov n T) ∨ (∀ n, Prov n p → Prov n S))
  /-- the program committed to a step whose premise `T` is no harder than `S` and is smaller -/
  | commit (T : Seq) (hT : U T) (h : ∀ n, Prov n S → Prov n T) (hμ : μ T < μ S)

/-- A set of sequents that all failed for one of these reasons contains nothing provable. -/
theorem failed_unprovable (U : Seq → Prop) (μ : Seq → Nat) (h : ∀ S, U S → Failed U μ S) :
    ∀ S, U S → ¬ Pr S := by
  have key : ∀ n m S, U S → μ S = m → ¬ Prov n S := by
    intro n
    induction n with
    | zero => intro _ _ _ _ k; exact k
    | succ n ih =>
      intro m
      induction m using Nat.strongRecOn with
      | _ m ihm =>
        intro S hS hm k
        cases h S hS with
        | commit T hT hh hμ => exact ihm (μ T) (hm ▸ hμ) T hT rfl (hh _ k)
        | all hall =>
          obtain ⟨ps, hps, hp⟩ := k
          obtain ⟨p, hpm, ⟨T, hT, hh⟩ | hh⟩ := hall ps hps
          · exact ih _ T hT rfl (hh n (hp p hpm))
          · exact ih _ S hS rfl (hh n (hp p hpm))
  intro S hS ⟨n, k⟩
  exact key n _ S hS rfl k

/-! The steps the program commits to are indeed no harder than the sequent. -/

theorem trunk_le {n S p h q} (hp : p ∈ S.places) (hq : trunks S p h = some q) (k : Prov n S) :
    ∀ r ∈ q, Prov n r := by
  have cur : ∀ {S' : Seq}, (∀ f ∈ S.G, f ∈ S'.G) → Cur S S' := fun h f hf => .mem (Or.inl (h f hf))
  intro r hr
  cases h with
  | top | and | imp => simp [trunks] at hq
  | bot => simp only [trunks, Option.some.injEq] at hq; subst hq; simp at hr
  | atom s => simp only [trunks] at hq; split at hq <;> simp at hq; subst hq; simp at hr
  | or a b =>
    simp only [trunks, Option.some.injEq] at hq; subst hq
    have g : ∀ a, Prov n (S.add p a) := fun a => k.covered CR.add
      (cur (by cases p <;> simp +contextual [Seq.add])) (by cases p <;> rfl)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact g _
  | box a =>
    simp only [trunks, Option.some.injEq] at hq; subst hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
    exact k.covered CR.glb (cur fun _ h => h) rfl
  | dia a =>
    simp only [trunks, Option.some.injEq] at hq; subst hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
    exact k.covered CR.new (cur fun _ h => h) rfl

/-- Lemma 3 as a statement about the committed right rules. -/
theorem right_le {n S} (k : Prov n S) :
    (∀ a b, S.C = .and a b → Prov n { S with C := a } ∧ Prov n { S with C := b }) ∧
    (∀ a b, S.C = .imp a b → Prov n { S with G := a :: S.G, C := b }) ∧
    (∀ a, S.C = .box a → Prov n ⟨S.G :: S.W, S.D, [], a⟩) :=
  ⟨fun _ _ e => k.inv_and e, fun _ _ e => k.inv_imp e, fun _ e => k.inv_box e⟩

end Is5
