/- Lemma 3 (right inversion) and Lemma 4c (the current world does not matter for ⊥, □, ◇). -/
import Is5.Height
namespace Is5

theorem CR.refl (S : Seq) : CR S S := .of_sub (fun _ h => h) fun q hq => ⟨q, hq, fun _ h => Or.inl h⟩

/-- Shared shape of the arguments: left rules are simulated, the right rule is handled by `hr`. -/
theorem Prov.transfer (I : Seq → Seq → Prop)
    (hI : ∀ {T S}, I T S → CR T S)
    (hat : ∀ {T S}, I T S → ∀ s, T.C ≠ .atom s)
    (keep : ∀ {T S r r'}, I T S → CR r r' → (Cur T S → Cur r r') → r.C = T.C → r'.C = S.C →
      Grow S r' → I r r')
    (hr : ∀ {n T S ps}, I T S → ps ∈ right T → (∀ p ∈ ps, Prov n p) → Prov (n + 1) S) :
    ∀ {n T S}, Prov n T → I T S → Prov n S
  | 0, _, _, h, _ => h.elim
  | n + 1, T, S, ⟨ps, hm, hp⟩, i => by
    rcases List.mem_append.1 hm with hm | hm
    · exact hr i hm hp
    · rcases left_sim (hI i) (fun s e => absurd e (hat i s)) hm with ⟨ps', hm', hh⟩ | ⟨r, hr', a, b, c⟩
      · refine ⟨ps', List.mem_append_right _ hm', fun r' hr' => ?_⟩
        obtain ⟨r, hm, ⟨a, b, c⟩ | ⟨a, b, c, d, e⟩⟩ := hh r' hr'
        · exact (hp r hm).covered a b c
        · exact Prov.transfer I hI hat keep hr (hp r hm) (keep i a b c d e)
      · exact (Prov.transfer I hI hat keep hr (hp r hr')
          (keep i a b c rfl ⟨CR.refl S, fun _ h => h⟩)).succ

/-- ∧R, ⊃R and □R can be inverted without increasing height. -/
theorem Prov.inv_and {n S a b} (h : Prov n S) (e : S.C = .and a b) :
    Prov n { S with C := a } ∧ Prov n { S with C := b } := by
  have key : ∀ c, c = a ∨ c = b → Prov n { S with C := c } := fun c hc =>
    Prov.transfer (fun T S => CR T S ∧ Cur T S ∧ T.C = .and a b ∧ S.C = c)
      (fun i => i.1) (fun i s h => by rw [i.2.2.1] at h; cases h)
      (fun i x y z w _ => ⟨x, y i.2.1, z.trans i.2.2.1, w.trans i.2.2.2⟩)
      (by
        rintro n T S ps ⟨i, j, k, l⟩ hm hp
        simp only [right, k, List.mem_cons, List.not_mem_nil, or_false] at hm; subst hm
        have done : ∀ d, d = c → Prov n { T with C := d } → Prov (n + 1) S := fun d hd h =>
          (h.covered (S := S) (i.build (CR.refl S) (fun f hf => Or.inl hf)
            fun q hq => Or.inl ⟨q, hq, fun f hf => by cases q <;> exact hf⟩) j (hd.trans l.symm)).succ
        rcases hc with rfl | rfl
        · exact done _ rfl (hp _ List.mem_cons_self)
        · exact done _ rfl (hp _ (by simp)))
      h ⟨CR.setGoal, fun f hf => .mem (Or.inl hf), e, rfl⟩
  exact ⟨key a (Or.inl rfl), key b (Or.inr rfl)⟩

theorem Prov.inv_imp {n S a b} (h : Prov n S) (e : S.C = .imp a b) :
    Prov n { S with G := a :: S.G, C := b } :=
  Prov.transfer (fun T S => CR T S ∧ Cur T S ∧ T.C = .imp a b ∧ S.C = b ∧ Known S S.G a)
    (fun i => i.1) (fun i s h => by rw [i.2.2.1] at h; cases h)
    (fun {T S r r'} i x y z w m => ⟨x, y i.2.1, z.trans i.2.2.1, w.trans i.2.2.2.1, i.2.2.2.2.mono m.1 fun g hg => .mem (Or.inl (m.2 g hg))⟩)
    (by
      rintro n T S ps ⟨i, j, k, l, m⟩ hm hp
      simp only [right, k, List.mem_cons, List.not_mem_nil, or_false] at hm; subst hm
      have ex : ∀ f ∈ a :: T.G, Known S S.G f := by
        intro f hf; rcases List.mem_cons.1 hf with rfl | hf
        · exact m
        · exact j f hf
      refine ((hp _ List.mem_cons_self).covered (S := S) (i.build (CR.refl S) (fun f hf => Or.inl hf) ?_) ex l.symm).succ
      intro q hq
      cases q with
      | none => exact Or.inr ⟨none, none_mem_places _, ex⟩
      | some v => exact Or.inl ⟨some v, by simpa [Seq.places] using hq, fun f hf => hf⟩)
    h ⟨(CR.add (p := none) (a := a)).trans CR.setGoal, fun f hf => .mem (Or.inl (List.mem_cons_of_mem _ hf)), e, rfl,
      .mem (Or.inl List.mem_cons_self)⟩

theorem Prov.inv_box {n S a} (h : Prov n S) (e : S.C = .box a) : Prov n ⟨S.G :: S.W, S.D, [], a⟩ :=
  Prov.transfer (fun T S => CR T S ∧ T.C = .box a ∧ S.C = a)
    (fun i => i.1) (fun i s h => by rw [i.2.1] at h; cases h)
    (fun i x _ z w _ => ⟨x, z.trans i.2.1, w.trans i.2.2⟩)
    (by
      rintro n T S ps ⟨i, k, l⟩ hm hp
      simp only [right, k, List.mem_cons, List.not_mem_nil, or_false] at hm; subst hm
      refine ((hp _ List.mem_cons_self).covered (S := S) (i.build (CR.refl S) (fun f hf => Or.inl hf) ?_)
        (by simp [Cur]) l.symm).succ
      intro q hq
      cases q with
      | none => exact Or.inr ⟨none, none_mem_places _, by simp [Seq.cont]⟩
      | some v =>
        have : v = T.G ∨ v ∈ T.W := by simpa [Seq.places] using hq
        rcases this with rfl | hv
        · exact Or.inl ⟨none, none_mem_places _, fun f hf => hf⟩
        · exact Or.inl ⟨some v, some_mem_places.2 hv, fun f hf => hf⟩)
    h ⟨CR.box, e, rfl⟩

/-- Lemma 4c. -/
theorem Prov.anywhere {n T S} (h : Prov n T) (hc : CR T S) (e : T.C = S.C)
    (g : S.C = .bot ∨ (∃ a, S.C = .box a) ∨ ∃ a, S.C = .dia a) : Prov n S :=
  Prov.transfer (fun T S => CR T S ∧ T.C = S.C ∧ (S.C = .bot ∨ (∃ a, S.C = .box a) ∨ ∃ a, S.C = .dia a))
    (fun i => i.1)
    (fun i s h => by
      rcases i.2.2 with g | ⟨a, g⟩ | ⟨a, g⟩ <;> rw [i.2.1, g] at h <;> cases h)
    (fun i x _ z w _ => ⟨x, z.trans (i.2.1.trans w.symm), w ▸ i.2.2⟩)
    (by
      rintro n T S ps ⟨i, k, g⟩ hm hp
      rcases g with g | ⟨a, g⟩ | ⟨a, g⟩
      · simp [right, k, g] at hm
      · simp only [right, k, g, List.mem_cons, List.not_mem_nil, or_false] at hm; subst hm
        refine ⟨[⟨S.G :: S.W, S.D, [], a⟩], List.mem_append_left _ (by simp [right, g]), ?_⟩
        intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
        exact (hp _ List.mem_cons_self).covered (box_rel i) (by simp [Cur]) rfl
      · simp only [right, k, g, List.mem_map] at hm
        obtain ⟨p, hpl, rfl⟩ := hm
        obtain ⟨p', hp', hc⟩ := i.place p hpl
        refine ⟨[S.go p' a], List.mem_append_left _ (by simp only [right, g, List.mem_map]; exact ⟨p', hp', rfl⟩), ?_⟩
        intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
        have := go_rel i (c := a) hpl hp' hc
        exact (hp _ List.mem_cons_self).covered this.1 this.2 (by cases p <;> cases p' <;> rfl))
    h ⟨hc, e, g⟩

/-- Ex falso without increasing height: a proof of ⊥ proves any goal from any world.
    So when the goal is ⊥, the twigs of a rule are no harder than the sequent itself. -/
theorem Prov.exfalso {n T S} (h : Prov n T) (hc : CR T S) (e : T.C = .bot) : Prov n S :=
  Prov.transfer (fun T S => CR T S ∧ T.C = .bot)
    (fun i => i.1) (fun i s h => by rw [i.2] at h; cases h)
    (fun i x _ z _ _ => ⟨x, z.trans i.2⟩)
    (by rintro n T S ps ⟨_, k⟩ hm _; simp [right, k] at hm)
    h ⟨hc, e⟩

theorem Prov.twig_of_bot {n S p a} (h : Prov n S) (e : S.C = .bot) (hp : p ∈ S.places) : Prov n (S.go p a) :=
  h.exfalso (CR.go hp) e

end Is5
