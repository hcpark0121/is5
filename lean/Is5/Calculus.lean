/-
The calculus D: derived left rules + right rules (paper, Section 5.2).
A sequent is (W; D; G ⊢ C): other worlds, global hypotheses, current world, goal.
Hypotheses are never removed.
-/
namespace Is5

inductive Fm where
  | top | bot | atom (s : String)
  | and (a b : Fm) | or (a b : Fm) | imp (a b : Fm) | box (a : Fm) | dia (a : Fm)
  deriving DecidableEq, Repr

structure Seq where
  W : List (List Fm)
  D : List Fm
  G : List Fm
  C : Fm
  deriving DecidableEq

/-- `none` is the current world, `some w` is a world of `W`. -/
abbrev Place := Option (List Fm)

namespace Seq
def places (S : Seq) : List Place := none :: S.W.map some
def cont (S : Seq) : Place → List Fm
  | none => S.G
  | some w => w
/-- Move to the world `p` and prove `c` there. -/
def go (S : Seq) (p : Place) (c : Fm) : Seq := match p with
  | none => { S with C := c }
  | some w => ⟨S.G :: S.W, S.D, w, c⟩
/-- Add a hypothesis at `p`. -/
def add (S : Seq) (p : Place) (a : Fm) : Seq := match p with
  | none => { S with G := a :: S.G }
  | some w => { S with W := (a :: w) :: S.W }
end Seq

/-- Paths from a hypothesis down to a head: (twigs, head). -/
def spines : Fm → List (List Fm × Fm)
  | .top => []
  | .and a b => spines a ++ spines b
  | .imp a b => (spines b).map fun x => (a :: x.1, x.2)
  | .bot => [([], .bot)]
  | .atom s => [([], .atom s)]
  | .or a b => [([], .or a b)]
  | .box a => [([], .box a)]
  | .dia a => [([], .dia a)]

def trunks (S : Seq) (p : Place) : Fm → Option (List Seq)
  | .atom s => if p = none ∧ S.C = .atom s then some [] else none
  | .bot => some []
  | .or a b => some [S.add p a, S.add p b]
  | .box a => some [{ S with D := a :: S.D }]
  | .dia a => some [{ S with W := [a] :: S.W }]
  | _ => none

/-- Each element is the list of premises of one rule instance. -/
def left (S : Seq) : List (List Seq) :=
  S.places.flatMap fun p => (S.cont p ++ S.D).flatMap fun f => (spines f).flatMap fun x =>
    match trunks S p x.2 with
    | some q => [x.1.map (S.go p) ++ q]
    | none => []

def right (S : Seq) : List (List Seq) := match S.C with
  | .top => [[]]
  | .and a b => [[{ S with C := a }, { S with C := b }]]
  | .or a b => [[{ S with C := a }], [{ S with C := b }]]
  | .imp a b => [[{ S with G := a :: S.G, C := b }]]
  | .box a => [[⟨S.G :: S.W, S.D, [], a⟩]]
  | .dia a => S.places.map fun p => [S.go p a]
  | _ => []

def rules (S : Seq) : List (List Seq) := right S ++ left S

/-- Provable with height at most `n`. -/
def Prov : Nat → Seq → Prop
  | 0, _ => False
  | n + 1, S => ∃ ps ∈ rules S, ∀ p ∈ ps, Prov n p

def Pr (S : Seq) : Prop := ∃ n, Prov n S

theorem Prov.succ : ∀ {n S}, Prov n S → Prov (n + 1) S
  | 0, _, h => h.elim
  | _ + 1, _, ⟨ps, hm, h⟩ => ⟨ps, hm, fun p hp => (h p hp).succ⟩

theorem Prov.mono {n m S} (h : Prov n S) (le : n ≤ m) : Prov m S := by
  induction le with
  | refl => exact h
  | step _ ih => exact ih.succ

theorem Pr.of_rule {S ps} (hm : ps ∈ rules S) (h : ∀ p ∈ ps, Pr p) : Pr S := by
  have : ∃ n, ∀ p ∈ ps, Prov n p := by
    clear hm
    induction ps with
    | nil => exact ⟨0, by simp⟩
    | cons a l ih =>
      obtain ⟨n, hn⟩ := ih fun p hp => h p (List.mem_cons_of_mem _ hp)
      obtain ⟨m, hm⟩ := h a List.mem_cons_self
      refine ⟨n + m, fun p hp => ?_⟩
      rcases List.mem_cons.1 hp with rfl | hp
      · exact hm.mono (by omega)
      · exact (hn p hp).mono (by omega)
  obtain ⟨n, hn⟩ := this
  exact ⟨n + 1, ps, hm, hn⟩

theorem mem_left {S : Seq} {ps} : ps ∈ left S ↔
    ∃ p ∈ S.places, ∃ f, (f ∈ S.cont p ∨ f ∈ S.D) ∧ ∃ t h, (t, h) ∈ spines f ∧
      ∃ q, trunks S p h = some q ∧ ps = t.map (S.go p) ++ q := by
  simp only [left, List.mem_flatMap, List.mem_append]
  constructor
  · rintro ⟨p, hp, f, hf, ⟨t, h⟩, hs, hq⟩
    refine ⟨p, hp, f, hf, t, h, hs, ?_⟩
    cases e : trunks S p h <;> simp_all
  · rintro ⟨p, hp, f, hf, t, h, hs, q, hq, rfl⟩
    exact ⟨p, hp, f, hf, (t, h), hs, by simp [hq]⟩

theorem none_mem_places (S : Seq) : (none : Place) ∈ S.places := by simp [Seq.places]
theorem some_mem_places {S : Seq} {w} : (some w : Place) ∈ S.places ↔ w ∈ S.W := by simp [Seq.places]

end Is5
