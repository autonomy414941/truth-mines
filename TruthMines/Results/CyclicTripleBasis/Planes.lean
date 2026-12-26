module

public import TruthMines.Results.CyclicTripleBasis.Directions
public import TruthMines.Results.CyclicTripleBasis.Blocks

/-! # Three concurrent planes, with every triple of columns independent

Assign the same slope to the two directions of each prescribed pair.
All directions have the form (1, a, b). Thus each pair spans a plane
containing the last coordinate axis. A perturbation of a parabola in
the last coordinate suffices to keep the determinants nonzero.
-/

@[expose] public section

open scoped Classical

namespace TruthMines.Results.CyclicTripleBasis

variable {T : Type}

def Independent (d : T → Col) : Prop :=
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k → (triMat (d i) (d j) (d k)).det ≠ 0

def Aligned (d : T → Col) (p : T × T) : Prop :=
  (d p.1).m = (d p.2).m ∧ (d p.1).a = (d p.2).a

lemma Has.at_most_two {p : T × T} {i j k : T} (hi : Has p i) (hj : Has p j) (hk : Has p k)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : False := by
  unfold Has at *
  grind

/-- Distinct positive identifiers for the finitely many labels. -/
noncomputable def label [Fintype T] (i : T) : ℤ := ((Fintype.equivFin T i).val : ℤ) + 1

lemma label_inj [Fintype T] : Function.Injective (label (T := T)) := by
  intro i j h
  exact (Fintype.equivFin _).injective (Fin.ext (Nat.cast_injective (add_right_cancel h)))

lemma label_ne [Fintype T] (i : T) : label i ≠ 0 := by unfold label; omega

private lemma slopes [Fintype T] (p : ThreePairs T) (hp : Separate p) :
    ∃ a : T → ℤ, a p.1.1 = a p.1.2 ∧ a p.2.1.1 = a p.2.1.2 ∧ a p.2.2.1 = a p.2.2.2 ∧
      ∀ i j k, i ≠ j → i ≠ k → j ≠ k → a i = a j → a i = a k → False := by
  let f (i : T) : Fin 3 ⊕ T :=
    if Has p.1 i then Sum.inl 0 else
    if Has p.2.1 i then Sum.inl 1 else
    if Has p.2.2 i then Sum.inl 2 else Sum.inr i
  have hh (q : T × T) : Has q q.1 ∧ Has q q.2 := ⟨Or.inl rfl, Or.inr rfl⟩
  have h₁ (x : T) (h : Has p.2.1 x) : ¬ Has p.1 x := fun a => hp.1 x a h
  have h₂ (x : T) (h : Has p.2.2 x) : ¬ Has p.1 x := fun a => hp.2.1 x a h
  have h₃ (x : T) (h : Has p.2.2 x) : ¬ Has p.2.1 x := fun a => hp.2.2 x a h
  refine ⟨label ∘ f, ?_, ?_, ?_, ?_⟩
  · simp [f, (hh p.1).1, (hh p.1).2]
  · have H := hh p.2.1
    simp [f, h₁ _ H.1, h₁ _ H.2, H.1, H.2]
  · have H := hh p.2.2
    simp [f, h₂ _ H.1, h₂ _ H.2, h₃ _ H.1, h₃ _ H.2, H.1, H.2]
  · intro i j k hij hik hjk h g
    have H := label_inj h
    have G := label_inj g
    have ht (q : T × T) : ¬(Has q i ∧ Has q j ∧ Has q k) :=
      fun z => Has.at_most_two z.1 z.2.1 z.2.2 hij hik hjk
    change f i = f j at H
    change f i = f k at G
    have A := ht p.1
    have B := ht p.2.1
    have D := ht p.2.2
    unfold f at H G
    grind

variable [Fintype T]

lemma independent_columns : ∃ d : T → Col, Independent d := by
  refine ⟨fun i => startCol 0 0 (label i), fun _ _ _ hij hik hjk => ?_⟩
  exact start_tri _ _ _ _ _ (label_inj.ne hij) (label_inj.ne hik) (label_inj.ne hjk)

theorem concurrent_planes (p : ThreePairs T) (hp : Separate p) :
    ∃ d : T → Col, Independent d ∧ Aligned d p.1 ∧ Aligned d p.2.1 ∧ Aligned d p.2.2 := by
  obtain ⟨a, ha, hb, hc, h⟩ := slopes p hp
  let base (i j k : T) := (a j - a i) * (a k - a i) * (a k - a j)
  let lin (i j k : T) :=
    (a j - a i) * (label k - label i) - (a k - a i) * (label j - label i)
  obtain ⟨r, hr⟩ := avoid_linear (fun x : T × T × T => base x.1 x.2.1 x.2.2)
    (fun x => lin x.1 x.2.1 x.2.2)
  let d (i : T) : Col := ⟨1, a i, a i ^ 2 + r * label i⟩
  refine ⟨d, ?_, ⟨rfl, ha⟩, ⟨rfl, hb⟩, ⟨rfl, hc⟩⟩
  intro i j k hij hik hjk
  rw [tri_det]
  have e : base i j k ≠ 0 ∨ lin i j k ≠ 0 := by
    by_cases h₁ : a i = a j
    · have h₂ := h i j k hij hik hjk h₁
      right
      simp [lin, ← h₁, sub_ne_zero.mpr (Ne.symm h₂), sub_ne_zero.mpr (label_inj.ne hij.symm)]
    by_cases h₂ : a i = a k
    · right
      simp [lin, ← h₂, sub_ne_zero.mpr (Ne.symm h₁), sub_ne_zero.mpr (label_inj.ne hik.symm)]
    by_cases h₃ : a j = a k
    · right
      have hh := mul_ne_zero (sub_ne_zero.mpr (Ne.symm h₁)) (sub_ne_zero.mpr (label_inj.ne hjk.symm))
      unfold lin
      rw [← h₃]
      convert hh using 1
      ring
    exact Or.inl (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (Ne.symm h₁))
      (sub_ne_zero.mpr (Ne.symm h₂))) (sub_ne_zero.mpr (Ne.symm h₃)))
  have H := hr (i,j,k) e
  dsimp only [d, base, lin] at H ⊢
  convert H using 1
  ring

end TruthMines.Results.CyclicTripleBasis
