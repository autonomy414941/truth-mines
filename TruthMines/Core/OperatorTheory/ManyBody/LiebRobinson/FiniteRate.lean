module

public import Mathlib.Topology.Order.Lattice
public import TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.TimeDependent

/-!
# The finite-volume interaction norm

In a finite volume the rate in the Lieb–Robinson estimate can be the actual
finite supremum of the weighted pair strengths. Its continuity follows from
finiteness and the time-continuity of the terms.
-/

@[expose] public section

open Set MeasureTheory
open scoped BigOperators Matrix.Norms.L2Operator

namespace TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ} {a b : ℝ}

/-- The finite-volume F-norm for a spatial kernel K (in particular,
K(x,y) = F(dist(x,y))). The supremum of an empty family is zero. -/
noncomputable def Interaction.finiteRate (Φ : Interaction d a b)
    (K : ι → ι → ℝ) (r : ℝ) : ℝ :=
  (Finset.univ : Finset (ι × ι)).toList.foldr
    (fun xy m => max (Φ.pairStrength xy.1 xy.2 r / K xy.1 xy.2) m) 0

private theorem pairStrength_continuousOn (Φ : Interaction d a b) (x y : ι) :
    ContinuousOn (Φ.pairStrength x y) (Icc a b) := by
  apply continuousOn_finsetSum
  intro Z _
  by_cases hz : x ∈ Z ∧ y ∈ Z
  · simpa [hz] using (Φ.continuousOn_term Z).norm
  · simpa [hz] using (continuousOn_const (c := (0 : ℝ)) (s := Icc a b))

private theorem continuousOn_foldr_max {γ : Type*} (I : List γ)
    (f : γ → ℝ → ℝ) (s : Set ℝ)
    (hf : ∀ i ∈ I, ContinuousOn (f i) s) :
    ContinuousOn (fun r => I.foldr (fun i m => max (f i r) m) 0) s := by
  induction I with
  | nil => exact continuousOn_const
  | cons i I ih =>
    have h₁ := hf i (List.mem_cons_self)
    have h₂ := ih (fun j hj => hf j (List.mem_cons_of_mem i hj))
    exact h₁.sup h₂

private theorem foldr_max_nonneg {γ : Type*} (I : List γ) (f : γ → ℝ) :
    0 ≤ I.foldr (fun i m => max (f i) m) 0 := by
  induction I with
  | nil => exact le_rfl
  | cons i I ih => exact ih.trans (le_max_right _ _)

private theorem le_foldr_max {γ : Type*} (I : List γ) (f : γ → ℝ)
    {x : γ} (hx : x ∈ I) : f x ≤ I.foldr (fun i m => max (f i) m) 0 := by
  induction I with
  | nil => cases hx
  | cons i I ih =>
    rcases List.mem_cons.mp hx with h | h
    · subst i
      exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem Interaction.finiteRate_continuousOn (Φ : Interaction d a b)
    (K : ι → ι → ℝ) (hK : ∀ x y, 0 < K x y) :
    ContinuousOn (Φ.finiteRate K) (Icc a b) := by
  apply continuousOn_foldr_max
  intro xy _
  exact (pairStrength_continuousOn Φ xy.1 xy.2).div continuousOn_const
    (fun _ _ => ne_of_gt (hK xy.1 xy.2))

theorem Interaction.finiteRate_spec (Φ : Interaction d a b) (K : ι → ι → ℝ)
    (hK : ∀ x y, 0 < K x y) (r : ℝ) :
    0 ≤ Φ.finiteRate K r ∧ ∀ x y, Φ.pairStrength x y r ≤ Φ.finiteRate K r * K x y := by
  let I := (Finset.univ : Finset (ι × ι)).toList
  let f := fun xy : ι × ι => Φ.pairStrength xy.1 xy.2 r / K xy.1 xy.2
  refine ⟨foldr_max_nonneg I f, fun x y => (div_le_iff₀ (hK x y)).mp ?_⟩
  have hi : (x, y) ∈ I := by simp [I]
  exact le_foldr_max I f hi

/-- The finite-volume time-dependent Lieb–Robinson bound using the actual
weighted interaction rate, rather than a supplied dominating function. -/
theorem Interaction.finite_volume_lieb_robinson
    (Φ : Interaction d a b) (hab : a ≤ b) (hd : ∀ i, 0 < d i)
    (K : ι → ι → ℝ) (C : ℝ) (hC : 0 < C)
    (hK : ∀ x y, 0 < K x y ∧ K x y = K y x)
    (hConv : ∀ x y, ∑ z, K x z * K z y ≤ C * K x y) :
    ∃ U : ℝ → ℝ → SpinOp d, IsPropagator Φ U ∧
      ∀ (t s : ℝ), t ∈ Icc a b → s ∈ Icc a b →
        ∀ (X Y : Finset ι), Disjoint X Y →
          ∀ (A B : SpinOp d), SupportedOn X A → SupportedOn Y B →
            ‖⁅heisenberg U t s A, B⁆‖ ≤
              2 * ‖A‖ * ‖B‖ / C * (growth C (Φ.finiteRate K) (min s t) (max s t) - 1) *
                min (pairWeight K (Φ.boundary X) Y) (pairWeight K X (Φ.boundary Y)) :=
  timeDependent_commutator_bound Φ K C (Φ.finiteRate K) hab hd hC
    (fun x y => ⟨(hK x y).1.le, (hK x y).2⟩) hConv
    (Φ.finiteRate_continuousOn K (fun x y => (hK x y).1))
    (fun r _ => Φ.finiteRate_spec K (fun x y => (hK x y).1) r)

end TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson
