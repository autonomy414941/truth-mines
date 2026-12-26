module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import TruthMines.Core.InformationTheory.FiniteEntropy

/-!
# Comparing a parent with a local twirl of its tests

All complex spaces can be viewed as real spaces for this estimate.
The filter acts on the projected vector. No lower bound on the
nonzero spectrum of the averaged parent is used.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.FilteredParents
open Finset TruthMines.Core.InformationTheory
open scoped InnerProductSpace Classical

abbrev Op (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] := Module.End ℝ V

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {F D M P : Op V} {t s : ℝ}

/-- Order information about the observable used to detect departure
from a ground space after averaging. -/
structure Minorant (M D : Op V) : Prop where
  pos : ∀ x, 0 ≤ ⟪x, M x⟫_ℝ
  bound : ∀ x, ⟪x, M x⟫_ℝ ≤ ‖x‖ ^ 2
  below : ∀ x, ⟪x, M x⟫_ℝ ≤ ⟪x, D x⟫_ℝ

/-- A comparison on a sector. The first two estimates arise from
summing over overlapping supports, with t proportional to the maximum
number of neighbors of one test. -/
structure Comparison (P F D : Op V) (s t : ℝ) : Prop where
  lower : ∀ x, P x = x →
    ‖D x‖ ^ 2 + t * ⟪x, D x⟫_ℝ ≤ 4 * ⟪F x, D x + t • x⟫_ℝ
  upper : ∀ x, P x = x →
    ‖F x‖ ^ 2 ≤ s ^ 2 * (‖D x‖ ^ 2 + t * ⟪x, D x⟫_ℝ)
  invariant : ∀ x, P (D x) = D (P x)
  project : ∀ x, P (P x) = P x

theorem Minorant.solve [FiniteDimensional ℝ V] (m : Minorant M D)
    (h : Comparison P F D s t) (ht : 0 < t) (v : V) :
    ∃ x, P x = x ∧ D x + t • x = P v := by
  let A : Op V := D + t • LinearMap.id
  have evalA (x : V) : A x = D x + t • x := rfl
  have hinj : Function.Injective A := by
    intro x y eq
    have hz : A (x-y) = 0 := by rw [map_sub, eq, sub_self]
    have hh := congrArg (fun z => ⟪x-y,z⟫_ℝ) hz
    rw [evalA, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      inner_zero_right] at hh
    by_contra hne
    have hn := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    linarith [m.pos (x-y), m.below (x-y), mul_pos ht (pow_pos hn 2)]
  obtain ⟨x,hx⟩ := LinearMap.injective_iff_surjective.mp hinj (P v)
  refine ⟨x, hinj ?_, hx⟩
  have heq : A (P x) = P (A x) := by
    rw [evalA, evalA, map_add, map_smul, h.invariant]
  rw [heq, hx, h.project]

theorem Minorant.variational (m : Minorant M D) (ht : 0 ≤ t) (x : V) :
    ⟪D x + t • x, M (D x + t • x)⟫_ℝ ≤
      (1+t) * (‖D x‖ ^ 2 + t * ⟪x, D x⟫_ℝ) := by
  have aux := m.pos (D x - x)
  rw [map_sub, inner_sub_right, inner_sub_left, inner_sub_left] at aux
  rw [map_add, map_smul, inner_add_right, inner_add_left, inner_add_left,
    real_inner_smul_right, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right]
  linarith [mul_nonneg ht aux,
    mul_le_mul_of_nonneg_left (m.bound (D x)) (show 0 ≤ 1+t by linarith),
    mul_le_mul_of_nonneg_left (m.below x) (show 0 ≤ (1+t)*t by positivity)]

theorem Minorant.add (m : Minorant M D) (x y : V) :
    ⟪x+y,M (x+y)⟫_ℝ ≤ 2 * ⟪x,M x⟫_ℝ + 2 * ‖y‖ ^ 2 := by
  have aux := m.pos (x-y)
  rw [map_sub, inner_sub_right, inner_sub_left, inner_sub_left] at aux
  rw [map_add, inner_add_right, inner_add_left, inner_add_left]
  linarith [m.bound y]

theorem Comparison.filtered (h : Comparison P F D s t) (hF : F.IsSymmetric)
    (v x : V) (hv : F v = 0) (hx : P x = x) (hu : D x + t • x = P v) :
    ‖D x‖ ^ 2 + t * ⟪x, D x⟫_ℝ ≤ 16 * s ^ 2 * ‖v - P v‖ ^ 2 := by
  let A := ‖D x‖ ^ 2 + t * ⟪x, D x⟫_ℝ
  have hb : A ≤ 4 * ‖F x‖ * ‖v-P v‖ := by
    have hh := h.lower x hx
    rw [hu] at hh
    have hl := neg_le_abs ⟪F x, v - P v⟫_ℝ
    have hle := hl.trans (abs_real_inner_le_norm _ _)
    rw [inner_sub_right, hF, hv, inner_zero_right] at hle
    dsimp [A]
    linarith
  by_cases ha : A ≤ 0
  · exact ha.trans (by positivity)
  have hp := lt_of_not_ge ha
  apply le_of_mul_le_mul_left _ hp
  change A * A ≤ _
  have hh : A ^ 2 ≤ (4 * ‖F x‖ * ‖v-P v‖) ^ 2 := pow_le_pow_left₀ hp.le hb 2
  have ub : ‖F x‖ ^ 2 ≤ s ^ 2 * A := h.upper x hx
  linarith [mul_le_mul_of_nonneg_right ub (sq_nonneg ‖v-P v‖)]

/-- Uniform leakage of the unaveraged ground vector. -/
theorem comparison_bound [FiniteDimensional ℝ V] (m : Minorant M D)
    (h : Comparison P F D s t) (ht : 0 < t) (hF : F.IsSymmetric)
    (v : V) (hv : F v = 0) :
    ⟪v, M v⟫_ℝ ≤ (32 * (1+t) * s ^ 2 + 2) * ‖v-P v‖ ^ 2 := by
  obtain ⟨x,hx,hu⟩ := m.solve h ht v
  have h1 := m.variational ht.le x
  rw [hu] at h1
  have h2 := m.add (P v) (v-P v)
  rw [add_sub_cancel] at h2
  linarith [mul_le_mul_of_nonneg_left (h.filtered hF v x hv hx hu)
    (show 0 ≤ 1+t by linarith)]

end TruthMines.Results.FilteredParents
