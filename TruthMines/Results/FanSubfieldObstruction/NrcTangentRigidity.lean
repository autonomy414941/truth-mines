module

public import TruthMines.Results.FanSubfieldObstruction.NrcTangentRank
public import TruthMines.Results.FanSubfieldObstruction.NrcTangentResidual
public import TruthMines.Results.FanSubfieldObstruction.NrcTangentGeometry

/-!
# Parent Chowdhury rigidity on the rational-tangent model line

Every nonrational parameter on the infinity tangent line has a constant
one-dimensional mixed kernel, pinned down by the unimodular polynomial left
inverse and excluded from extending to the parent kernel by the `{1, 2, 3}`
second boundary with pair `{4, 5}`.
-/

@[expose] public section

open TruthMines.Core.LinearAlgebra.ArcMatrix.ProjectiveArcs

namespace TruthMines.FanSubfieldObstruction.NrcSecant

open Finset GlynnBoundary TruthMines.ArcMatrixKernelRigidity

variable {K : Type*} [Field K]

/-- Every degree-two Chowdhury left-kernel vector on `tangentLift φ t` vanishes
on all five-element subsets at every nonrational parameter `t`. -/
theorem tangent_parent_zero (φ : F9 →+* K) (t : K) (ht : ∀ z : F9, t ≠ φ z)
    {y : Finset (Fin 11) → K}
    (hy : InChowdhuryLeftKernel (tangentLift φ t) 2 y) :
    ∀ C, C.card = 5 → y C = 0 := by
  classical
  let x := puncturedWeight (tangentLift φ t) 0 y
  let z := tangentMixedVector φ
  let k := x (row 177).val
  have hv := (tangent_isArc_iff φ t).mpr ht
  have hx := puncturedWeight_mem hv (by decide) 0 pivot_ok hy
  have hz := tangentMixedVector_mem φ t
  have hdiff : InHeightPencil (tangentLift φ t) 0 pivot (fun C => x C - k * z C) := by
    intro S hs ha
    obtain ⟨h1, h2⟩ := hx S hs ha
    obtain ⟨h3, h4⟩ := hz S hs ha
    dsimp only [x, z]
    constructor
    · simp only [sum_sub_distrib, ← mul_sum, h1, h3, mul_zero, sub_self]
    · simp only [sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum, h2, h4, mul_zero, sub_self]
  have he (d : Fin 252) : x (row d).val = k * tangentMixedWeight φ d := by
    apply sub_eq_zero.mp
    simpa only [z, tangentMixedVector_row] using tangent_mixed_zero_of_row φ t hdiff
      (by simp [z, k, tangentMixedWeight, tangentCoeff_pivot]) d
  have hr := tangent_residual_zero_of_parent φ t hy
  change tangentResidual φ t (fun d => x (row d).val) = 0 at hr
  rw [funext he, tangent_residual_smul] at hr
  have hk := (mul_eq_zero.mp hr).resolve_right (tangent_residual_mixedWeight_ne φ t)
  apply puncturedWeight_detects hv (by decide) 0 hy
  intro C hc hzero
  obtain ⟨d, hd⟩ := row.surjective (⟨C, hc, hzero⟩ : GlynnRow)
  simpa only [x, hd, hk, zero_mul] using he d

/-- Complete classification of the model rational-tangent line over any extension of `GF(9)`. -/
theorem tangent_model_classification (φ : F9 →+* K) (t : K) (ht : ∀ z : F9, t ≠ φ z) :
    IsArc (tangentLift φ t) ∧
    (hankel φ (tangentHeight φ t)).rank = 2 ∧
    ¬ ReciprocalClass φ (tangentHeight φ t) ∧
    ¬ LiesOnNRC (tangentLift φ t) ∧
    ¬ ∃ y, (∃ C, C.card = 5 ∧ y C ≠ 0) ∧ InChowdhuryLeftKernel (tangentLift φ t) 2 y := by
  refine ⟨(tangent_isArc_iff φ t).mpr ht, tangent_hankel_rank φ t,
    tangent_not_reciprocal φ t ht, tangent_not_nrc φ t ht, ?_⟩
  rintro ⟨y, ⟨C, hC, hne⟩, hy⟩
  exact hne (tangent_parent_zero φ t ht hy C hC)

end TruthMines.FanSubfieldObstruction.NrcSecant
