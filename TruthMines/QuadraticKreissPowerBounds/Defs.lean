import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt
import TruthMines.Core.OperatorTheory.Kreiss

/-!
# Definitions for the Sharp Quadratic Kreiss Power Bound

Core definitions and structural properties for the discrete-time Kreiss constant, power supremum,
sharp fixed-`K` Euclidean envelope `P_2(2, K) = 2(K + √(K^2 - 1))`, Euclidean Kreiss multiplier
`C_2(2)`, and quadratic-annihilation predicate. General Banach-space Kreiss definitions and
divided-difference foundations are re-exported from `TruthMines.Core.OperatorTheory.Kreiss`.
-/

set_option autoImplicit false

open scoped BigOperators ENNReal

namespace TruthMines.QuadraticKreissPowerBounds

export TruthMines.Core.OperatorTheory.Kreiss
  (IsKreissBounded kreissConstant powerSup IsAnnihilatedByQuadratic dividedDiff
   kreissConstant_le_ofReal_iff isKreissBounded_toReal one_le_of_isKreissBounded
   one_le_kreissConstant isKreissBounded_smul_of_mem_Ioo
   norm_le_one_of_mem_spectrum_of_isKreissBounded
   isAnnihilatedByQuadratic_iff_exists_roots isAnnihilatedByQuadratic_of_finrank_le_two
   dividedDiff_zero dividedDiff_one dividedDiff_succ mul_dividedDiff
   norm_dividedDiff_le_mul norm_dividedDiff_le_div)

section Definitions

/-- The sharp fixed-`K` Kreiss power bound `2(K + √(K^2 - 1))`. -/
noncomputable def sharpKreissBound (K : ℝ) : ℝ :=
  2 * (K + Real.sqrt (K ^ 2 - 1))

/-- The fixed-`K` two-dimensional Euclidean Kreiss power envelope `P_2(2, K)`. -/
noncomputable def euclideanFixedKEnvelope (K : ℝ) : ℝ≥0∞ :=
  ⨆ (A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
    (_ : kreissConstant A ≤ ENNReal.ofReal K), powerSup A

/-- The two-dimensional Euclidean Kreiss multiplier `C_2(2) = sup_{𝒦(A) < ∞} M(A) / 𝒦(A)`. -/
noncomputable def euclideanKreissMultiplier : ℝ≥0∞ :=
  ⨆ (A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
    (_ : kreissConstant A ≠ ⊤), powerSup A / kreissConstant A

end Definitions

section InvarianceProperties

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Conjugation by a linear isometry equivalence preserves `IsKreissBounded`. -/
theorem isKreissBounded_conjIsometry (U : E ≃ₗᵢ[ℂ] F) {A : E →L[ℂ] E} {K : ℝ} :
    IsKreissBounded (TruthMines.Core.conjIsometry U A) K ↔ IsKreissBounded A K := by
  constructor <;> intro h z hz
  · have ⟨hres, hbound⟩ := h z hz
    rw [TruthMines.Core.resolventSet_conjIsometry] at hres
    rw [TruthMines.Core.norm_resolvent_conjIsometry U A hres] at hbound
    exact ⟨hres, hbound⟩
  · have ⟨hres, hbound⟩ := h z hz
    refine ⟨?_, ?_⟩
    · rwa [TruthMines.Core.resolventSet_conjIsometry]
    · rwa [TruthMines.Core.norm_resolvent_conjIsometry U A hres]

/-- Conjugation by a linear isometry equivalence preserves `kreissConstant`. -/
theorem kreissConstant_conjIsometry (U : E ≃ₗᵢ[ℂ] F) (A : E →L[ℂ] E) :
    kreissConstant (TruthMines.Core.conjIsometry U A) = kreissConstant A := by
  classical
  unfold kreissConstant
  have hiff : (∀ z : ℂ, 1 < ‖z‖ → z ∈ resolventSet ℂ (TruthMines.Core.conjIsometry U A)) ↔
      (∀ z : ℂ, 1 < ‖z‖ → z ∈ resolventSet ℂ A) := by
    simp [TruthMines.Core.resolventSet_conjIsometry]
  by_cases hres : ∀ z : ℂ, 1 < ‖z‖ → z ∈ resolventSet ℂ A
  · rw [ite_eq_left_iff.mpr (fun h => absurd (hiff.2 hres) h),
      ite_eq_left_iff.mpr (fun h => absurd hres h)]
    refine iSup_congr fun z => iSup_congr fun hz => ?_
    rw [TruthMines.Core.norm_resolvent_conjIsometry U A (hres z hz)]
  · rw [ite_eq_right_iff.mpr (fun h => absurd (hiff.1 h) hres),
      ite_eq_right_iff.mpr (fun h => absurd h hres)]

/-- Conjugation by a linear isometry equivalence preserves `powerSup`. -/
theorem powerSup_conjIsometry (U : E ≃ₗᵢ[ℂ] F) (A : E →L[ℂ] E) :
    powerSup (TruthMines.Core.conjIsometry U A) = powerSup A := by
  unfold powerSup
  refine iSup_congr fun k => ?_
  rw [← map_pow, TruthMines.Core.norm_conjIsometry]

/-- Restriction to a finite-dimensional invariant subspace preserves `IsKreissBounded`. -/
theorem isKreissBounded_restrictInvariant {A : E →L[ℂ] E} {W : Submodule ℂ E}
    [FiniteDimensional ℂ W] (hW : ∀ x ∈ W, A x ∈ W) {K : ℝ} (hK : IsKreissBounded A K) :
    IsKreissBounded (TruthMines.Core.restrictInvariant A hW) K := by
  intro z hz
  have ⟨hres, hbound⟩ := hK z hz
  refine ⟨TruthMines.Core.mem_resolventSet_restrictInvariant A hW hres, ?_⟩
  have hle := TruthMines.Core.norm_resolvent_restrictInvariant_le A hW hres
  exact (mul_le_mul_of_nonneg_left hle (by linarith)).trans hbound

end InvarianceProperties

end TruthMines.QuadraticKreissPowerBounds
