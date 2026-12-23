/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.CubeMeasure
public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.VectorAverage

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The genuine vector zeta integral as a determinant-weighted matrix integral. -/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Matrix Set NumberField
open scoped ENNReal Pointwise
open TruthMines.Core.NumberTheory.Arith

namespace TruthMines.Core.NumberTheory.Automorphic.GodementJacquet

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} (v : FinPlace K)

local notation "Fv" => Place.Completion (Place.fin v)
local notation "Gv" => FinitePlaceGL n v
local notation "Mv" => Matrix (Fin n) (Fin n) Fv
local notation "Kv" => finitePlaceIntegralSubgroup n v

/-- Extension by zero of the determinant-weighted vector to the true matrix
space. The integral test is imposed by restricting measure, not here. -/
def matrixVectorKernel (α : Fin n → ℂˣ) (s : ℂ) : Mv → ℂ :=
  Function.extend (fun g : Gv => g.val)
    (fun g =>
      (determinantDensity v g).toReal •
        ((normalizedSphericalVector v α).valueAt v α g * determinantWeight v s g))
    (fun _ => 0)

theorem matrixVectorKernel_val (α : Fin n → ℂˣ) (s : ℂ) (g : Gv) :
    matrixVectorKernel v α s g.val =
      (determinantDensity v g).toReal •
        ((normalizedSphericalVector v α).valueAt v α g * determinantWeight v s g) :=
  (matrixVal_isOpenEmbedding v n).injective.extend_apply _ _ g

theorem matrixVectorKernel_of_det_eq_zero (α : Fin n → ℂˣ) (s : ℂ) (A : Mv) (h : A.det = 0) :
    matrixVectorKernel v α s A = 0 :=
  Function.extend_apply' _ _ _ (fun ⟨g, hg⟩ => g.det_ne_zero (hg.symm ▸ h))

theorem matrixVectorKernel_measurable (α : Fin n → ℂˣ) (s : ℂ) :
    Measurable (matrixVectorKernel v α s) := by
  exact (matrixVal_isOpenEmbedding v n).measurableEmbedding.measurable_extend
    ((determinantDensity_measurable v).ennreal_toReal.smul
      ((UnramifiedSphericalSpace.continuous_valueAt v α (normalizedSphericalVector v α)).measurable.mul
        (determinantWeight_measurable v s))) measurable_const

private theorem weighted_vectorZetaIntegrand_eq_comp (α : Fin n → ℂˣ) (s : ℂ) :
    (fun g : Gv => (determinantDensity v g).toReal • vectorZetaIntegrand v α s g) =
      (matrixUnitCube v n).indicator (matrixVectorKernel v α s) ∘ (fun g : Gv => g.val) := by
  funext g
  by_cases hg : g ∈ integralMatrixTest v
  · simp [vectorZetaIntegrand, hg, matrixVectorKernel_val, (mem_integralMatrixTest_iff v g).1 hg]
  · have hM : g.val ∉ matrixUnitCube v n := fun h => hg ((mem_integralMatrixTest_iff v g).2 h)
    simp [vectorZetaIntegrand, hg, hM]

/-- The actual additive mass of the native hyperspecial group. -/
def integralGroupMatrixMass (n : ℕ) : ℝ≥0∞ :=
  matrixMeasure v n ((fun g : FinitePlaceGL n v => g.val) ''
    (finitePlaceIntegralSubgroup n v : Set (FinitePlaceGL n v)))

theorem integralGroupMatrixMass_ne_zero (n : ℕ) : integralGroupMatrixMass v n ≠ 0 := by
  unfold integralGroupMatrixMass
  rw [← determinantWeightedMatrixMeasure_integralGroup v]
  exact ((finitePlaceIntegralSubgroup_isOpen n v).measure_pos _
    ⟨1, (finitePlaceIntegralSubgroup n v).one_mem⟩).ne'

/-- Transfer absolute integrability and the integral itself from the
integral-matrix cube. The extension is identically zero on the singular
locus, so no removable-null-set assumption is involved. -/
theorem vectorZeta_of_matrixKernel (α : Fin n → ℂˣ) (s : ℂ)
    (μ : Measure Gv) [IsHaarMeasure μ] (hμ : μ (Kv : Set Gv) = 1)
    (h : Integrable (matrixVectorKernel v α s) (matrixUnitProbability v n)) :
    Integrable (vectorZetaIntegrand v α s) μ ∧
      (∫ g, vectorZetaIntegrand v α s g ∂μ) =
        (integralGroupMatrixMass v n).toReal⁻¹ •
          ∫ A, matrixVectorKernel v α s A ∂matrixUnitProbability v n := by
  let val : Gv → Mv := fun g => g.val
  have hv : MeasurableEmbedding val := (matrixVal_isOpenEmbedding v n).measurableEmbedding
  let F := (matrixUnitCube v n).indicator (matrixVectorKernel v α s)
  have hF : Integrable F (matrixMeasure v n) := by
    rw [matrixUnitProbability_eq_restrict] at h
    exact (integrable_indicator_iff (matrixUnitCube_measurable v n)).2 h
  have hmap : (invertibleMatrixMeasure v n).map val = (matrixMeasure v n).restrict (range val) :=
    hv.map_comap _
  have hcomp : Integrable (F ∘ val) (invertibleMatrixMeasure v n) :=
    hv.integrable_map_iff.1 (by rw [hmap]; exact hF.mono_measure Measure.restrict_le_self)
  have hfinite : ∀ᵐ g ∂invertibleMatrixMeasure v n, determinantDensity v g < ∞ :=
    Filter.Eventually.of_forall fun g => by simp [determinantDensity, determinantInverseModule]
  have hI : Integrable (vectorZetaIntegrand v α s) (determinantWeightedMatrixMeasure v n) := by
    apply (integrable_withDensity_iff_integrable_smul' (determinantDensity_measurable v) hfinite).2
    rw [weighted_vectorZetaIntegrand_eq_comp]
    exact hcomp
  have hν : μ = (integralGroupMatrixMass v n)⁻¹ • determinantWeightedMatrixMeasure v n :=
    normalizedHaar_eq_matrixDensity v μ hμ
  refine ⟨hν ▸ hI.smul_measure (ENNReal.inv_ne_top.mpr (integralGroupMatrixMass_ne_zero v n)), ?_⟩
  have hInd : (range val).indicator F = F := by
    funext A
    by_cases hA : A.det = 0
    · have h0 := matrixVectorKernel_of_det_eq_zero v α s A hA
      have h0' : F A = 0 := by by_cases hC : A ∈ matrixUnitCube v n <;> simp [F, hC, h0]
      simp [h0']
    · have hmem : A ∈ range val := ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero A hA, rfl⟩
      exact Set.indicator_of_mem hmem F
  have hInt :
      (∫ g, (determinantDensity v g).toReal • vectorZetaIntegrand v α s g
        ∂invertibleMatrixMeasure v n) =
        ∫ A, matrixVectorKernel v α s A ∂matrixUnitProbability v n := by
    calc
      _ = ∫ g, (F ∘ val) g ∂invertibleMatrixMeasure v n := by rw [weighted_vectorZetaIntegrand_eq_comp]
      _ = ∫ A, F A ∂(invertibleMatrixMeasure v n).map val := (hv.integral_map F).symm
      _ = ∫ A, F A ∂matrixMeasure v n := by rw [hmap, ← integral_indicator hv.measurableSet_range, hInd]
      _ = _ := by rw [matrixUnitProbability_eq_restrict]; exact integral_indicator (matrixUnitCube_measurable v n)
  rw [hν, integral_smul_measure, ENNReal.toReal_inv, determinantWeightedMatrixMeasure,
    integral_withDensity_eq_integral_toReal_smul (determinantDensity_measurable v) hfinite, hInt]

end TruthMines.Core.NumberTheory.Automorphic.GodementJacquet
