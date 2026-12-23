/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.GLMeasureBridge
public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.StandardLocal

import Mathlib.MeasureTheory.Integral.Prod

/-! Removal of the hyperspecial average by actual Haar invariance and Fubini. -/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Matrix NumberField
open TruthMines.Core.NumberTheory.Arith

namespace TruthMines.Core.NumberTheory.Automorphic.GodementJacquet

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} (v : FinPlace K)

local notation "Gv" => FinitePlaceGL n v
local notation "Kv" => finitePlaceIntegralSubgroup n v

theorem mem_integralMatrixTest_iff (g : Gv) :
    g ∈ integralMatrixTest v ↔ g.val ∈ matrixUnitCube v n :=
  (mem_matrixUnitCube_iff v g.val).symm

theorem integralMatrixTest_measurable : MeasurableSet (integralMatrixTest (n := n) v) := by
  convert (matrixVal_isOpenEmbedding v n).measurableEmbedding.measurable
    (matrixUnitCube_measurable v n) using 1
  ext g
  exact mem_integralMatrixTest_iff v g

/-- Left hyperspecial translation preserves the actual integral cutoff. -/
theorem mem_integralMatrixTest_mul_left (k : Kv) (g : Gv) :
    k.val * g ∈ integralMatrixTest v ↔ g ∈ integralMatrixTest v := by
  let O := (Place.fin v).subring.matrix (n := Fin n)
  have hk : k.val.val ∈ O := Minuscule.hasIntegralEntries_of_integralGroup v k
  have hki : k⁻¹.val.val ∈ O := Minuscule.hasIntegralEntries_of_integralGroup v k⁻¹
  change (k.val * g).val ∈ O ↔ g.val ∈ O
  constructor
  · intro hg
    have h := O.mul_mem hki hg
    change (k.val⁻¹ * (k.val * g)).val ∈ O at h
    simpa [← mul_assoc] using h
  · exact O.mul_mem hk

theorem determinantWeight_mul_left (s : ℂ) (k : Kv) (g : Gv) :
    determinantWeight v s (k.val * g) = determinantWeight v s g := by
  have h : v.ord (k.val * g).det = v.ord g.det := by
    rw [map_mul]
    have hsum : v.ord (k.val.det * g.det) = v.ord k.val.det + v.ord g.det :=
      map_mul v.ordHom _ _
    rw [hsum, determinant_order_eq_zero_of_integral v k.val k.property, zero_add]
  simp only [determinantWeight, h]

theorem determinantWeight_measurable (s : ℂ) :
    Measurable (determinantWeight (n := n) v s) := by
  have h₁ : Continuous (fun g : Gv => v.ord g.det) :=
    v.continuous_ord.comp Matrix.GeneralLinearGroup.continuous_det
  have h₂ : Continuous (fun g : Gv => (v.ord g.det : ℂ)) :=
    continuous_of_discreteTopology.comp h₁
  have hq : (v.asIdeal.absNorm : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v)).ne'
  have he : determinantWeight (n := n) v s = fun g : Gv =>
      Complex.exp (Complex.log (v.asIdeal.absNorm : ℂ) *
        (-(v.ord g.det : ℂ) * (s + ((n : ℂ) - 1) / 2))) := by
    funext g
    exact Complex.cpow_def_of_ne_zero hq _
  rw [he]
  exact (Complex.continuous_exp.comp (continuous_const.mul
    (h₂.neg.mul continuous_const))).measurable

/-- The unaveraged spherical integral on the actual local group. -/
def vectorZetaIntegrand (α : Fin n → ℂˣ) (s : ℂ) : Gv → ℂ :=
  (integralMatrixTest v).indicator
    (fun g => (normalizedSphericalVector v α).valueAt v α g * determinantWeight v s g)

theorem vectorZetaIntegrand_measurable (α : Fin n → ℂˣ) (s : ℂ) :
    Measurable (vectorZetaIntegrand v α s) := by
  exact ((UnramifiedSphericalSpace.continuous_valueAt v α
    (normalizedSphericalVector v α)).measurable.mul (determinantWeight_measurable v s)).indicator
      (integralMatrixTest_measurable v)

private theorem integral_vectorZetaIntegrand_left (α : Fin n → ℂˣ) (s : ℂ)
    (κ : Measure Kv) (g : Gv) :
    (∫ k : Kv, vectorZetaIntegrand v α s (k.val * g) ∂κ) =
      sphericalZetaIntegrand v α κ s g := by
  by_cases hg : g ∈ integralMatrixTest v
  · have he : ∀ k : Kv, vectorZetaIntegrand v α s (k.val * g) =
        (normalizedSphericalVector v α).valueAt v α (k.val * g) * determinantWeight v s g := by
      intro k
      rw [vectorZetaIntegrand, Set.indicator_of_mem ((mem_integralMatrixTest_mul_left v k g).2 hg),
        determinantWeight_mul_left]
    simp only [he, integral_mul_const, sphericalZetaIntegrand, Set.indicator_of_mem hg,
      sphericalCoefficient]
  · have he (k : Kv) : vectorZetaIntegrand v α s (k.val * g) = 0 :=
      Set.indicator_of_notMem (fun h => hg ((mem_integralMatrixTest_mul_left v k g).1 h)) _
    simp [he, sphericalZetaIntegrand, Set.indicator_of_notMem hg]

/-- Absolute integrability of the single spherical vector implies that of
its compact coefficient average, and both local zeta integrals coincide.
The proof changes order in a genuinely integrable product, not formally. -/
theorem sphericalZeta_of_vectorZeta (α : Fin n → ℂˣ) (s : ℂ)
    (κ : Measure Kv) [IsProbabilityMeasure κ] (μ : Measure Gv) [IsHaarMeasure μ]
    (h : Integrable (vectorZetaIntegrand v α s) μ) :
    Integrable (sphericalZetaIntegrand v α κ s) μ ∧
      sphericalZeta v α κ μ s = ∫ g, vectorZetaIntegrand v α s g ∂μ := by
  have : LocallyCompactSpace (Matrix (Fin n) (Fin n) (Place.fin v).Completion) :=
    inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → (Place.fin v).Completion))
  have : LocallyCompactSpace Gv := (matrixVal_isOpenEmbedding v n).locallyCompactSpace
  have : SecondCountableTopology Gv := generalLinearGroup_secondCountable n
  let F := vectorZetaIntegrand v α s
  let B : Kv × Gv → ℂ := fun p => F (p.1.val * p.2)
  have hB : Measurable B :=
    (vectorZetaIntegrand_measurable v α s).comp
      ((measurable_subtype_coe.comp measurable_fst).mul measurable_snd)
  have hN (k : Kv) : (∫ g, ‖B (k,g)‖ ∂μ) = ∫ g, ‖F g‖ ∂μ := by
    simpa [B] using ((measurePreserving_mul_left μ k.val).integral_comp
      (MeasurableEquiv.mulLeft k.val).measurableEmbedding (fun g : Gv => ‖F g‖))
  have hJ : Integrable B (κ.prod μ) := by
    refine (integrable_prod_iff hB.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · exact Filter.Eventually.of_forall fun k =>
        (measurePreserving_mul_left μ (k : Gv)).integrable_comp_of_integrable h
    · simp only [hN]
      exact integrable_const _
  have hAvg : (fun g => ∫ k : Kv, B (k,g) ∂κ) = sphericalZetaIntegrand v α κ s :=
    funext (integral_vectorZetaIntegrand_left v α s κ)
  refine ⟨hAvg ▸ hJ.integral_prod_right, ?_⟩
  have hFub : (∫ k : Kv, ∫ g, B (k,g) ∂μ ∂κ) = ∫ g, ∫ k : Kv, B (k,g) ∂κ ∂μ :=
    integral_integral_swap (f := fun k g => B (k,g)) hJ
  change (∫ g, sphericalZetaIntegrand v α κ s g ∂μ) = _
  rw [← hAvg, ← hFub]
  have hK (k : Kv) : (∫ g, B (k,g) ∂μ) = ∫ g, F g ∂μ := by
    simpa [B] using ((measurePreserving_mul_left μ k.val).integral_comp
      (MeasurableEquiv.mulLeft k.val).measurableEmbedding F)
  simp [hK, F]

end TruthMines.Core.NumberTheory.Automorphic.GodementJacquet
