/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.WhittakerUnfolding

/-! # Genuine measurable folding on the rational mirabolic tiles -/

@[expose] public noncomputable section
set_option autoImplicit false
open Filter Topology MeasureTheory MeasureTheory.Measure Set Matrix NumberField
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Whittaker
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open TruthMines.Core.MeasureTheory.DiscreteQuotient
open TruthMines.Core.MeasureTheory.InverseCoset
open scoped Classical BigOperators NNReal ENNReal
namespace TruthMines.Core.NumberTheory.Automorphic.Global
variable {n : ℕ} {K : Type*} [Field K] [NumberField K]

/-- The same absolute rational-sum hypothesis gives the actual
product-measure integrability on the rational mirabolic domain. -/
theorem integrable_mirabolicDomain_prod_of_rational_sum
    (μ : Measure (normOneGL (n+1) K)) [μ.IsHaarMeasure]
    (F : normOneGL (n+1) K→Idele K→ℂ)
    (hFm : Measurable (Function.uncurry F))
    (hfin : (∫⁻ g in exactDomain (rationalNormOneGL (n+1) K).range,∫⁻ t,
      ∑' c : GeneralLinearGroup (Fin (n+1)) K ⧸ mirabolicSubgroup (n+1) K,
        ‖F (rationalNormOneGL (n+1) K c.out⁻¹*g) t‖ₑ
      ∂Idele.classSlice K ∂μ)<⊤) :
    Integrable (Function.uncurry F) ((μ.restrict (mirabolicDomain n K)).prod (Idele.classSlice K)) := by
  let N := n+1
  let C := GeneralLinearGroup (Fin N) K ⧸ mirabolicSubgroup N K
  have : Countable (Fin N→K) :=
    (principalEquivVec (Fin N) K).countable_iff.mpr (principalVec_countable (Fin N) K)
  have : Countable C := (mirabolicCosetEquivNonzeroRow n K).countable_iff.mpr Subtype.countable
  let Q (p : normOneGL N K×Idele K) : ℝ≥0∞ :=
    ∑' c : C,‖F (rationalNormOneGL N K c.out⁻¹*p.1) p.2‖ₑ
  have hm (c : C) : Measurable (fun p : normOneGL N K×Idele K=>
      ‖F (rationalNormOneGL N K c.out⁻¹*p.1) p.2‖ₑ) :=
    (hFm.comp ((measurable_const.mul measurable_fst).prodMk measurable_snd)).enorm
  have hQ : Measurable Q := Measurable.tsum hm
  let ν := μ.restrict (exactDomain (rationalNormOneGL N K).range)
  let σ := Idele.classSlice K
  have hEq (t : Idele K) :
      (∫⁻ g in mirabolicDomain n K,‖F g t‖ₑ ∂μ)=∫⁻ g,Q (g,t) ∂ν := by
    have hFt : Measurable (fun g : normOneGL N K=>‖F g t‖ₑ) :=
      (hFm.comp (measurable_id.prodMk measurable_const)).enorm
    rw [lintegral_mirabolicDomain_eq_tsum μ hFt]
    change _ = ∫⁻ g,∑' c : C,‖F (rationalNormOneGL N K c.out⁻¹*g) t‖ₑ ∂ν
    exact (lintegral_tsum (fun c=>((hm c).comp (measurable_id.prodMk (measurable_const (a:=t)))).aemeasurable)).symm
  refine ⟨hFm.aestronglyMeasurable,hasFiniteIntegral_iff_enorm.mpr ?_⟩
  rw [lintegral_prod_symm _ hFm.enorm.aemeasurable]
  change (∫⁻ t,∫⁻ g in mirabolicDomain n K,‖F g t‖ₑ ∂μ ∂σ)<⊤
  simp_rw [hEq]
  rw [←lintegral_prod_symm Q hQ.aemeasurable,lintegral_prod Q hQ.aemeasurable]
  exact hfin

end TruthMines.Core.NumberTheory.Automorphic.Global
end
