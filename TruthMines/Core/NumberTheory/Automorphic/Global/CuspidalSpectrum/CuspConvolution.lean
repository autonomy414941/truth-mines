/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.NumberTheory.Automorphic.Global.CuspidalSpectrum.GLKernelBound
public import TruthMines.Core.NumberTheory.Automorphic.Global.Reduction.Covolume

@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix Set MeasureTheory MeasureTheory.Measure NumberField Topology Filter
open scoped Classical BigOperators ENNReal
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Global
open TruthMines.Core.NumberTheory.Automorphic.PatternUnipotent
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open TruthMines.Core.LinearAlgebra.GeneralLinear
namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "G" => AdelicGL n K
local notation "G₁" => normOneGL n K

def RestrictedGLTest.normOneSupport (T : RestrictedGLTest n K) : Set G₁ :=
  (Subtype.val : G₁→G) ⁻¹' tsupport T.eval

theorem RestrictedGLTest.isCompact_normOneSupport (T : RestrictedGLTest n K) :
    IsCompact T.normOneSupport :=
  (isClosed_normOneGL (K:=K) n).isClosedEmbedding_subtypeVal.isCompact_preimage T.hasCompactSupport

theorem RestrictedGLTest.normOneSupport_eq_zero (T : RestrictedGLTest n K) {g : G₁}
    (hg : g∉T.normOneSupport) : T.eval g.val=0 :=
  by_contra fun h=>hg (subset_tsupport _ h)

theorem RestrictedGLTest.hasCompactSupport_normOne_smul (T : RestrictedGLTest n K)
    {E : Type*} [Zero E] [SMulWithZero ℂ E] (f : G₁→E) :
    HasCompactSupport (fun h : G₁=>T.eval h.val • f h) := by
  apply T.isCompact_normOneSupport.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ T.isCompact_normOneSupport.isClosed
  intro h hh
  by_contra hn
  exact hh (by change T.eval h.val • f h=0;rw [T.normOneSupport_eq_zero hn,zero_smul])

/-- Actual right convolution on the norm-one adelic group, retaining the
whole adelic domain for the continuous cuspidal representative. -/
def cuspConvolution (μ : Measure G₁) (T : RestrictedGLTest n K) (φ : G→ℂ) (g : G) : ℂ :=
  ∫ h : G₁,T.eval h.val * φ (g*h.val) ∂μ

theorem integrable_cuspConvolution (μ : Measure G₁) [μ.IsHaarMeasure]
    (T : RestrictedGLTest n K) {φ : G→ℂ} (hφ : Continuous φ) (g : G) :
    Integrable (fun h : G₁=>T.eval h.val*φ (g*h.val)) μ := by
  have hc : Continuous (fun h : G₁=>T.eval h.val*φ (g*h.val)) :=
    (T.continuous.comp continuous_subtype_val).mul (hφ.comp (continuous_const.mul continuous_subtype_val))
  have hs : HasCompactSupport (fun h : G₁=>T.eval h.val*φ (g*h.val)) := by
    simpa only [smul_eq_mul] using T.hasCompactSupport_normOne_smul (fun h=>φ (g*h.val))
  exact hc.integrable_of_hasCompactSupport hs

theorem cuspConvolution_eq_restrict (μ : Measure G₁)
    (T : RestrictedGLTest n K) (φ : G→ℂ) (g : G) :
    cuspConvolution μ T φ g = ∫ h in T.normOneSupport,T.eval h.val*φ (g*h.val) ∂μ := by
  rw [cuspConvolution,←integral_indicator T.isCompact_normOneSupport.measurableSet]
  apply integral_congr_ae
  filter_upwards [] with h
  by_cases hh : h∈T.normOneSupport
  · rw [indicator_of_mem hh]
  · rw [indicator_of_notMem hh,T.normOneSupport_eq_zero hh,zero_mul]

theorem continuous_cuspConvolution (μ : Measure G₁) [μ.IsHaarMeasure]
    (T : RestrictedGLTest n K) {φ : G→ℂ} (hφ : Continuous φ) :
    Continuous (cuspConvolution μ T φ) := by
  rw [continuous_iff_continuousAt]
  intro g
  let C := T.normOneSupport
  let ν := μ.restrict C
  have hC := T.isCompact_normOneSupport
  let : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ];exact hC.measure_lt_top⟩
  obtain ⟨D,hD,hDg⟩ := exists_compact_mem_nhds g
  let F (z : G×G₁) := T.eval z.2.val * φ (z.1*z.2.val)
  have hF : Continuous F := (T.continuous.comp (continuous_subtype_val.comp continuous_snd)).mul
    (hφ.comp (continuous_fst.mul (continuous_subtype_val.comp continuous_snd)))
  obtain ⟨M,hM⟩ := (hD.prod hC).exists_bound_of_continuousOn hF.continuousOn
  have he : cuspConvolution μ T φ=fun g=>∫ h in T.normOneSupport,T.eval h.val*φ (g*h.val) ∂μ :=
    funext (cuspConvolution_eq_restrict μ T φ)
  rw [he]
  change ContinuousAt (fun g=>∫ h,F (g,h) ∂ν) g
  apply continuousAt_of_dominated (bound:=fun _=>M)
  · exact Eventually.of_forall fun a=>(hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [hDg] with a ha
    filter_upwards [ae_restrict_mem hC.measurableSet] with h hh
    exact hM (a,h) ⟨ha,hh⟩
  · exact integrable_const _
  · exact Eventually.of_forall fun h=>(hF.comp (continuous_id.prodMk continuous_const)).continuousAt

theorem cuspConvolution_cuspidal (μ : Measure G₁) [μ.IsHaarMeasure]
    (T : RestrictedGLTest n K) {φ : G→ℂ} (hφ : IsCuspidalAutomorphicFunction φ) :
    IsCuspidalAutomorphicFunction (cuspConvolution μ T φ) := by
  have hc := continuous_cuspConvolution μ T hφ.continuous
  have hleft : IsLeftRationalGLInvariant (cuspConvolution μ T φ) := by
    intro γ g
    unfold cuspConvolution
    apply integral_congr_ae
    filter_upwards [] with h
    rw [mul_assoc,hφ.left_invariant]
  apply (isCuspidalAutomorphicFunction_iff_maximalConstantTerms_eq_zero hc hleft).mpr
  intro p hp1 hpn g
  let pat := maximalParabolicPattern n p
  let V := pat.grp (Adele K)
  let D := fundamentalDomain pat K
  let C := T.normOneSupport
  let ν := (adelicHaar pat K).restrict D
  let νH := μ.restrict C
  let F (z : V×G₁) := T.eval z.2.val*φ (z.1.val*g*z.2.val)
  have hF : Continuous F := (T.continuous.comp (continuous_subtype_val.comp continuous_snd)).mul
    (hφ.continuous.comp (((continuous_subtype_val.comp continuous_fst).mul continuous_const).mul
      (continuous_subtype_val.comp continuous_snd)))
  obtain ⟨S,hS,hDs⟩ := fundamentalDomain_subset_compact (K:=K) pat
  have hC := T.isCompact_normOneSupport
  let : IsFiniteMeasure νH := ⟨by rw [Measure.restrict_apply_univ];exact hC.measure_lt_top⟩
  have hi : Integrable F (ν.prod νH) := by
    rw [show ν.prod νH=((adelicHaar pat K).prod μ).restrict (D×ˢC) from Measure.prod_restrict D C]
    exact (hF.continuousOn.integrableOn_compact (hS.prod hC)).mono_set (prod_mono hDs Subset.rfl)
  change (∫ v in D,cuspConvolution μ T φ (v.val*g) ∂adelicHaar pat K)=0
  simp_rw [cuspConvolution_eq_restrict]
  change (∫ v,∫ h,F (v,h) ∂νH ∂ν)=0
  rw [←integral_prod F hi,integral_prod_symm F hi]
  have hinner (h : G₁) : (∫ v,F (v,h) ∂ν)=0 := by
    have he (v : V) : F (v,h)=T.eval h.val*φ (v.val*(g*h.val)) := by simp [F,mul_assoc]
    simp_rw [he,integral_const_mul]
    change T.eval h.val*constantTerm pat φ (g*h.val)=0
    rw [hφ.maximalConstantTerm_eq_zero hp1 hpn,mul_zero]
  have he : (fun h : G₁=>∫ v,F (v,h) ∂ν)=(fun _=>0) := funext hinner
  rw [he]
  exact integral_zero _ _

/-- Left change of variables converts the genuine right convolution to the
usual periodized kernel integral on the norm-one group. -/
theorem cuspConvolution_kernel (μ : Measure G₁) [μ.IsHaarMeasure]
    (T : RestrictedGLTest n K) (φ : G→ℂ) (g : G₁) :
    cuspConvolution μ T φ g.val=∫ h : G₁,T.eval (g.val⁻¹*h.val)*φ h.val ∂μ := by
  let F (h : G₁) := T.eval (g.val⁻¹*h.val)*φ h.val
  have h := integral_mul_left_eq_self (μ:=μ) F g
  simpa [F,cuspConvolution,mul_assoc] using h

end TruthMines.Core.NumberTheory.Automorphic.Global

end
end
