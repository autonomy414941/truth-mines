/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.NumberTheory.Automorphic.Global.CuspidalSpectrum.QuotientConvolution
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import TruthMines.Core.NumberTheory.Automorphic.Global.CuspidalAction

/-! The genuine norm-one right-regular integrated action agrees with the
scalar representative in the rapid smoothing theorem. -/
@[expose] public noncomputable section
set_option autoImplicit false
open Matrix Set MeasureTheory MeasureTheory.Measure NumberField Topology Filter
open scoped Classical ENNReal InnerProductSpace
open TruthMines.Core.MeasureTheory.InverseCoset
namespace TruthMines.Core.NumberTheory.Automorphic.Global
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "G" => normOneGL n K
local notation "Q" => normOneAutomorphicQuotient n K
variable (μ : Measure (normOneGL n K)) [μ.IsHaarMeasure]
local notation "ν" => normOneAutomorphicMeasure n μ

/-- Integrate the genuine strongly continuous unitary action, in the actual
Hilbert space of the norm-one rational quotient. -/
def integratedCuspTest (T : RestrictedGLTest n K) (x : normOneL2 n μ) : normOneL2 n μ :=
  ∫ h : G,T.eval h.val • normOneRightRegular μ h x ∂μ

theorem integrable_integratedCuspTest (T : RestrictedGLTest n K) (x : normOneL2 n μ) :
    Integrable (fun h : G=>T.eval h.val • normOneRightRegular μ h x) μ := by
  have hc := (T.continuous.comp continuous_subtype_val).smul (normOneRightRegular_strongContinuous μ x)
  apply hc.integrable_of_hasCompactSupport
  apply T.isCompact_normOneSupport.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ T.isCompact_normOneSupport.isClosed
  intro h hh
  by_contra hn
  exact hh (by
    change T.eval h.val • normOneRightRegular μ h x=0
    rw [T.normOneSupport_eq_zero hn,zero_smul])

private theorem integrable_test (T : RestrictedGLTest n K) :
    Integrable (fun h : G=>T.eval h.val) μ := by
  apply (T.continuous.comp continuous_subtype_val).integrable_of_hasCompactSupport
  apply T.isCompact_normOneSupport.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ T.isCompact_normOneSupport.isClosed
  intro h hh
  by_contra hn
  exact hh (T.normOneSupport_eq_zero hn)

private def jointCuspIntegrand (T : RestrictedGLTest n K) (x : normOneL2 n μ) (z : G×Q) : ℂ :=
  T.eval z.1.val * x (z.1⁻¹ • z.2)

private theorem integrable_jointCuspIntegrand (T : RestrictedGLTest n K) (x : normOneL2 n μ) :
    Integrable (jointCuspIntegrand μ T x) (μ.prod ν) := by
  have hx := (Lp.memLp x).integrable (by norm_num)
  have hc : Continuous (fun z : G×Q=>z.1⁻¹ • z.2) := continuous_fst.inv.smul continuous_snd
  have hM : StronglyMeasurable (jointCuspIntegrand μ T x) :=
    (T.continuous.comp (continuous_subtype_val.comp continuous_fst)).stronglyMeasurable.mul
      ((Lp.stronglyMeasurable x).comp_measurable hc.measurable)
  have hsec (h : G) : Integrable (fun q=>jointCuspIntegrand μ T x (h,q)) ν := by
    have hi := (measurePreserving_smul h⁻¹ ν).integrable_comp_of_integrable hx
    simpa only [jointCuspIntegrand,Function.comp_def] using hi.const_mul (T.eval h.val)
  apply (integrable_prod_iff hM.aestronglyMeasurable).mpr
  refine ⟨Eventually.of_forall hsec,?_⟩
  have he (h : G) : (∫ q,‖jointCuspIntegrand μ T x (h,q)‖ ∂ν)=
      ‖T.eval h.val‖ * ∫ q,‖x q‖ ∂ν := by
    simp_rw [jointCuspIntegrand,norm_mul,integral_const_mul]
    have hm := (measurePreserving_smul h⁻¹ ν).integral_comp
      (measurableEmbedding_const_smul _) (fun q=>‖x q‖)
    exact congrArg (‖T.eval h.val‖ * ·) hm
  simp_rw [he]
  exact (integrable_test μ T).norm.mul_const _

set_option maxHeartbeats 1000000 in
/-- The actual Hilbert-space Bochner convolution has the scalar integral
as a representative. This holds for every norm-one Petersson L² class. -/
theorem integratedCuspTest_ae (T : RestrictedGLTest n K) (x : normOneL2 n μ) :
    integratedCuspTest μ T x =ᵐ[ν] quotientConvolution μ T x := by
  let F := jointCuspIntegrand μ T x
  have hF := integrable_jointCuspIntegrand μ T x
  have hL : Integrable (quotientConvolution μ T x) ν := hF.integral_prod_right
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _
    ((Lp.memLp (integratedCuspTest μ T x)).integrable (by norm_num)) hL
  intro S hS _
  let y := indicatorConstLp 2 hS (measure_ne_top ν S) (1:ℂ)
  let L := innerSL ℂ y
  have hfun (z : normOneL2 n μ) : L z=∫ q in S,z q ∂ν := by
    change ⟪y,z⟫_ℂ=_
    rw [L2.inner_indicatorConstLp_eq_setIntegral_inner]
    simp [RCLike.inner_apply]
  have hI := integrable_integratedCuspTest μ T x
  have hFS : Integrable F (μ.prod ((ν).restrict S)) :=
    hF.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  calc
    _ = L (integratedCuspTest μ T x) := (hfun _).symm
    _ = ∫ h,L (T.eval h.val • normOneRightRegular μ h x) ∂μ :=
      (L.integral_comp_comm hI).symm
    _ = ∫ h,∫ q in S,F (h,q) ∂ν ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with h
      rw [hfun]
      apply integral_congr_ae
      have he := (Lp.coeFn_smul (T.eval h.val) (normOneRightRegular μ h x)).trans
        ((normOneRightRegular_ae μ h x).mono (fun q hq=>congrArg (T.eval h.val • ·) hq))
      filter_upwards [ae_restrict_of_ae he] with q hq
      exact hq
    _ = ∫ q in S,∫ h,F (h,q) ∂μ ∂ν :=
      integral_integral_swap (f:=fun h q=>F (h,q)) hFS
    _ = _ := rfl

/-- Compact test convolution preserves the genuine closed cusp space. -/
theorem integratedCuspTest_mem_cuspHilbert (T : RestrictedGLTest n K)
    (x : normOneL2 n μ) (hx : x∈cuspHilbert μ) :
    integratedCuspTest μ T x∈cuspHilbert μ := by
  let S := cuspHilbert μ
  let P := S.toSubmodule.starProjection
  change integratedCuspTest μ T x∈S.toSubmodule
  apply (S.toSubmodule.starProjection_eq_self_iff).mp
  change P (∫ h : G,T.eval h.val • normOneRightRegular μ h x ∂μ)=_
  rw [←P.integral_comp_comm (integrable_integratedCuspTest μ T x)]
  apply integral_congr_ae
  filter_upwards [] with h
  exact (S.toSubmodule.starProjection_eq_self_iff).mpr
    (S.toSubmodule.smul_mem _ (cuspidalHilbert_stable μ h hx))


end TruthMines.Core.NumberTheory.Automorphic.Global
end
