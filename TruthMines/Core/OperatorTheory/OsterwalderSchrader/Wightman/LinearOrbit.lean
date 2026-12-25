module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.AffineContinuity
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwartzIntegration.Integral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Schwartz Lie differentiation and exact orbit integration

Linear Lie differentiation is evaluation of the actual Fréchet
derivative on the prescribed linear field. The orbit integral uses
the established distributional interchange of the finite Schwartz
jets, not a derivative of a pointwise distribution representative.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory
open scoped Topology SchwartzMap Interval

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman

open TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwartzIntegration
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwartzIntegration.WeightedJet
open scoped TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwartzIntegration.WeightedJet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Lie derivative on the full Schwartz test along a real linear vector
field, using Mathlib's bilinear Schwartz construction. -/
def linearFieldTest (M : E→L[ℝ]E) : 𝓢(E,ℂ)→L[ℝ]𝓢(E,ℂ) :=
  (SchwartzMap.bilinLeftCLM (ContinuousLinearMap.id ℝ (E→L[ℝ]ℂ))
    M.hasTemperateGrowth).comp (SchwartzMap.fderivCLM ℝ E ℂ)

theorem linearFieldTest_apply (M : E→L[ℝ]E) (f : 𝓢(E,ℂ)) (x : E) :
    linearFieldTest M f x=fderiv ℝ (f:E→ℂ) x (M x) := rfl

theorem linearFieldTest_support (M : E→L[ℝ]E) (f : 𝓢(E,ℂ)) :
    tsupport (linearFieldTest M f : E→ℂ) ⊆ tsupport (f:E→ℂ) := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra hn
  exact hx (by rw [linearFieldTest_apply,fderiv_of_notMem_tsupport ℝ hn]; rfl)

theorem linearFieldTest_add (M N : E→L[ℝ]E) (f : 𝓢(E,ℂ)) :
    linearFieldTest (M+N) f=linearFieldTest M f+linearFieldTest N f := by
  ext x
  simp [linearFieldTest_apply,map_add]

theorem linearFieldTest_pull_commutes (M : E→L[ℝ]E) (A : E≃L[ℝ]E)
    (h : ∀ x,A (M x)=M (A x)) (f : 𝓢(E,ℂ)) :
    linearFieldTest M (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A f)=
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A (linearFieldTest M f) := by
  ext x
  rw [linearFieldTest_apply]
  change fderiv ℝ ((f:E→ℂ) ∘ (A:E→E)) x (M x)=linearFieldTest M f (A x)
  rw [linearFieldTest_apply]
  have hD := (f.differentiableAt (x:=A x)).hasFDerivAt.comp x A.toContinuousLinearMap.hasFDerivAt
  rw [hD.fderiv,ContinuousLinearMap.comp_apply]
  change fderiv ℝ (f:E→ℂ) (A x) (A (M x))=_
  rw [h]

private theorem continuous_orbit_pullback (A : ℝ→E≃L[ℝ]E)
    (hA : Continuous (fun t=>(A t).toContinuousLinearMap)) (f : 𝓢(E,ℂ)) :
    Continuous (fun t=>SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (A t) f) := by
  rw [continuous_iff_continuousAt]
  intro t
  let C (s : ℝ) : E≃L[ℝ] E := (A s).trans (A t).symm
  have hC : Continuous (fun s=>(C s).toContinuousLinearMap) := by
    change Continuous (fun s=>(A t).symm.toContinuousLinearMap.comp (A s).toContinuousLinearMap)
    exact continuous_const.clm_comp hA
  have hC0 : (C t).toContinuousLinearMap=ContinuousLinearMap.id ℝ E := by
    ext x
    change (A t).symm (A t x)=x
    exact (A t).symm_apply_apply x
  have hT : Tendsto (fun s=>(C s).toContinuousLinearMap) (𝓝 t)
      (𝓝 (ContinuousLinearMap.id ℝ E)) := by
    rw [←hC0]
    exact hC.continuousAt.tendsto
  have hF := linear_pullback_tendsto C hT (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (A t) f)
  apply hF.congr'
  apply Eventually.of_forall
  intro s
  ext x
  change f (A t ((A t).symm (A s x)))=f (A s x)
  rw [ContinuousLinearEquiv.apply_symm_apply]

set_option backward.isDefEq.respectTransparency false in
/-- Integrate the infinitesimal action of a differentiable linear
orbit directly inside an arbitrary tempered-distribution pairing. -/
theorem linear_orbit_pairing (T : 𝓢(E,ℂ)→L[ℂ]ℂ) (A : ℝ→E≃L[ℝ]E)
    (M : E→L[ℝ]E) (hA : Continuous (fun t=>(A t).toContinuousLinearMap))
    (h0 : ∀ x,A 0 x=x)
    (hD : ∀ t x, HasDerivAt (fun s=>A s x) (M (A t x)) t)
    (f : 𝓢(E,ℂ)) (s : ℝ) (hs : 0≤s) :
    T (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (A s) f-f)=
      ∫ t in 0..s,T (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (A t) (linearFieldTest M f)) := by
  let w (t : ℝ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (A t) (linearFieldTest M f)
  let g := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (A s) f-f
  have hC : Continuous w := continuous_orbit_pullback A hA _
  have hInt (k n : ℕ) : Integrable (fun t=>weightedJet k n (w t))
      ((volume : Measure ℝ).restrict (Ioc 0 s)) := by
    have hCj : Continuous (fun t : ℝ=>weightedJet k n (w t)) :=
      (continuous_weightedJet k n).comp hC
    refine ⟨hCj.aestronglyMeasurable, ?_⟩
    have hS : Continuous (fun t : ℝ=>SchwartzMap.seminorm ℂ k n (w t)) :=
      ((schwartz_withSeminorms ℂ E ℂ).continuous_seminorm (k,n)).comp hC
    obtain ⟨C,hBound⟩ := (isCompact_Icc.image hS).bddAbove
    refine HasFiniteIntegral.of_bounded (C:=C) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (weightedJet_norm_le_seminorm k n (w t)).trans (hBound ⟨t,Ioc_subset_Icc_self ht,rfl⟩)
  have hRep (x : E) : g x=∫ t in Ioc 0 s,w t x := by
    have hDer (t : ℝ) : HasDerivAt (fun r=>f (A r x)) (w t x) t := by
      have hd := (f.differentiableAt (x:=A t x)).hasFDerivAt.comp_hasDerivAt t (hD t x)
      change HasDerivAt (fun r=>f (A r x)) (linearFieldTest M f (A t x)) t
      rw [linearFieldTest_apply]
      exact hd
    have hAx : Continuous (fun t=>A t x) := hA.clm_apply continuous_const
    have hI : IntervalIntegrable (fun t=>w t x) volume 0 s := by
      change IntervalIntegrable (fun t=>linearFieldTest M f (A t x)) volume 0 s
      exact ((linearFieldTest M f).continuous.comp hAx).intervalIntegrable _ _
    rw [←intervalIntegral.integral_of_le hs,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>hDer t) hI]
    simp [g,SchwartzMap.compCLMOfContinuousLinearEquiv_apply,h0]
  rw [intervalIntegral.integral_of_le hs]
  exact (distribution_integrable_integral_of_jets T w hInt g hRep).2.symm

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman
