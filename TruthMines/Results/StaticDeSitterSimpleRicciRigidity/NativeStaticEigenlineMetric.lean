/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticEigenlineSmoothProjection
public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticConformalSmooth
import Mathlib.Tactic.Ring

/-! # Pullback metric of the genuine unit eigenline cover

In the inherited half-space atlas, the projection has precisely the
identity coordinate matrix. Thus the coefficients of the cover metric
are those of the original metric on the corresponding base chart. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle FiberBundle
open scoped ContDiff Manifold Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity.StaticEigenlineCover
variable {M : Type*} [TopologicalSpace M] [ChartedSpace HalfSpace3 M] [IsManifold I3 ∞ M]
variable (S : CompactOrientedStaticDeSitterTriple M) (hgap : HasSimpleLeastRicciSpectrum S)
local notation "C" => StaticEigenlineCover S hgap
local notation "P" => proj S hgap
local notation "DP" => mfderiv I3 I3 (proj S hgap)

theorem coverChart_deriv (z q : C) (hq : q∈(coverChart S hgap z).source) :
    mfderiv I3 𝓘(ℝ,Euc3) ((coverChart S hgap z).extend I3) q =
    (mfderiv I3 𝓘(ℝ,Euc3) ((chartAt HalfSpace3 (P z)).extend I3) (P q)) ∘L DP q := by
  let a := chartAt HalfSpace3 (P z)
  let b := coverChart S hgap z
  have ha1 : a∈IsManifold.maximalAtlas I3 1 M := IsManifold.chart_mem_maximalAtlas _
  have hq' : P q∈a.source := coverChart_proj_mem_source S hgap z q hq
  have heq : b.extend I3 =ᶠ[𝓝 q] (a.extend I3) ∘ P :=
    Filter.Eventually.of_forall (fun y=>congrArg I3 (coverChart_apply S hgap z y))
  change mfderiv I3 𝓘(ℝ,Euc3) (b.extend I3) q=_
  rw [heq.mfderiv_eq,mfderiv_comp q (a.mdifferentiableAt_extend ha1 hq')
    ((proj_smooth S hgap q).mdifferentiableAt (by simp))]
  rfl

theorem coverChartField_push (z q : C) (hq : q∈(coverChart S hgap z).source) (v : Euc3) :
    DP q (staticChartField (coverChart S hgap z) v q) =
      staticChartField (chartAt HalfSpace3 (P z)) v (P q) := by
  let a := chartAt HalfSpace3 (P z)
  let b := coverChart S hgap z
  have ha : a∈IsManifold.maximalAtlas I3 ∞ M := IsManifold.chart_mem_maximalAtlas _
  have hb : b∈IsManifold.maximalAtlas I3 ∞ C := IsManifold.chart_mem_maximalAtlas z
  have hq' : P q∈a.source := coverChart_proj_mem_source S hgap z q hq
  apply (chartCoordEquiv ha hq').injective
  change (mfderiv I3 𝓘(ℝ,Euc3) (a.extend I3) (P q))
    (DP q (staticChartField b v q)) =
    mfderiv I3 𝓘(ℝ,Euc3) (a.extend I3) (P q) (staticChartField a v (P q))
  rw [staticChartField_push a ha v hq']
  change ((mfderiv I3 𝓘(ℝ,Euc3) (a.extend I3) (P q)) ∘L DP q)
    (staticChartField b v q) = v
  rw [←coverChart_deriv S hgap z q hq]
  exact staticChartField_push b hb v hq

private theorem preferred_triv_symmL (N : Type*) [TopologicalSpace N]
    [ChartedSpace HalfSpace3 N] [IsManifold I3 ∞ N] (p q : N)
    (hq : q∈(chartAt HalfSpace3 p).source) (v : Euc3) :
    (trivializationAt Euc3 (TangentSpace I3) p).symmL ℝ q v =
      staticChartField (chartAt HalfSpace3 p) v q := by
  let B := trivializationAt Euc3 (TangentSpace I3) p
  let e := chartAt HalfSpace3 p
  have he : e∈IsManifold.maximalAtlas I3 ∞ N := IsManifold.chart_mem_maximalAtlas p
  have hb : q∈B.baseSet := hq
  have he' : B.continuousLinearMapAt ℝ q =
      mfderiv I3 𝓘(ℝ,Euc3) (e.extend I3) q :=
    TangentBundle.continuousLinearMapAt_trivializationAt hq
  apply (chartCoordEquiv he hq).injective
  change mfderiv I3 𝓘(ℝ,Euc3) (e.extend I3) q (B.symmL ℝ q v) =
      mfderiv I3 𝓘(ℝ,Euc3) (e.extend I3) q (staticChartField e v q)
  rw [staticChartField_push e he v hq,←he']
  rw [←Trivialization.coe_continuousLinearEquivAt_eq' (R := ℝ) B hb,
    ←Trivialization.symm_continuousLinearEquivAt_eq' (R := ℝ) B hb]
  exact (B.continuousLinearEquivAt ℝ q hb).apply_symm_apply v

def pullbackForm (g : PseudoRiemannianMetric I3 M) (q : C) :
    TangentSpace I3 q →L[ℝ] TangentSpace I3 q →L[ℝ] ℝ :=
  (g.form (P q)).bilinearComp (DP q) (DP q)

theorem pullbackForm_smooth (g : PseudoRiemannianMetric I3 M) :
    ContMDiff I3 (I3.prod 𝓘(ℝ,Euc3 →L[ℝ] Euc3 →L[ℝ] ℝ)) ∞
      (fun q : C=>TotalSpace.mk' (Euc3 →L[ℝ] Euc3 →L[ℝ] ℝ)
        (E := fun y : C=>TangentSpace I3 y →L[ℝ] TangentSpace I3 y →L[ℝ] ℝ)
        q (pullbackForm S hgap g q)) := by
  intro z
  rw [Bundle.contMDiffAt_section]
  have hC := (Bundle.contMDiffAt_section (P z)).mp (g.smooth_form (P z))
  apply (hC.comp z (proj_smooth S hgap z)).congr_of_eventuallyEq
  filter_upwards [(coverChart S hgap z).open_source.mem_nhds
    (coverChart_mem_source S hgap z)] with q hq
  have hq' := coverChart_proj_mem_source S hgap z q hq
  ext u v
  change (ContinuousLinearMap.inCoordinates Euc3 (TangentSpace I3)
    (Euc3 →L[ℝ] ℝ) (fun y : C=>TangentSpace I3 y →L[ℝ] ℝ)
      z q z q (pullbackForm S hgap g q)) u v =
    (ContinuousLinearMap.inCoordinates Euc3 (TangentSpace I3)
      (Euc3 →L[ℝ] ℝ) (fun y : M=>TangentSpace I3 y →L[ℝ] ℝ)
      (P z) (P q) (P z) (P q) (g.form (P q))) u v
  rw [inCoordinates_apply_eq₂ (show q∈(trivializationAt Euc3 (TangentSpace I3) z).baseSet from hq)
    hq (show q∈(trivializationAt ℝ (fun _ : C=>ℝ) z).baseSet from trivial),
    inCoordinates_apply_eq₂ (show P q∈(trivializationAt Euc3 (TangentSpace I3) (P z)).baseSet from hq')
    hq' (show P q∈(trivializationAt ℝ (fun _ : M=>ℝ) (P z)).baseSet from trivial)]
  simp only [Trivial.fiberBundle_trivializationAt',Trivial.linearMapAt_trivialization,
    LinearMap.id_coe,id_eq]
  let t := trivializationAt Euc3 (TangentSpace I3) z
  let a := trivializationAt Euc3 (TangentSpace I3) (P z)
  change pullbackForm S hgap g q (t.symm q u) (t.symm q v) =
    g.form (P q) (a.symm (P q) u) (a.symm (P q) v)
  rw [←Trivialization.symmL_apply (R := ℝ) t hq,
    ←Trivialization.symmL_apply (R := ℝ) t hq,
    ←Trivialization.symmL_apply (R := ℝ) a hq',
    ←Trivialization.symmL_apply (R := ℝ) a hq',
    preferred_triv_symmL C z q hq u,preferred_triv_symmL C z q hq v,
    preferred_triv_symmL M (P z) (P q) hq' u,preferred_triv_symmL M (P z) (P q) hq' v]
  simp only [pullbackForm,ContinuousLinearMap.bilinearComp_apply]
  exact congrArg₂ (fun x y=>g.form (P q) x y) (coverChartField_push S hgap z q hq u) (coverChartField_push S hgap z q hq v)

/-- Actual smooth metric pulled back by the genuine covering projection. -/
def pullbackMetric (g : PseudoRiemannianMetric I3 M) : PseudoRiemannianMetric I3 C where
  form := pullbackForm S hgap g
  smooth_form := pullbackForm_smooth S hgap g
  symmetric := fun q u v=>g.symmetric (P q) (DP q u) (DP q v)
  nondegenerate := by
    intro q u v huv
    apply (proj_deriv_bijective S hgap q).1
    apply g.eq_of_form_eq
    intro w
    obtain ⟨w',rfl⟩ := (proj_deriv_bijective S hgap q).2 w
    exact congrArg (fun L : TangentSpace I3 q →L[ℝ] ℝ=>L w') huv

theorem pullbackMetric_pair (g : PseudoRiemannianMetric I3 M) (q : C) (u v : TangentSpace I3 q) :
    (pullbackMetric S hgap g).form q u v = g.form (P q) (DP q u) (DP q v) := rfl

theorem pullbackMetric_riemannian (g : PseudoRiemannianMetric I3 M)
    (hg : ManifoldDivergence.IsRiemannian (m := 2) g) :
    ∀ (q : C) (v : TangentSpace I3 q), v≠0→0<(pullbackMetric S hgap g).form q v v := by
  intro q v hv
  rw [pullbackMetric_pair]
  exact hg (P q) (DP q v) (fun h=>hv ((proj_deriv_bijective S hgap q).1 (h.trans (map_zero _).symm)))

def conformalMetric : PseudoRiemannianMetric I3 C :=
  pullbackMetric S hgap (staticConformalMetric S hgap)

def conformalLine (q : C) : TangentSpace I3 q :=
  (staticWeylScale S hgap (P q))⁻¹ • tautological S hgap q

theorem conformalLine_smooth : ContMDiff I3 I3.tangent ∞ (T% (conformalLine S hgap)) := by
  have hr := (staticWeylScale_smooth S hgap).comp (proj_smooth S hgap)
  exact (hr.inv₀ (fun q=>(staticWeylScale_pos S hgap (P q)).ne')).smul_section (tautological_smooth S hgap)

theorem conformalLine_unit (q : C) : (conformalMetric S hgap).form q
    (conformalLine S hgap q) (conformalLine S hgap q)=1 := by
  change (pullbackMetric S hgap (staticConformalMetric S hgap)).form q _ _=1
  rw [pullbackMetric_pair,staticConformalMetric_pair]
  simp only [conformalLine,map_smul,tautological_push,smul_apply,smul_eq_mul,unit]
  field_simp [(staticWeylScale_pos S hgap (P q)).ne']

end TruthMines.Results.StaticDeSitterSimpleRicciRigidity.StaticEigenlineCover
