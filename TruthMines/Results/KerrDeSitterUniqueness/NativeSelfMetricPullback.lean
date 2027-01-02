/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.Lorentzian.Hypersurface.InducedMetric
public import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Tactic

/-! # Genuine positive metric pullback and path length isometry

The actual pullback via the tangent differential of a smooth map
from a self-model manifold is smooth, using genuine pushed chart
fields and bundled metric evaluation. An invertible differential
preserves nondegeneracy and positivity of the pullback. The true
path length and intrinsic extended distance compare by the actual
chain rule and genuine approximating C1 paths. -/

@[expose] public noncomputable section
open Set Filter Metric Bundle MeasureTheory Manifold
open scoped ContDiff Manifold Topology ENNReal
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.KerrDeSitterUniqueness.NativeSelfModel
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1000000

variable {E F H M N:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] {J:ModelWithCorners ℝ F H}
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N]
local notation "I" => 𝓘(ℝ,E)

def selfMetricPullbackForm (G:PseudoRiemannianMetric J N)(f:M→N)(p:M):
    TangentSpace I p→L[ℝ]TangentSpace I p→L[ℝ]ℝ:=
  (G.form (f p)).bilinearComp (mfderiv I J f p) (mfderiv I J f p)

/-- Smoothness is tested in actual coordinate fields; the differential
of the smooth map pushes these fields into the original tangent
bundle. The smooth bundled metric is then evaluated on them. -/
theorem selfMetricPullbackForm_smooth
    (G:PseudoRiemannianMetric J N)(f:M→N)(hf:ContMDiff I J ∞ f):
    ContMDiff I (ModelWithCorners.prod I 𝓘(ℝ,E→L[ℝ]E→L[ℝ]ℝ)) ∞
      (fun p=>TotalSpace.mk' (E→L[ℝ]E→L[ℝ]ℝ)
        (E:=fun q:M=>TangentSpace I q→L[ℝ]TangentSpace I q→L[ℝ]ℝ) p (selfMetricPullbackForm G f p)):=by
  apply AtlasChart.bilinearSection_smooth_of_fields
  intro c hc p hp u v
  have hfp:=hf.contMDiffAt (x:=p)
  have pushed(w:E):ContMDiffAt I J.tangent ∞
      (fun q=>TotalSpace.mk' F (f q) (mfderiv I J f q (AtlasChart.field c w q))) p:=by
    have hm:ContMDiffAt (ModelWithCorners.tangent I) J.tangent ∞ (tangentMap I J f)
        ⟨p,AtlasChart.field c w p⟩:=hfp.contMDiffAt_tangentMap (by simp)
    exact hm.comp p (AtlasChart.field_smooth c hc w hp)
  have hfG:ContMDiffAt I (J.prod 𝓘(ℝ,F→L[ℝ]F→L[ℝ]ℝ)) ∞
      (fun q=>TotalSpace.mk' (F→L[ℝ]F→L[ℝ]ℝ)
        (E:=fun x:N=>TangentSpace J x→L[ℝ]TangentSpace J x→L[ℝ]ℝ) (f q) (G.form (f q))) p:=
    (G.smooth_form (f p)).comp p hfp
  have hpair:ContMDiffAt I (J.prod 𝓘(ℝ,ℝ)) ∞ (fun q=>TotalSpace.mk' ℝ
      (E:=Bundle.Trivial N ℝ) (f q)
      (selfMetricPullbackForm G f q (AtlasChart.field c u q) (AtlasChart.field c v q))) p:=
    hfG.clm_bundle_apply₂ (F₃:=ℝ) (E₃:=Bundle.Trivial N ℝ) (pushed u) (pushed v)
  have H:=(Bundle.contMDiffAt_totalSpace.mp hpair).2
  simpa only [Trivial.fiberBundle_trivializationAt',Trivial.trivialization_apply] using H

/-- The actual smooth pullback metric uses the actual manifold
differential; its nondegeneracy follows by tangent invertibility. -/
def selfMetricPullback (G:PseudoRiemannianMetric J N)(f:M→N)
    (hf:ContMDiff I J ∞ f)(hdf:∀p,(mfderiv I J f p).IsInvertible):PseudoRiemannianMetric I M where
  form:=selfMetricPullbackForm G f
  smooth_form:=selfMetricPullbackForm_smooth G f hf
  symmetric p v w:=G.symmetric (f p) _ _
  nondegenerate p:=by
    intro u v he
    apply (hdf p).injective
    apply G.eq_of_form_eq
    intro w
    obtain ⟨z,rfl⟩:=(hdf p).surjective w
    exact congrArg (fun l:TangentSpace I p→L[ℝ]ℝ=>l z) he

theorem selfMetricPullback_apply (G:PseudoRiemannianMetric J N)(f:M→N)
    (hf:ContMDiff I J ∞ f)(hdf:∀p,(mfderiv I J f p).IsInvertible)
    (p:M)(u v:TangentSpace I p):
    (selfMetricPullback G f hf hdf).form p u v=
      G.form (f p) (mfderiv I J f p u) (mfderiv I J f p v):=rfl

theorem selfMetricPullback_positive (G:PseudoRiemannianMetric J N)(f:M→N)
    (hf:ContMDiff I J ∞ f)(hdf:∀p,(mfderiv I J f p).IsInvertible)
    (hG:∀p:N,∀v:TangentSpace J p,v≠0→0<G.form p v v):
    ∀p:M,∀u:TangentSpace I p,u≠0→0<(selfMetricPullback G f hf hdf).form p u u:=by
  intro p u hu
  exact hG (f p) _ (fun hz=>hu ((hdf p).injective (hz.trans (map_zero _).symm)))

end TruthMines.Results.KerrDeSitterUniqueness.NativeSelfModel

namespace TruthMines.Results.KerrDeSitterUniqueness.NativeMetricLength
variable {E F H K M N:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace K]
  {I:ModelWithCorners ℝ E H} {J:ModelWithCorners ℝ F K}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N]
  [RiemannianBundle (fun p:M=>TangentSpace I p)]
  [RiemannianBundle (fun p:N=>TangentSpace J p)]

/-- An actual smooth metric-preserving map preserves real-parameter
C1 path length, using the true pullback tangent differential and the
norms of the actual Riemannian tangent bundles. -/
theorem metricIsometry_pathELength
    (g:PseudoRiemannianMetric I M)(G:PseudoRiemannianMetric J N)
    (f:M→N)(hf:ContMDiff I J ∞ f)
    (hg:∀p:M,∀v:TangentSpace I p,‖v‖^2=g.form p v v)
    (hG:∀p:N,∀v:TangentSpace J p,‖v‖^2=G.form p v v)
    (hmetric:∀p:M,∀v:TangentSpace I p,g.form p v v=
      G.form (f p) (mfderiv I J f p v) (mfderiv I J f p v))
    {a b:ℝ}(γ:ℝ→M)(hγ:ContMDiffOn 𝓘(ℝ,ℝ) I 1 γ (Icc a b)):
    pathELength J (f∘γ) a b=pathELength I γ a b:=by
  rw [pathELength_eq_lintegral_mfderiv_Ioo,pathELength_eq_lintegral_mfderiv_Ioo]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro t ht
  have dγ:MDifferentiableAt 𝓘(ℝ,ℝ) I γ t:=
    (hγ.contMDiffAt (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt (by simp)
  change ‖mfderiv 𝓘(ℝ,ℝ) J (f∘γ) t 1‖ₑ=‖mfderiv 𝓘(ℝ,ℝ) I γ t 1‖ₑ
  rw [mfderiv_comp_apply t ((hf (γ t)).mdifferentiableAt (by simp)) dγ]
  let v:=mfderiv 𝓘(ℝ,ℝ) I γ t 1
  let w:=mfderiv I J f (γ t) v
  have e:‖w‖^2=‖v‖^2:=(hG (f (γ t)) w).trans ((hmetric (γ t) v).symm.trans (hg (γ t) v).symm)
  have en:‖w‖=‖v‖:=by nlinarith only [e,norm_nonneg v,norm_nonneg w]
  change ‖w‖ₑ=‖v‖ₑ
  rw [←ofReal_norm,←ofReal_norm,en]

/-- A smooth metric-preserving map is nonexpanding in the genuine
intrinsic extended distance, by genuine arbitrarily short C1 paths. -/
theorem metricIsometry_riemannianEDist_le
    (g:PseudoRiemannianMetric I M)(G:PseudoRiemannianMetric J N)
    (f:M→N)(hf:ContMDiff I J ∞ f)
    (hg:∀p:M,∀v:TangentSpace I p,‖v‖^2=g.form p v v)
    (hG:∀p:N,∀v:TangentSpace J p,‖v‖^2=G.form p v v)
    (hmetric:∀p:M,∀v:TangentSpace I p,g.form p v v=
      G.form (f p) (mfderiv I J f p v) (mfderiv I J f p v))
    (x y:M):riemannianEDist J (f x) (f y)≤riemannianEDist I x y:=by
  by_contra! h
  obtain ⟨γ,h0,h1,hγ,hLen⟩:=exists_lt_of_riemannianEDist_lt h
  have hc:ContMDiffOn 𝓘(ℝ,ℝ) J 1 (f∘γ) (Icc 0 1):=
    (hf.of_le (by simp)).comp_contMDiffOn hγ
  have hL:riemannianEDist J (f x) (f y)≤pathELength J (f∘γ) 0 1:=
    riemannianEDist_le_pathELength hc (congrArg f h0) (congrArg f h1) (by norm_num)
  rw [metricIsometry_pathELength g G f hf hg hG hmetric γ hγ] at hL
  exact (not_lt_of_ge hL) hLen

end TruthMines.Results.KerrDeSitterUniqueness.NativeMetricLength
