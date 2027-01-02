/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualCompleteProductTime
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.NativeGlobalProductTimeInverse
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.NativeFullSpatialProductReparam
import Mathlib.Tactic

/-! The complete spatial product coordinate of the actual native
minimum flow. The resulting map is a genuine smooth immersion on
the entire longitudinal real line; no global injectivity or
surjectivity of this spatial map is needed. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

variable {η Λ J a0 A:ℝ}{H:ActualTranslatedCylinderOpenMinimumMeridian η Λ J a0 A}
variable (N:ActualTranslatedCylinderNativeMinimumFlow H)

def ActualTranslatedCylinderNativeMinimumFlow.completeAffineInterval:Set ℝ:=
  anchoredGoodTimeSet (N.GoodSliceAt 0)

def ActualTranslatedCylinderNativeMinimumFlow.completeTimeInverse:ℝ→ℝ:=
  invFunOn N.productTimeCoordinate N.completeAffineInterval

def ActualTranslatedCylinderNativeMinimumFlow.completeLapse:ℝ→ℝ:=
  N.productTimeFactor∘N.completeTimeInverse

def ActualTranslatedCylinderNativeMinimumFlow.completeSpatialMap:OrbitPlane→OrbitPlane:=
  fun z=>N.nativeMap (z.1,N.completeTimeInverse z.2)

theorem ActualTranslatedCylinderNativeMinimumFlow.complete_time_inverse
    {δ₀:ℝ}(hΛ:0<Λ)(hJ:J≠0)(hδ₀:0<δ₀)(hδπ:δ₀<Real.pi/2)(hη:0<η)(hηπ:η≤Real.pi)(ha0:0≤a0):
    AnchoredGoodInterval (N.GoodSliceAt 0) N.completeAffineInterval∧
    MapsTo N.completeTimeInverse univ N.completeAffineInterval∧
    (∀s:ℝ,N.productTimeCoordinate (N.completeTimeInverse s)=s)∧
    (∀t∈N.completeAffineInterval,N.completeTimeInverse (N.productTimeCoordinate t)=t)∧
    ContDiff ℝ ∞ N.completeTimeInverse∧
    (∀s:ℝ,HasDerivAt N.completeTimeInverse (N.productTimeFactor (N.completeTimeInverse s))⁻¹ s)∧
    ContDiff ℝ ∞ N.completeLapse∧∀s:ℝ,0 < N.completeLapse s:=by
  obtain ⟨good,mono,onto⟩:=N.complete_product_time hΛ hJ hδ₀ hδπ hη hηπ ha0
  exact ⟨good,inverse_product_time_global good.open_set (N.good_interval_time_smooth good)
    (N.good_interval_factor_smooth good) (fun t ht=>(N.good_interval_time_derivative good ht).1)
    (fun t ht=>(N.good_interval_time_derivative good ht).2) mono onto⟩

/-- The literal physical metric on the actual good interval. Its
normal coefficient follows directly from the true optical unit
and orthogonality conditions, with the positive lapse restored. -/
theorem ActualTranslatedCylinderNativeMinimumFlow.good_interval_metric
    {I:Set ℝ}(hI:AnchoredGoodInterval (N.GoodSliceAt 0) I){z:OrbitPlane}
    (hz:z∈Ioo (0:ℝ) 1×ˢI):
    let g:=infiniteTubeMetric (H.minimum.v 2∘microscopicEuclidean) N.nativeMap
    g z 0 1=0∧g z 1 0=0∧g z 1 1=(infiniteTubeLapse (H.minimum.v 0) N.nativeMap z)^2:=by
  intro g
  let v:=H.minimum.v
  let φ:=N.nativeMap
  let a:=v 2∘microscopicEuclidean
  let u:=infiniteTubeLapse (v 0) φ
  have hs:z.1∈Icc (0:ℝ) 1:=Ioo_subset_Icc_self hz.1
  have S:=(hI.good z.2 hz.2).slice
  have up:0<u z:=S.lapse_positive z.1 hs
  have h:conformalAreaPair 1 (fun p=>a p-Real.log (v 0 (microscopicEuclidean p))) (φ z)
      (planeD 1 φ z) (planeD 1 φ z)=1:=S.unit z.1 hs
  have o:conformalAreaPair 1 (fun p=>a p-Real.log (v 0 (microscopicEuclidean p))) (φ z)
      (planeD 0 φ z) (planeD 1 φ z)=0:=S.orth z.1 hs
  have E:Real.exp (2*(a (φ z)-Real.log (u z)))=Real.exp (2*a (φ z))/(u z)^2:=by
    rw [show 2*(a (φ z)-Real.log (u z))=2*a (φ z)-2*Real.log (u z) by ring,
      Real.exp_sub,show 2*Real.log (u z)=(2:ℕ)*Real.log (u z) by norm_num,
      Real.exp_nat_mul,Real.exp_log up]
  change conformalAreaPair 1 a (φ z) (planeD 0 φ z) (planeD 1 φ z)=0∧
    conformalAreaPair 1 a (φ z) (planeD 1 φ z) (planeD 0 φ z)=0∧
    conformalAreaPair 1 a (φ z) (planeD 1 φ z) (planeD 1 φ z)=(u z)^2
  unfold conformalAreaPair at h o
  change (Real.exp (2*(a (φ z)-Real.log (u z))) • flatAreaPair 1) (planeD 1 φ z) (planeD 1 φ z)=1 at h
  change (Real.exp (2*(a (φ z)-Real.log (u z))) • flatAreaPair 1) (planeD 0 φ z) (planeD 1 φ z)=0 at o
  simp only [smul_apply,smul_eq_mul,flatAreaPair_apply,E] at h o
  simp only [conformalAreaPair,smul_apply,smul_eq_mul,flatAreaPair_apply]
  constructor
  · field_simp [up.ne'] at o
    linear_combination o
  constructor
  · field_simp [up.ne'] at o
    linear_combination o
  · field_simp [up.ne'] at h
    linear_combination h

/-- Actual smooth product on the principal meridian times the
entire real spatial coordinate, with the initial coefficients and
the exact represented fields. The derivative is genuinely
bijective at each principal point. -/
theorem ActualTranslatedCylinderNativeMinimumFlow.complete_spatial_product
    {δ₀:ℝ}(hΛ:0<Λ)(hJ:J≠0)(hδ₀:0<δ₀)(hδπ:δ₀<Real.pi/2)(hη:0<η)(hηπ:η≤Real.pi)(ha0:0≤a0):
    let v:=H.minimum.v
    let φ:=N.nativeMap
    let Φ:=N.completeSpatialMap
    let α:=fun s=>v 0 (microscopicEuclidean (φ (s,0)))
    let P:=Ioo (0:ℝ) 1×ˢ(univ:Set ℝ)
    ContDiff ℝ ∞ N.completeLapse∧(∀x:ℝ,0 < N.completeLapse x)∧
    ContDiffOn ℝ ∞ Φ P∧MapsTo Φ P ((univ:Set ℝ)×ˢIoo 0 Real.pi)∧
    ∀z∈P,
      let g:=infiniteTubeMetric (v 2∘microscopicEuclidean) φ
      let G:=infiniteTubeMetric (v 2∘microscopicEuclidean) Φ
      0 < g (z.1,0) 0 0∧G z 0 0=g (z.1,0) 0 0∧G z 0 1=0∧G z 1 0=0∧G z 1 1=(α z.1)^2∧
      v 0 (microscopicEuclidean (Φ z))=α z.1*N.completeLapse z.2∧
      translatedCylinderAxial v (microscopicEuclidean (Φ z))=translatedCylinderAxial v (microscopicEuclidean (φ (z.1,0)))∧
      translatedCylinderTwist J v (microscopicEuclidean (Φ z))=translatedCylinderTwist J v (microscopicEuclidean (φ (z.1,0)))∧
      Function.Bijective (fderiv ℝ Φ z):=by
  intro v φ Φ α P
  let I:=N.completeAffineInterval
  let E:=Ioo (0:ℝ) 1×ˢI
  let a:=v 2∘microscopicEuclidean
  let U:=v 0∘microscopicEuclidean
  let V:=translatedCylinderAxial v∘microscopicEuclidean
  let Y:=translatedCylinderTwist J v∘microscopicEuclidean
  obtain ⟨good,im,_,_,τs,τd,us,upos⟩:=N.complete_time_inverse hΛ hJ hδ₀ hδπ hη hηπ ha0
  have hφ:ContDiffOn ℝ ∞ φ E:=fun z hz=>
    ((good.good z.2 hz.2).slice.regular z.1 (Ioo_subset_Icc_self hz.1)).contDiffWithinAt
  have apos(s:ℝ)(hs:s∈Ioo 0 1):0<α s:=
    (good.good 0 good.anchor).slice.lapse_positive s (Ioo_subset_Icc_self hs)
  have hprod:∀z∈E,
      let G:=fun p i j=>conformalAreaPair 1 a (φ p) (planeD i φ p) (planeD j φ p)
      0 < G z 0 0∧G z 0 0=G (z.1,0) 0 0∧G z 0 1=0∧G z 1 0=0∧
      G z 1 1=(U (φ z))^2∧U (φ z)=α z.1*N.productTimeFactor z.2∧
      V (φ z)=V (φ (z.1,0))∧Y (φ z)=Y (φ (z.1,0)):=by
    intro z hz G
    have hs:z.1∈Icc (0:ℝ) 1:=Ioo_subset_Icc_self hz.1
    have S:=good.good z.2 hz.2
    obtain ⟨c₁,c₂,c₃⟩:=N.good_interval_metric good hz
    exact ⟨S.slice.metric_positive z.1 hs,S.anchor.metric z.1 hs,c₁,c₂,c₃,
      S.anchor.lapse z.1 hs,S.anchor.axial z.1 hs,S.anchor.twist z.1 hs⟩
  obtain ⟨Φs,Q⟩:=infinite_optical_full_spatial_reparam good.open_set good.anchor a U V Y φ hφ
    α N.productTimeFactor N.completeTimeInverse apos (fun t ht=>(N.good_interval_time_derivative good ht).2)
    τs im τd hprod
  refine ⟨us,upos,Φs,?_,?_⟩
  · intro z hz
    exact (good.good _ (im (mem_univ z.2))).slice.principal_image z.1 hz.1
  · intro z hz
    exact Q z hz

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
