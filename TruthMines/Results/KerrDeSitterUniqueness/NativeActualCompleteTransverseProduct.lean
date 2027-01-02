/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualCompleteSpatialProduct
public import TruthMines.Results.KerrDeSitterUniqueness.NativeTransverseSplitCoordinate
import all TruthMines.Results.KerrDeSitterUniqueness.NativeTranslatedTransverseArea
import Mathlib.Tactic

/-! The actual complete immersed product in the meridian's
normalized area coordinate. The longitudinal lapse is the genuine
entire positive function of the original native flow. The
coordinate map is nonsingular at each principal point. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

variable {η Λ J a0 A:ℝ}{H:ActualTranslatedCylinderOpenMinimumMeridian η Λ J a0 A}

/-- The genuine area-coordinate pullback on the whole open
transverse interval times the real spatial line. -/
theorem ActualTranslatedCylinderNativeMinimumFlow.complete_transverse_product
    (N:ActualTranslatedCylinderNativeMinimumFlow H)
    {δ₀:ℝ}(hΛ:0<Λ)(hJ:J≠0)(hδ₀:0<δ₀)(hδπ:δ₀<Real.pi/2)(hη:0<η)(hηπ:η≤Real.pi)(ha0:0≤a0):
    ContDiff ℝ ∞ N.completeLapse∧(∀x:ℝ,0<N.completeLapse x)∧
    H.minimum.TransverseSplitChartData univ N.completeSpatialMap N.completeLapse:=by
  let M:=H.minimum
  let v:=M.v
  let φ:=N.nativeMap
  let Φ:=N.completeSpatialMap
  let u:=N.completeLapse
  let P:=Ioo (0:ℝ) 1×ˢ(univ:Set ℝ)
  let a:=v 2∘microscopicEuclidean
  let G:=infiniteTubeMetric a Φ
  let g:=infiniteTubeMetric a φ
  obtain ⟨us,upos,Φs,image,data⟩:=N.complete_spatial_product hΛ hJ hδ₀ hδπ hη hηπ ha0
  have ini(s:ℝ)(hs:s∈Icc 0 1):
      φ (s,0)=M.β s∧planeD 0 φ (s,0)=deriv M.β s:=by
    change N.nativeMap (s,0)=H.minimum.β s∧planeD 0 N.nativeMap (s,0)=deriv H.minimum.β s
    rw [show N.nativeMap=N.local_flow.φ from N.same_map.symm]
    exact N.local_flow.family.initial s hs
  have g0(s:ℝ)(hs:s∈Icc 0 1):g (s,0) 0 0=(M.meridianSpatialSpeed s)^2:=by
    have E:=ini s hs
    unfold g infiniteTubeMetric
    rw [E.1,E.2,M.meridianSpatialSpeed_sq]
    simp [conformalAreaPair,flatAreaPair_apply,a,ActualTranslatedCylinderMinimumMeridian.meridianSigma,ActualTranslatedCylinderMinimumMeridian.meridianProfile,v]
    ring
  have metric(z:OrbitPlane)(hz:z∈P):
      G z 0 0=(M.meridianSpatialSpeed z.1)^2∧G z 0 1=0∧G z 1 0=0∧
      G z 1 1=(M.meridianProfile 0 z.1)^2:=by
    have hs:=Ioo_subset_Icc_self hz.1
    obtain ⟨_,d00,d01,d10,d11,_⟩:=data z hz
    change G z 0 0=g (z.1,0) 0 0 at d00
    change G z 1 1=(v 0 (microscopicEuclidean (φ (z.1,0))))^2 at d11
    rw [(ini z.1 hs).1] at d11
    exact ⟨d00.trans (g0 z.1 hs),d01,d10,d11⟩
  refine ⟨us,upos,?_⟩
  apply M.transverse_split_chart hΛ hJ hδ₀ hδπ hη hηπ ha0 isOpen_univ Φ u Φs image
  · intro z hz
    exact (data z hz).2.2.2.2.2.2.2.2
  · exact metric
  · exact fun x _=>upos x
  · intro z hz
    have E: v 0 (microscopicEuclidean (Φ z))=
        v 0 (microscopicEuclidean (φ (z.1,0)))*u z.2:=(data z hz).2.2.2.2.2.1
    rw [(ini z.1 (Ioo_subset_Icc_self hz.1)).1] at E
    exact E
  · intro z hz
    have E:translatedCylinderAxial v (microscopicEuclidean (Φ z))=
        translatedCylinderAxial v (microscopicEuclidean (φ (z.1,0))):=(data z hz).2.2.2.2.2.2.1
    rw [(ini z.1 (Ioo_subset_Icc_self hz.1)).1] at E
    exact E
  · intro z hz
    have E:translatedCylinderTwist J v (microscopicEuclidean (Φ z))=
        translatedCylinderTwist J v (microscopicEuclidean (φ (z.1,0))):=(data z hz).2.2.2.2.2.2.2.1
    rw [(ini z.1 (Ioo_subset_Icc_self hz.1)).1] at E
    exact E

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
