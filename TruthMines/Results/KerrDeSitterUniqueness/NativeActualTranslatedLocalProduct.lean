/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualTranslatedMinimumFlow
public import TruthMines.Results.KerrDeSitterUniqueness.NativeInfiniteLapseNormalInvariants
public import TruthMines.Results.KerrDeSitterUniqueness.NativeInfiniteLapseTubeLocalProduct
import Mathlib.Tactic

/-! The genuine local product of the actual minimum flow. Its normal
invariants and mixed-Hessian equations refer to exactly the same
represented fields. The product remains local; no entire spatial
coordinate or global covering is asserted. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

variable {η Λ J a0 A:ℝ}{G:ActualTranslatedCylinderMinimumMeridian η Λ J a0 A}

/-- The actual tube data of the minimum flow, with every invariant
supplied by its true vanishing second form and normal twist. -/
theorem ActualTranslatedCylinderLocalMinimumFlow.tube_data
    (L:ActualTranslatedCylinderLocalMinimumFlow G)(hη:0<η)(ha0:0≤a0):
    InfiniteLapseTubeData (G.v 2) (G.v 0) (translatedCylinderAxial G.v) (translatedCylinderTwist J G.v)
      (nativeCornerStrip (-η) (Real.pi+η)) G.β L.φ L.δ:=by
  let v:=G.v
  let O:=nativeCornerStrip (-η) (Real.pi+η)
  let φ:=L.φ
  let P:=infiniteTubeOpen L.δ
  have hs:=G.member.1
  have hf:=G.member.2.1
  have Oo:IsOpen O:=nativeCornerStrip_open _ _
  have coordSmooth:ContDiff ℝ ∞ (fun z:E₂=>z 1):=(EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)).contDiff
  have sineSmooth:ContDiff ℝ ∞ (fun z:E₂=>Real.sin (z 1)):=coordSmooth.sin
  have Vs:ContDiffOn ℝ ∞ (translatedCylinderAxial v) O:=(hs 1).mul sineSmooth.contDiffOn
  have ref:ContDiff ℝ ∞ (referenceTwist J∘euclideanPlane):=(referenceTwist_smooth J).comp euclideanPlane.contDiff
  have Ys:ContDiffOn ℝ ∞ (translatedCylinderTwist J v) O:=
    ref.contDiffOn.add ((sineSmooth.pow 4).contDiffOn.mul (hs 3))
  have hP(z:OrbitPlane)(hz:z∈P):microscopicEuclidean (φ z)∈nativeCornerStrip 0 Real.pi:=
    (L.family.interiorImage hz).2
  have hImage:MapsTo (microscopicEuclidean∘φ) P O:=by
    intro z hz
    exact (L.signed_image ⟨Ioo_subset_Icc_self hz.1,hz.2⟩).2
  have pos(z:OrbitPlane)(hz:z∈P):
      0<v 0 (microscopicEuclidean (φ z))∧0<translatedCylinderAxial v (microscopicEuclidean (φ z)):=by
    have q:=hP z hz
    have hk:({microscopicEuclidean (φ z)}:Set E₂)⊆translatedCylinderPrincipal:=
      singleton_subset_iff.mpr (Ioo_subset_Icc_self q)
    obtain ⟨m,hm,H⟩:=hf _ isCompact_singleton hk
    have h:=H _ (mem_singleton _)
    exact ⟨hm.trans_le h.1,mul_pos (hm.trans_le h.2) (Real.sin_pos_of_pos_of_lt_pi q.1 q.2)⟩
  have vd(z:OrbitPlane)(hz:z∈P):DifferentiableAt ℝ (translatedCylinderAxial v∘microscopicEuclidean) (φ z):=
    (((Vs.contDiffAt (Oo.mem_nhds (hImage hz))).comp (φ z) microscopicEuclidean_smooth.contDiffAt)).differentiableAt (by simp)
  have yd(z:OrbitPlane)(hz:z∈P):DifferentiableAt ℝ (translatedCylinderTwist J v∘microscopicEuclidean) (φ z):=
    (((Ys.contDiffAt (Oo.mem_nhds (hImage hz))).comp (φ z) microscopicEuclidean_smooth.contDiffAt)).differentiableAt (by simp)
  have invariant(z:OrbitPlane)(hz:z∈P):=
    infiniteLapseFlow_metric_invariants_of_rigidity L.family
      (fun z hz=>(pos z hz).1) (fun z hz=>(pos z hz).2) vd yd L.rigidity hz
  have substatic:=(actualTranslatedCylinderLimitFamily_equations hη ha0 G.member).2.1
  exact {
    open_set:=Oo,sigma_smooth:=hs 2,lapse_smooth:=hs 0,axial_smooth:=Vs,twist_smooth:=Ys,
    optical:=L.family,image:=hImage,positive:=pos,substatic:=fun z hz=>substatic _ (hP z hz),
    leaf_metric:=fun z hz=>(invariant z hz).1,
    leaf_axial:=fun z hz=>(invariant z hz).2.1,
    leaf_twist:=fun z hz=>(invariant z hz).2.2.1}

/-- Actual positive factorization and true diagonal metric on the
local optical tube, with no assertion outside its admitted parameter
interval. -/
theorem ActualTranslatedCylinderLocalMinimumFlow.product_coefficients
    (L:ActualTranslatedCylinderLocalMinimumFlow G)(hη:0<η)(ha0:0≤a0)
    {z:OrbitPlane}(hz:z∈infiniteTubeOpen L.δ):
    let U:=G.v 0
    let φ:=L.φ
    let α:=infiniteTubeLapse U φ (z.1,0)
    let f:=infiniteTubeTimeFactor U φ z.2
    let H:=infiniteTubeMetric (G.v 2∘microscopicEuclidean) φ
    0<α∧0<f∧HasDerivAt (infiniteTubeTimeCoordinate U φ) f z.2∧
      infiniteTubeLapse U φ z=α*f∧
      H z 0 0=H (z.1,0) 0 0∧H z 0 1=0∧H z 1 0=0∧H z 1 1=α^2*f^2∧
      translatedCylinderAxial G.v (microscopicEuclidean (φ z))=
        translatedCylinderAxial G.v (microscopicEuclidean (φ (z.1,0)))∧
      translatedCylinderTwist J G.v (microscopicEuclidean (φ z))=
        translatedCylinderTwist J G.v (microscopicEuclidean (φ (z.1,0))):=
  (L.tube_data hη ha0).product_coefficients hz

/-- The true inverse time germ and actual locally separated
pullback metric of this particular represented minimum flow. -/
theorem ActualTranslatedCylinderLocalMinimumFlow.local_product
    (L:ActualTranslatedCylinderLocalMinimumFlow G)(hη:0<η)(ha0:0≤a0)
    {z:OrbitPlane}(hz:z∈infiniteTubeOpen L.δ):
    let U:=G.v 0
    let φ:=L.φ
    let τ:=infiniteTubeTimeCoordinate U φ
    let f:=infiniteTubeTimeFactor U φ z.2
    let w:OrbitPlane:=(z.1,τ z.2)
    ∃I:ℝ→ℝ,ContDiffAt ℝ 2 I (τ z.2)∧
      (∀ᶠ t in 𝓝 z.2,I (τ t)=t)∧(∀ᶠ t in 𝓝 (τ z.2),τ (I t)=t)∧
      HasDerivAt I f⁻¹ (τ z.2)∧φ (w.1,I w.2)=φ z∧
      (∀ᶠ p in 𝓝 w,(p.1,I p.2)∈infiniteTubeOpen L.δ∧
        InfiniteTubeProductAt (G.v 2) U (translatedCylinderAxial G.v) (translatedCylinderTwist J G.v) φ I p):=
  (L.tube_data hη ha0).local_product hz

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
