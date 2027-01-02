/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerMatchedEdgeMeasure
import Mathlib.Tactic

/-! # The actual smooth, superharmonic matched edge potentials

Translate the genuine normalized corner fields to the chosen boundary
point. The reflected scalar laws include the regular edge itself.
The actual regular field has its usual flat Dirichlet density. -/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory Filter Function
open scoped Topology ContDiff Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

theorem cornerMatchedEdgePull_smoothAt (upper:Bool)(t:ℝ){f:OrbitPlane→ℝ}{z:E₂}
    (hf:ContDiffAt ℝ ∞ f (cornerMatchedEdgeEquiv upper t z)):
    ContDiffAt ℝ ∞ (cornerMatchedEdgePull upper t f) z:=by
  rw [cornerMatchedEdgePull_eq]
  exact (cornerNormalizedPull_smoothAt 1 t hf).comp z (horizonAffine_smooth 0 (cornerNormalOffset upper) false).contDiffAt

theorem cornerMatchedEdgePull_laplacian (upper:Bool)(t:ℝ){f:OrbitPlane→ℝ}{z:E₂}
    (hf:ContDiffAt ℝ ∞ f (cornerMatchedEdgeEquiv upper t z)):
    Δ (cornerMatchedEdgePull upper t f) z=conformalLaplacian 1 f (cornerMatchedEdgeEquiv upper t z):=by
  have hf':ContDiffAt ℝ ∞ f (cornerShiftEquiv t (horizonAffine 0 (cornerNormalOffset upper) false z)):=hf
  rw [cornerMatchedEdgePull_eq,horizonAffine_laplacian _ _ _ (cornerNormalizedPull_smoothAt 1 t hf'),
    cornerNormalizedPull_laplacian 1 t hf',div_one]
  rfl

theorem cornerMatchedEdgePull_gradSq (upper:Bool)(t:ℝ){f:OrbitPlane→ℝ}{z:E₂}
    (hf:DifferentiableAt ℝ f (cornerMatchedEdgeEquiv upper t z)):
    gradSq (cornerMatchedEdgePull upper t f) z=conformalDot 1 f f (cornerMatchedEdgeEquiv upper t z):=by
  let w:=horizonAffine 0 (cornerNormalOffset upper) false z
  have hf':DifferentiableAt ℝ f (cornerShiftEquiv t w):=hf
  have hp:DifferentiableAt ℝ (cornerNormalizedPull 1 t f) w:=by
    have he:DifferentiableAt ℝ f (euclideanPlane (horizonAffine t 0 false w)):=hf'
    have hs:DifferentiableAt ℝ (f∘euclideanPlane) (horizonAffine t 0 false w):=
      he.comp _ euclideanPlane.differentiableAt
    let g:E₂→ℝ:=(f∘euclideanPlane)∘horizonAffine t 0 false
    have hd:DifferentiableAt ℝ g w:=hs.comp w ((horizonAffine_smooth t 0 false).differentiable (by simp) w)
    have eq:cornerNormalizedPull 1 t f=g:=by
      funext v
      change f (cornerShiftEquiv t v)/1=f (cornerShiftEquiv t v)
      simp
    rw [eq]
    exact hd
  rw [cornerMatchedEdgePull_eq,horizonAffine_gradSq _ _ _ hp,cornerNormalizedPull_gradSq 1 t hf',one_pow,div_one]
  rfl

def nativeCornerMatchedEdgeQ (S:Space)(T:GlobalTwist S)(left north upper:Bool)(r0 B t:ℝ):E₂→ℝ:=
  fun z=>cornerMatchedEdgePull upper t (cornerRetainedOrbitW S T left north upper r0 B) z-
    nativeCornerRetainedReference S T left north r0 t

def nativeCornerMatchedEdgeP (S:Space)(T:GlobalTwist S)(left north upper:Bool)(r0 t:ℝ):E₂→ℝ:=
  fun z=>cornerMatchedEdgePull upper t (cornerRetainedOrbitA S T left north upper r0) z-
    nativeCornerRetainedReference S T left north r0 t/2

def nativeCornerMatchedEdgeSigma (S:Space)(T:GlobalTwist S)(left north upper:Bool)(r0 t:ℝ):E₂→ℝ:=
  cornerMatchedEdgePull upper t
    (logCornerMatchedSigma S left north r0 (nativeCornerRetainedReference S T left north r0 t))

theorem cornerMatchedEdge_coords {R t:ℝ}(hsmall:R≤Real.pi/16)(ht:2≤t){z:E₂}(hz:z∈closedBall 0 R)
    (upper:Bool):
    0≤(cornerMatchedEdgeEquiv upper t z).1 ∧
    (if upper then (cornerMatchedEdgeEquiv upper t z).2∈Ioo 0 Real.pi
      else (cornerMatchedEdgeEquiv upper t z).2∈Ioo (-(Real.pi/2)) (Real.pi/2)):=by
  have hnorm:‖z‖≤R:=by simpa [mem_closedBall,dist_zero_right] using hz
  have h0:=abs_le.mp ((microscopic_coordinate_abs_le z 0).trans hnorm)
  have h1:=abs_le.mp ((microscopic_coordinate_abs_le z 1).trans hnorm)
  rw [cornerMatchedEdgeEquiv_apply]
  constructor
  · dsimp
    linarith [Real.pi_lt_four]
  · cases upper <;> simp [cornerNormalOffset] <;> constructor <;> linarith [Real.pi_pos]

theorem nativeCornerMatchedEdge_fields (S:Space)(T:GlobalTwist S)(left north upper:Bool)
    {r0 B R t:ℝ}(hr:0<r0)(hrx:r0<S.μ*Real.pi)(hry:r0<Real.pi)(hB:0≤B)
    (hb:∀p∈relativeAxisCollar north r0,|nativeAxisNormalizedTwist S T north p|≤B)
    (hsmall:R≤Real.pi/16)(ht:2≤t){z:E₂}(hz:z∈closedBall 0 R):
    let p:=nativeCornerMatchedEdgeP S T left north upper r0 t
    let q:=nativeCornerMatchedEdgeQ S T left north upper r0 B t
    let A:=cornerRetainedOrbitA S T left north upper r0
    ContDiffAt ℝ ∞ p z∧ContDiffAt ℝ ∞ q z∧Δ q z≤0∧
      gradSq p z=conformalDot 1 A A (cornerMatchedEdgeEquiv upper t z):=by
  let p:=nativeCornerMatchedEdgeP S T left north upper r0 t
  let q:=nativeCornerMatchedEdgeQ S T left north upper r0 B t
  let A:=cornerRetainedOrbitA S T left north upper r0
  let W:=cornerRetainedOrbitW S T left north upper r0 B
  let x:=cornerMatchedEdgeEquiv upper t z
  let m:=nativeCornerRetainedReference S T left north r0 t
  have hx:=cornerMatchedEdge_coords hsmall ht hz upper
  have hA:ContDiffAt ℝ ∞ A x:=by
    cases upper
    · exact logCornerA_reflected_smoothAt S T left north hr hrx hry hx.1 hx.2
    · exact logCornerP_reflected_smoothAt S T left north hr hrx hry hx.1 hx.2
  have hW:ContDiffAt ℝ ∞ W x:=by
    cases upper
    · exact logCornerW_reflected_smoothAt S T left north hr hrx hry _ hx.1 hx.2
    · exact logCornerw_reflected_smoothAt S T left north hr hrx hry hx.1 hx.2
  have hL:conformalLaplacian 1 W x≤0:=by
    cases upper
    · exact logCornerW_reflected_superharmonic S T left north hr hrx hry hB hb hx.1 hx.2
    · exact logCornerw_reflected_superharmonic S T left north hr hrx hry hx.1 hx.2
  have hAp:=cornerMatchedEdgePull_smoothAt upper t hA
  have hWp:=cornerMatchedEdgePull_smoothAt upper t hW
  refine ⟨hAp.sub contDiffAt_const,hWp.sub contDiffAt_const,?_,?_⟩
  · change Laplacian.laplacian (cornerMatchedEdgePull upper t W - (fun _ : E₂=>m)) z≤0
    rw [(hWp.of_le (by simp)).laplacian_sub (contDiffAt_const (c:=m)),InnerProductSpace.laplacian_const,Pi.zero_apply,sub_zero,
      cornerMatchedEdgePull_laplacian upper t hW]
    exact hL
  · change gradSq (fun w=>cornerMatchedEdgePull upper t A w-m/2) z=conformalDot 1 A A x
    rw [←cornerMatchedEdgePull_gradSq upper t (hA.differentiableAt (by simp))]
    unfold gradSq
    apply Finset.sum_congr rfl
    intro i _
    rw [partialDeriv_sub (hAp.differentiableAt (by simp)) (differentiableAt_const (m/2)),partialDeriv_const,sub_zero]

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
