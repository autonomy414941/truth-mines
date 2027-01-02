/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeFilledCylinderSelfModel
public import TruthMines.Results.KerrDeSitterUniqueness.NativeSelfMetricPullback
public import TruthMines.Results.KerrDeSitterUniqueness.NativePositiveRiemannianBundle
import Mathlib.Tactic

/-! # Actual metric and distance transfer to the self-model filled cylinder

The original genuine metric is pulled back under the proved identity
diffeomorphism from the self-model atlas. This provides a genuine
smooth positive metric. The original norm squares are required to
be those of the original metric; no original metric completeness or
bundle adapter is asserted. Actual path lengths and intrinsic
extended metrics are equal on the same points, hence completeness
of the original metric transfers exactly. -/

@[expose] public noncomputable section
open Set Filter Metric Bundle MeasureTheory Manifold
open scoped ContDiff Manifold Topology ENNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.KerrDeSitterUniqueness.NativeSelfModel
open TruthMines.Results.KerrDeSitterUniqueness.NativeMetricLength
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalRiemannian
namespace TruthMines.Results.KerrDeSitterUniqueness.FilledSphere
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1000000

local notation "IX" => filledCylinderModel
local notation "IE" => 𝓘(ℝ,CylinderSelfModel)
local instance : ChartedSpace CylinderSelfModel FilledCylinder:=filledCylinderSelfChartedSpace
local instance : IsManifold IE ∞ FilledCylinder:=filledCylinderSelf_isManifold

theorem filledCylinder_self_to_native_smooth:
    ContMDiff IE IX ∞ (id:FilledCylinder→FilledCylinder):=
  self_identity_backward (M:=FilledCylinder) IX cylinderSelfModelEquiv

theorem filledCylinder_native_to_self_smooth:
    ContMDiff IX IE ∞ (id:FilledCylinder→FilledCylinder):=
  self_identity_forward (M:=FilledCylinder) IX cylinderSelfModelEquiv

theorem filledCylinder_self_to_native_invertible (p:FilledCylinder):
    (mfderiv IE IX (id:FilledCylinder→FilledCylinder) p).IsInvertible:=by
  rw [filledCylinderSelf_symm_mfderiv]
  exact ⟨cylinderSelfModelEquiv.symm,rfl⟩

/-- The genuine original metric pulled back by the actual inverse
identity diffeomorphism of the two distinct atlas models. -/
def filledCylinderSelfMetric (G:PseudoRiemannianMetric IX FilledCylinder):
    PseudoRiemannianMetric IE FilledCylinder:=
  selfMetricPullback G id filledCylinder_self_to_native_smooth filledCylinder_self_to_native_invertible

theorem filledCylinderSelfMetric_pullback (G:PseudoRiemannianMetric IX FilledCylinder)
    (p:FilledCylinder)(u v:TangentSpace IE p):
    (filledCylinderSelfMetric G).form p u v=
      G.form p (mfderiv IE IX (id:FilledCylinder→FilledCylinder) p u)
        (mfderiv IE IX (id:FilledCylinder→FilledCylinder) p v):=rfl

theorem filledCylinderSelfMetric_apply (G:PseudoRiemannianMetric IX FilledCylinder)
    (p:FilledCylinder)(u v:TangentSpace IE p):
    (filledCylinderSelfMetric G).form p u v=
      G.form p (cylinderSelfModelEquiv.symm u) (cylinderSelfModelEquiv.symm v):=by
  rw [filledCylinderSelfMetric_pullback,filledCylinderSelf_symm_mfderiv]
  rfl

theorem filledCylinderSelfMetric_native_pair (G:PseudoRiemannianMetric IX FilledCylinder)
    (p:FilledCylinder)(u v:TangentSpace IX p):
    G.form p u v=(filledCylinderSelfMetric G).form p
      (mfderiv IX IE (id:FilledCylinder→FilledCylinder) p u)
      (mfderiv IX IE (id:FilledCylinder→FilledCylinder) p v):=by
  rw [filledCylinderSelfMetric_apply,filledCylinderSelf_mfderiv]
  change _=G.form p (cylinderSelfModelEquiv.symm (cylinderSelfModelEquiv u))
    (cylinderSelfModelEquiv.symm (cylinderSelfModelEquiv v))
  rw [cylinderSelfModelEquiv.symm_apply_apply,cylinderSelfModelEquiv.symm_apply_apply]

theorem filledCylinderSelfMetric_positive (G:PseudoRiemannianMetric IX FilledCylinder)
    (hG:∀p:FilledCylinder,∀v:TangentSpace IX p,v≠0→0<G.form p v v):
    ∀p:FilledCylinder,∀v:TangentSpace IE p,v≠0→0<(filledCylinderSelfMetric G).form p v v:=
  selfMetricPullback_positive G id filledCylinder_self_to_native_smooth filledCylinder_self_to_native_invertible hG

section Length
variable [RiemannianBundle (fun p:FilledCylinder=>TangentSpace IX p)]

/-- The actual original and actual self-model path lengths are equal
for the very same curve of filled points. -/
theorem filledCylinderSelf_pathELength_eq
    (G:PseudoRiemannianMetric IX FilledCylinder)
    (hG:∀p:FilledCylinder,∀v:TangentSpace IX p,v≠0→0<G.form p v v)
    (hnorm:∀p:FilledCylinder,∀v:TangentSpace IX p,‖v‖^2=G.form p v v)
    {a b:ℝ}(γ:ℝ→FilledCylinder)(hγ:ContMDiffOn 𝓘(ℝ,ℝ) IX 1 γ (Icc a b)):
    letI:RiemannianBundle (fun p:FilledCylinder=>TangentSpace IE p):=
      positiveRiemannianBundle (filledCylinderSelfMetric G) (filledCylinderSelfMetric_positive G hG)
    pathELength IE γ a b=pathELength IX γ a b:=by
  let _:RiemannianBundle (fun p:FilledCylinder=>TangentSpace IE p):=
    positiveRiemannianBundle (filledCylinderSelfMetric G) (filledCylinderSelfMetric_positive G hG)
  exact metricIsometry_pathELength G (filledCylinderSelfMetric G) id
    filledCylinder_native_to_self_smooth hnorm
    (positiveRiemannian_norm_sq (filledCylinderSelfMetric G) (filledCylinderSelfMetric_positive G hG))
    (fun p v=>filledCylinderSelfMetric_native_pair G p v v) γ hγ

/-- The genuine intrinsic extended metric of the self-model pullback
is identical to the intrinsic extended metric of the original
positive metric on the same filled points. -/
theorem filledCylinderSelf_riemannianEDist_eq
    (G:PseudoRiemannianMetric IX FilledCylinder)
    (hG:∀p:FilledCylinder,∀v:TangentSpace IX p,v≠0→0<G.form p v v)
    (hnorm:∀p:FilledCylinder,∀v:TangentSpace IX p,‖v‖^2=G.form p v v)
    (x y:FilledCylinder):
    letI:RiemannianBundle (fun p:FilledCylinder=>TangentSpace IE p):=
      positiveRiemannianBundle (filledCylinderSelfMetric G) (filledCylinderSelfMetric_positive G hG)
    riemannianEDist IE x y=riemannianEDist IX x y:=by
  let g:=filledCylinderSelfMetric G
  let hgp:=filledCylinderSelfMetric_positive G hG
  let _:RiemannianBundle (fun p:FilledCylinder=>TangentSpace IE p):=positiveRiemannianBundle g hgp
  have hns:=positiveRiemannian_norm_sq g hgp
  apply le_antisymm
  · exact metricIsometry_riemannianEDist_le G g id filledCylinder_native_to_self_smooth
      hnorm hns (fun p v=>filledCylinderSelfMetric_native_pair G p v v) x y
  · exact metricIsometry_riemannianEDist_le g G id filledCylinder_self_to_native_smooth
      hns hnorm (fun p v=>filledCylinderSelfMetric_pullback G p v v) x y

variable [IsContinuousRiemannianBundle CylinderModel (fun p:FilledCylinder=>TangentSpace IX p)]

/-- Equality of the actual extended metric structures, not just
topological equivalence. Both were constructed from their true
Riemannian bundles and actual path-length distance. -/
theorem filledCylinderSelf_emetric_eq
    (G:PseudoRiemannianMetric IX FilledCylinder)
    (hG:∀p:FilledCylinder,∀v:TangentSpace IX p,v≠0→0<G.form p v v)
    (hnorm:∀p:FilledCylinder,∀v:TangentSpace IX p,‖v‖^2=G.form p v v):
    positiveRiemannianEMetric (filledCylinderSelfMetric G) (filledCylinderSelfMetric_positive G hG)=
      EMetricSpace.ofRiemannianMetric IX FilledCylinder:=by
  apply EMetricSpace.ext
  apply EDist.ext
  funext x y
  exact filledCylinderSelf_riemannianEDist_eq G hG hnorm x y

/-- Completeness of the original actual Riemannian metric transfers
to the genuine positive Euclidean self-model metric. No completeness
of either metric has been postulated as part of the recharting. -/
theorem filledCylinderSelf_complete_of_native
    (G:PseudoRiemannianMetric IX FilledCylinder)
    (hG:∀p:FilledCylinder,∀v:TangentSpace IX p,v≠0→0<G.form p v v)
    (hnorm:∀p:FilledCylinder,∀v:TangentSpace IX p,‖v‖^2=G.form p v v)
    (hc:letI:EMetricSpace FilledCylinder:=EMetricSpace.ofRiemannianMetric IX FilledCylinder;
      CompleteSpace FilledCylinder):
    letI:EMetricSpace FilledCylinder:=
      positiveRiemannianEMetric (filledCylinderSelfMetric G) (filledCylinderSelfMetric_positive G hG)
    CompleteSpace FilledCylinder:=by
  let C:=fun e:EMetricSpace FilledCylinder=>letI:=e; CompleteSpace FilledCylinder
  change C (positiveRiemannianEMetric (filledCylinderSelfMetric G) (filledCylinderSelfMetric_positive G hG))
  rw [filledCylinderSelf_emetric_eq G hG hnorm]
  exact hc

end Length
end TruthMines.Results.KerrDeSitterUniqueness.FilledSphere
