/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeFilledCylinderSelfMetric
public import TruthMines.Results.KerrDeSitterUniqueness.NativeBoundarylessSmoothMetricConnection
public import TruthMines.Results.KerrDeSitterUniqueness.NativeMetricIsometryCurvature
public import TruthMines.Results.KerrDeSitterUniqueness.NativePositiveBonnetMyers
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic

/-! # Conditional intrinsic Bonnet--Myers contradiction on the filled cylinder

The genuine identity diffeomorphism transfers the actual native
metric and complete distance to the Euclidean self model. The
native smooth Levi-Civita connection of the self metric exists;
the real Ricci tensor transfers by the verified metric-isometry
naturality. Positive Ricci then gives genuine Bonnet--Myers
compactness, contradicting the actual time projection of the
unbounded cylinder. Every original geometric assumption is explicit. -/

@[expose] public noncomputable section
open Set Filter Metric Bundle Manifold
open scoped ContDiff Manifold Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Results.KerrDeSitterUniqueness.NativeBoundarylessConnection
open TruthMines.Results.KerrDeSitterUniqueness.MetricIsometry
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalRiemannian
namespace TruthMines.Results.KerrDeSitterUniqueness.FilledSphere
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1000000

local notation "IX" => filledCylinderModel
local notation "IE" => 𝓘(ℝ,CylinderSelfModel)
local notation "Conn" => CovariantDerivative IX CylinderModel (TangentSpace IX : FilledCylinder→Type _)
local notation "SelfConn" => CovariantDerivative IE CylinderSelfModel (TangentSpace IE : FilledCylinder→Type _)
local instance : ChartedSpace CylinderSelfModel FilledCylinder:=filledCylinderSelfChartedSpace
local instance : IsManifold IE ∞ FilledCylinder:=filledCylinderSelf_isManifold

/-- The actual filled three-sphere is connected: it is the genuine
unit sphere of real dimension-four Hilbert space. -/
theorem filledS3_connectedSpace : ConnectedSpace FilledS3:=by
  apply isConnected_iff_connectedSpace.mp
  have hr:1<Module.rank ℝ SphereAmbient:=by
    rw [←Module.finrank_eq_rank,show Module.finrank ℝ SphereAmbient=4 from Fact.out]
    norm_num
  exact isConnected_sphere hr (0:SphereAmbient) zero_le_one

theorem filledCylinder_connectedSpace : ConnectedSpace FilledCylinder:=by
  let _:ConnectedSpace FilledS3:=filledS3_connectedSpace
  infer_instance

/-- The genuine filled cylinder is not compact, by its actual
surjective continuous projection onto the unbounded real line. -/
theorem filledCylinder_not_compact : ¬CompactSpace FilledCylinder:=by
  intro h
  let _:CompactSpace FilledCylinder:=h
  let _:ConnectedSpace FilledS3:=filledS3_connectedSpace
  let z:FilledS3:=Classical.choice (inferInstance:Nonempty FilledS3)
  have e:(Prod.fst:FilledCylinder→ℝ) '' univ=univ:=by
    apply eq_univ_of_forall
    intro t
    exact ⟨(t,z),mem_univ _,rfl⟩
  have hi: IsCompact ((Prod.fst:FilledCylinder→ℝ) '' univ):=
    isCompact_univ.image continuous_fst
  rw [e] at hi
  exact (not_compactSpace_iff.mpr (inferInstance:NoncompactSpace ℝ)) ⟨hi⟩

/-- The actual native Ricci lower bound transfers to the genuine
self-model Levi-Civita connection. No compatibility of an
unrelated connection is assumed in the new atlas. -/
theorem filledCylinderSelf_ricci_lower
    (G:PseudoRiemannianMetric IX FilledCylinder)
    (D:Conn)(hm:G.Compatible D)(htor:D.torsion=0)
    (hreg:∀U:Set FilledCylinder,IsOpen U→ContMDiffCovariantDerivativeOn CylinderModel ∞ D.toFun U)
    {κ:ℝ}(hRic:∀p:FilledCylinder,∀v:TangentSpace IX p,κ*G.form p v v≤
      ricciTensor D hreg htor p v v):
    ∃D':SelfConn,(filledCylinderSelfMetric G).Compatible D'∧
      ∃ht':D'.torsion=0,
      ∃hs':∀U:Set FilledCylinder,IsOpen U→
          ContMDiffCovariantDerivativeOn CylinderSelfModel ∞ D'.toFun U,
      ∀p:FilledCylinder,∀v:TangentSpace IE p,
        κ*(filledCylinderSelfMetric G).form p v v≤ricciTensor D' hs' ht' p v v:=by
  let g:=filledCylinderSelfMetric G
  obtain ⟨D',hm',ht',hs'⟩:=existsSmoothLeviCivita IE g
  refine ⟨D',hm',ht',hs',?_⟩
  have hdim:Module.finrank ℝ CylinderSelfModel=Module.finrank ℝ CylinderModel:=
    cylinderSelfModelEquiv.symm.toLinearEquiv.finrank_eq
  intro p v
  have e:=ricciTensor_of_metric_isometry g G (id:FilledCylinder→FilledCylinder)
    hdim (filledCylinderSelfMetric_pullback G) filledCylinder_self_to_native_smooth
    D' D hm' ht' hm htor hs' hreg p v v
  rw [←e,filledCylinderSelfMetric_pullback]
  exact hRic p _

section NativeCompleteness
variable [RiemannianBundle (fun p:FilledCylinder=>TangentSpace IX p)]
  [IsContinuousRiemannianBundle CylinderModel (fun p:FilledCylinder=>TangentSpace IX p)]

/-- Literal transfer of the actual complete uniformity, with both
UniformSpace arguments explicitly pinned to their EMetricSpace,
rather than relying on instance synthesis of the product uniformity. -/
theorem filledCylinderSelf_complete_of_native_explicit
    (G:PseudoRiemannianMetric IX FilledCylinder)
    (hG:∀p:FilledCylinder,∀v:TangentSpace IX p,v≠0→0<G.form p v v)
    (hnorm:∀p:FilledCylinder,∀v:TangentSpace IX p,‖v‖^2=G.form p v v)
    (hc:@CompleteSpace FilledCylinder (EMetricSpace.ofRiemannianMetric IX FilledCylinder).toUniformSpace):
    @CompleteSpace FilledCylinder
      (positiveRiemannianEMetric (filledCylinderSelfMetric G) (filledCylinderSelfMetric_positive G hG)).toUniformSpace:=by
  let C:=fun e:EMetricSpace FilledCylinder=>@CompleteSpace FilledCylinder e.toUniformSpace
  change C (positiveRiemannianEMetric (filledCylinderSelfMetric G) (filledCylinderSelfMetric_positive G hG))
  rw [filledCylinderSelf_emetric_eq G hG hnorm]
  exact hc

/-- An actual smooth positive native metric on the full filled cylinder
cannot be intrinsically complete and have Ricci bounded below by a
strictly positive constant times the metric. Its genuine smooth
compatible torsion-free connection and actual native norm-square
matching are explicit original hypotheses. -/
theorem filledCylinder_complete_positiveRicci_impossible
    (G:PseudoRiemannianMetric IX FilledCylinder)
    (hG:∀p:FilledCylinder,∀v:TangentSpace IX p,v≠0→0<G.form p v v)
    (hnorm:∀p:FilledCylinder,∀v:TangentSpace IX p,‖v‖^2=G.form p v v)
    (hc:@CompleteSpace FilledCylinder (EMetricSpace.ofRiemannianMetric IX FilledCylinder).toUniformSpace)
    (D:Conn)(hm:G.Compatible D)(htor:D.torsion=0)
    (hreg:∀U:Set FilledCylinder,IsOpen U→ContMDiffCovariantDerivativeOn CylinderModel ∞ D.toFun U)
    {κ:ℝ}(hκ:0<κ)
    (hRic:∀p:FilledCylinder,∀v:TangentSpace IX p,κ*G.form p v v≤
      ricciTensor D hreg htor p v v):False:=by
  let _:ConnectedSpace FilledCylinder:=filledCylinder_connectedSpace
  let g:=filledCylinderSelfMetric G
  let hgp:=filledCylinderSelfMetric_positive G hG
  obtain ⟨D',hm',ht',hs',hRic'⟩:=filledCylinderSelf_ricci_lower G D hm htor hreg hRic
  have hc':@CompleteSpace FilledCylinder (positiveRiemannianEMetric g hgp).toUniformSpace:=
    filledCylinderSelf_complete_of_native_explicit G hG hnorm hc
  have hn:2≤Module.finrank ℝ CylinderSelfModel:=by simp [CylinderSelfModel]
  have hcompact:=positive_bonnetMyers_compact g hgp D' hm' ht' hs' hc' hn hκ hRic'
  exact filledCylinder_not_compact hcompact

end NativeCompleteness
end TruthMines.Results.KerrDeSitterUniqueness.FilledSphere
