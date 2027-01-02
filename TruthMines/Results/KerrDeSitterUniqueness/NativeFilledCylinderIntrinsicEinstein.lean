/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeBoundarylessChartRicci
public import TruthMines.Results.KerrDeSitterUniqueness.NativeFilledCylinderChartEinstein
import Mathlib.Tactic

/-! # Conditional intrinsic Einstein metric on the actual filled cylinder

The native extended chart and its raw chart differ by the genuine
continuous linear equivalence of the vector-space models. The basis
and its directional derivatives transport accordingly, without
replacing the manifold atlas. The actual native Ricci trace in that
basis equals the previously verified raw chart Ricci, including at
the filled circles. The full intrinsic Einstein equation now follows
for the genuine smooth compatible torsion-free connection under the
explicit original smooth profile and raw Einstein hypotheses.
Completeness and those hypotheses themselves are not asserted. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Bundle
open scoped ContDiff Manifold Topology BigOperators
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.StaticCircular
open TruthMines.Results.KerrDeSitterUniqueness.NativeBoundarylessChart
open TruthMines.Results.KerrDeSitterUniqueness.NativeBoundarylessConnection
namespace TruthMines.Results.KerrDeSitterUniqueness.FilledSphere

local notation "IX" => filledCylinderModel
local notation "IV" => 𝓘(ℝ,Vec4)
local notation "IE" => 𝓘(ℝ,CylinderModel)
local notation "Conn" => CovariantDerivative IX CylinderModel (TangentSpace IX : FilledCylinder→Type _)

/-- The true native vector-space basis corresponding to the original
raw (φ,τ,t,θ) coordinate vectors. -/
def cylinderNativeBasis:Module.Basis (Fin 4) ℝ CylinderModel:=
  (Pi.basisFun ℝ (Fin 4)).map cylinderRawModelEquiv.symm.toLinearEquiv

theorem cylinderNativeBasis_image(i:Fin 4):cylinderRawModelEquiv (cylinderNativeBasis i)=basisVec4 i:=by
  change cylinderRawModelEquiv (cylinderRawModelEquiv.symm (Pi.basisFun ℝ (Fin 4) i))=_
  rw [cylinderRawModelEquiv.apply_symm_apply]
  ext j
  simp [Pi.basisFun_apply,basisVec4,Pi.single_apply]

theorem cylinderRawChart_source_native (p:FilledCylinder):
    (cylinderRawChart p).source=(nativeChartAt IX p).source:=by
  rw [cylinderRawChart_source,nativeChartAt_source]

theorem cylinderRawChart_eq_native (p:FilledCylinder):
    (cylinderRawChart p:FilledCylinder→Vec4)=cylinderRawModelEquiv ∘ nativeChartAt IX p:=rfl

theorem cylinderRawChart_inverse_eq_native (p:FilledCylinder):
    ((cylinderRawChart p).symm:Vec4→FilledCylinder)=
      (nativeChartAt IX p).symm ∘ cylinderRawModelEquiv.symm:=rfl

theorem cylinderRawChart_target_native {p:FilledCylinder}{y:CylinderModel}
    (hy:y∈(nativeChartAt IX p).target):
    cylinderRawModelEquiv y∈(cylinderRawChart p).target:=by
  let c:=nativeChartAt IX p
  have hz:c.symm y∈(cylinderRawChart p).source:=by
    rw [cylinderRawChart_source_native]
    exact c.map_target hy
  have h:=(cylinderRawChart p).map_source hz
  change cylinderRawModelEquiv (c (c.symm y))∈(cylinderRawChart p).target at h
  rw [c.right_inv hy] at h
  exact h

/-- Exact tangent derivative of the raw chart inverse in the genuine
native chart basis. -/
theorem cylinderRawChart_inverse_derivative_native {p:FilledCylinder}{y:CylinderModel}
    (hy:y∈(nativeChartAt IX p).target)(i:Fin 4):
    mfderiv IV IX (cylinderRawChart p).symm (cylinderRawModelEquiv y) (basisVec4 i)=
      field IX (nativeChartAt IX p) (cylinderNativeBasis i) ((nativeChartAt IX p).symm y):=by
  let c:=nativeChartAt IX p
  let L:=cylinderRawModelEquiv
  have hc:=nativeChartAt_smooth IX p
  have hS:MDifferentiableAt IE IX c.symm y:=
    (NativeBoundarylessChart.smoothAt_symm IX hc hy).mdifferentiableAt (by simp)
  have hLsm:ContDiff ℝ ∞ (L.symm:Vec4→CylinderModel):=L.symm.contDiff
  have hL:MDifferentiableAt IV IE L.symm (L y):=
    hLsm.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hD:mfderiv IV IE L.symm (L y) (basisVec4 i)=cylinderNativeBasis i:=by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ (⇑L.symm.toContinuousLinearMap) (L y) (basisVec4 i)=_
    rw [L.symm.toContinuousLinearMap.fderiv]
    apply L.injective
    change L (L.symm (basisVec4 i))=L (cylinderNativeBasis i)
    rw [L.apply_symm_apply]
    exact (cylinderNativeBasis_image i).symm
  rw [cylinderRawChart_inverse_eq_native]
  have H:mfderiv IV IX (c.symm ∘ L.symm) (L y) (basisVec4 i)=
      mfderiv IE IX c.symm y (cylinderNativeBasis i):=by
    have hS':MDifferentiableAt IE IX c.symm (L.symm (L y)):=by simpa using hS
    rw [mfderiv_comp_apply (L y) hS' hL,hD,L.symm_apply_apply]
  rw [H]
  apply (deriv_invertible IX c hc (c.map_target hy)).injective
  rw [push_field IX c hc _ (c.map_target hy)]
  have hm:c.MDifferentiable IX IE:=
    ⟨hc.1.mdifferentiableOn (by simp),hc.2.mdifferentiableOn (by simp)⟩
  have h:=congrArg (fun A:CylinderModel→L[ℝ]CylinderModel=>A (cylinderNativeBasis i))
    (hm.comp_symm_deriv hy)
  exact h

theorem cylinderRawChartMetric_eq_native (G:PseudoRiemannianMetric IX FilledCylinder)
    {p:FilledCylinder}{y:CylinderModel}(hy:y∈(nativeChartAt IX p).target)(i j:Fin 4):
    cylinderRawChartMetric G p (cylinderRawModelEquiv y) i j=
      metricGramInChart IX cylinderNativeBasis G (nativeChartAt IX p) y i j:=by
  have he:(cylinderRawChart p).symm (cylinderRawModelEquiv y)=(nativeChartAt IX p).symm y:=by
    rw [cylinderRawChart_inverse_eq_native]
    exact congrArg (nativeChartAt IX p).symm (cylinderRawModelEquiv.symm_apply_apply y)
  unfold cylinderRawChartMetric
  rw [cylinderRawChart_inverse_derivative_native hy,cylinderRawChart_inverse_derivative_native hy,he]
  rfl

/-- The literal real linear coordinate change carries native basis
directional differentiation to the raw original partial derivative. -/
theorem cylinderRaw_directional {f:Vec4→ℝ}{y:CylinderModel}
    (hf:DifferentiableAt ℝ f (cylinderRawModelEquiv y))(i:Fin 4):
    fderiv ℝ (f ∘ cylinderRawModelEquiv) y (cylinderNativeBasis i)=
      pderiv4 i f (cylinderRawModelEquiv y):=by
  rw [(hf.hasFDerivAt.comp y cylinderRawModelEquiv.toContinuousLinearMap.hasFDerivAt).fderiv]
  change (fderiv ℝ f (cylinderRawModelEquiv y)) (cylinderRawModelEquiv (cylinderNativeBasis i))=_
  rw [cylinderNativeBasis_image]
  rfl

theorem cylinderNative_metric_partial (G:PseudoRiemannianMetric IX FilledCylinder)
    {p:FilledCylinder}{y:CylinderModel}(hy:y∈(nativeChartAt IX p).target)(i j k:Fin 4):
    Coordinate.partialAlong cylinderNativeBasis k
      (fun z=>metricGramInChart IX cylinderNativeBasis G (nativeChartAt IX p) z i j) y=
      pderiv4 k (fun z=>cylinderRawChartMetric G p z i j) (cylinderRawModelEquiv y):=by
  have he:(fun z=>metricGramInChart IX cylinderNativeBasis G (nativeChartAt IX p) z i j)=ᶠ[𝓝 y]
      ((fun z=>cylinderRawChartMetric G p z i j) ∘ cylinderRawModelEquiv):=by
    filter_upwards [(nativeChartAt IX p).open_target.mem_nhds hy] with z hz
    exact (cylinderRawChartMetric_eq_native G hz i j).symm
  unfold Coordinate.partialAlong
  rw [he.fderiv_eq]
  exact cylinderRaw_directional
    (((cylinderRawChartMetric_smooth G p i j).contDiffAt
      ((cylinderRawChart p).open_target.mem_nhds (cylinderRawChart_target_native hy))).differentiableAt
      (by simp)) k

theorem cylinderNative_christoffel_eq_raw (G:PseudoRiemannianMetric IX FilledCylinder)
    {p:FilledCylinder}{y:CylinderModel}(hy:y∈(nativeChartAt IX p).target)(k i j:Fin 4):
    Coordinate.christoffel (Coordinate.partialAlong cylinderNativeBasis)
      (metricGramInChart IX cylinderNativeBasis G (nativeChartAt IX p)) y k i j=
      christoffel4 (cylinderRawChartMetric G p) (cylinderRawModelEquiv y) k i j:=by
  have hM:metricGramInChart IX cylinderNativeBasis G (nativeChartAt IX p) y=
      cylinderRawChartMetric G p (cylinderRawModelEquiv y):=by
    ext a b
    exact (cylinderRawChartMetric_eq_native G hy a b).symm
  unfold Coordinate.christoffel christoffel4
  rw [hM]
  simp_rw [cylinderNative_metric_partial G hy]
  rfl

theorem cylinderNative_christoffel_partial (G:PseudoRiemannianMetric IX FilledCylinder)
    (hpos:∀z (u:TangentSpace IX z),u≠0→0<G.form z u u)
    {p:FilledCylinder}{y:CylinderModel}(hy:y∈(nativeChartAt IX p).target)(a k i j:Fin 4):
    Coordinate.partialAlong cylinderNativeBasis a
      (fun z=>Coordinate.christoffel (Coordinate.partialAlong cylinderNativeBasis)
        (metricGramInChart IX cylinderNativeBasis G (nativeChartAt IX p)) z k i j) y=
      pderiv4 a (fun z=>christoffel4 (cylinderRawChartMetric G p) z k i j) (cylinderRawModelEquiv y):=by
  have he:(fun z=>Coordinate.christoffel (Coordinate.partialAlong cylinderNativeBasis)
      (metricGramInChart IX cylinderNativeBasis G (nativeChartAt IX p)) z k i j)=ᶠ[𝓝 y]
      ((fun z=>christoffel4 (cylinderRawChartMetric G p) z k i j) ∘ cylinderRawModelEquiv):=by
    filter_upwards [(nativeChartAt IX p).open_target.mem_nhds hy] with z hz
    exact cylinderNative_christoffel_eq_raw G hz k i j
  change fderiv ℝ (fun z=>Coordinate.christoffel (Coordinate.partialAlong cylinderNativeBasis)
    (metricGramInChart IX cylinderNativeBasis G (nativeChartAt IX p)) z k i j) y (cylinderNativeBasis a)=_
  rw [he.fderiv_eq]
  have hd:=Coordinate.smooth_christoffel basisVec4 (cylinderRawChart p).open_target
    (cylinderRawChartMetric_smooth G p)
    (fun z hz=>(cylinderRawChartMetric_posDef G hpos hz).det_pos.ne') k i j
  exact cylinderRaw_directional
    ((hd.contDiffAt ((cylinderRawChart p).open_target.mem_nhds
      (cylinderRawChart_target_native hy))).differentiableAt (by simp)) a

theorem cylinderNative_coordinateRicci_eq_raw (G:PseudoRiemannianMetric IX FilledCylinder)
    (hpos:∀z (u:TangentSpace IX z),u≠0→0<G.form z u u)
    {p:FilledCylinder}{y:CylinderModel}(hy:y∈(nativeChartAt IX p).target)(i j:Fin 4):
    Coordinate.ricci (Coordinate.riemann (Coordinate.partialAlong cylinderNativeBasis)
      (Coordinate.christoffel (Coordinate.partialAlong cylinderNativeBasis)
        (metricGramInChart IX cylinderNativeBasis G (nativeChartAt IX p)))) y i j=
      ricci4 (cylinderRawChartMetric G p) (cylinderRawModelEquiv y) i j:=by
  unfold Coordinate.ricci Coordinate.riemann ricci4 riemann4
  simp_rw [cylinderNative_christoffel_partial G hpos hy,cylinderNative_christoffel_eq_raw G hy]
  rfl

set_option maxHeartbeats 1200000 in
/-- The native smooth Levi-Civita Ricci tensor is exactly κ times
the genuine metric, not just its coordinate matrix. -/
theorem filledCylinder_intrinsic_einstein {R:ℝ}(F:FilledStaticProfiles R)
    (G:PseudoRiemannianMetric IX FilledCylinder)
    (hG:∀z∈principalCylinderSet,G.form z=cylinderPolarForm F false z)
    (hpos:∀z (u:TangentSpace IX z),u≠0→0<G.form z u u)
    (κ:ℝ)
    (hEinstein:∀q∈principalAngleDomain,∀i j:Fin 4,
      ricci4 (staticMetric F.density F.pField F.sigmaField) q i j=
        κ*staticMetric F.density F.pField F.sigmaField q i j)
    (D:Conn)(hmet:G.Compatible D)(ht:D.torsion=0)
    (hreg:∀U:Set FilledCylinder,IsOpen U→ContMDiffCovariantDerivativeOn CylinderModel ∞ D.toFun U)
    (p:FilledCylinder):
    CurvatureOperator.ricciTensor D hreg ht p=κ • G.form p:=by
  let c:=nativeChartAt IX p
  let y:=c p
  have hc:=nativeChartAt_smooth IX p
  have hp:=nativeChartAt_mem IX p
  have hy:y∈c.target:=c.map_source hp
  obtain ⟨B,hB,_⟩:=tangentBasis_of_chart IX cylinderNativeBasis c hc hp
  have h (i j:Fin 4):CurvatureOperator.ricciTensor D hreg ht p (B j) (B i)=
      κ*G.form p (B j) (B i):=by
    rw [hB j,hB i,ricciTensor_eq_coordinateRicci IX cylinderNativeBasis G D hmet ht hreg c hc hp i j]
    rw [cylinderNative_coordinateRicci_eq_raw G hpos hy]
    rw [cylinderRawChart_einstein F G hG hpos κ hEinstein p (cylinderRawChart_target_native hy)]
    rw [cylinderRawChartMetric_eq_native G hy]
    change κ*G.form (c.symm (c p)) (field IX c (cylinderNativeBasis j) (c.symm (c p)))
      (field IX c (cylinderNativeBasis i) (c.symm (c p)))=_
    rw [c.left_inv hp]
  apply ContinuousLinearMap.coe_injective
  apply B.ext
  intro j
  apply ContinuousLinearMap.coe_injective
  apply B.ext
  intro i
  exact h i j

/-- Existence of the genuine smooth native Einstein metric and its
genuine smooth compatible torsion-free connection under the explicit
profile and raw Einstein hypotheses. -/
theorem filledCylinder_intrinsic_einstein_exists {R:ℝ}(hR:0<R)(F:FilledStaticProfiles R)
    (κ:ℝ)
    (hEinstein:∀q∈principalAngleDomain,∀i j:Fin 4,
      ricci4 (staticMetric F.density F.pField F.sigmaField) q i j=
        κ*staticMetric F.density F.pField F.sigmaField q i j):
    ∃H:Bool→OrbitPlane→ℝ,∃G:PseudoRiemannianMetric IX FilledCylinder,
      (∀z∈principalCylinderSet,G.form z=cylinderPolarForm F false z)∧
      (∀upper,∀z∈nearCylinderCap R upper,G.form z=cylinderCapForm F H upper z)∧
      (∀z (u:TangentSpace IX z),u≠0→0<G.form z u u)∧
      ∃D:Conn,∃_hmet:G.Compatible D,∃ht:D.torsion=0,
      ∃hreg:∀U:Set FilledCylinder,IsOpen U→ContMDiffCovariantDerivativeOn CylinderModel ∞ D.toFun U,
        ∀p,CurvatureOperator.ricciTensor D hreg ht p=κ • G.form p:=by
  obtain ⟨H,G,hG,hcap,hpos⟩:=filledCylinder_metric_exists hR F
  obtain ⟨D,hmet,ht,hreg⟩:=existsSmoothLeviCivita IX G
  exact ⟨H,G,hG,hcap,hpos,D,hmet,ht,hreg,
    filledCylinder_intrinsic_einstein F G hG hpos κ hEinstein D hmet ht hreg⟩

end TruthMines.Results.KerrDeSitterUniqueness.FilledSphere
