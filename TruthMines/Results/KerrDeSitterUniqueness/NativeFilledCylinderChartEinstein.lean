/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeFilledCylinderRawChart
public import TruthMines.Core.Geometry.Lorentzian.CoordinateCurvaturePullback
import Mathlib.Tactic

/-! # Conditional coordinate Einstein equation on the actual filled charts

The chart transition is the composition of the genuine real-angle
parametrization and an actual extended chart of the filled cylinder.
The native metric gives the exact matrix pullback by the chain rule.
The existing coordinate Ricci transformation then carries the raw
Einstein equation to the principal part of the chart. Positivity gives
nonsingularity, and density plus smooth coefficient Ricci extends the
equation to the filled circles. This is a coordinate statement; a
global intrinsic Levi-Civita connection is not constructed here. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Matrix
open scoped ContDiff Manifold Topology BigOperators
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.StaticCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.FilledSphere

local notation "IX" => filledCylinderModel
local notation "IV" => 𝓘(ℝ,Vec4)
local notation "IR" => 𝓘(ℝ,ℝ)

def rawAngleTransition (p:FilledCylinder):Vec4→Vec4:=
  cylinderRawChart p ∘ cylinderAngleParam

def rawAngleTransitionDomain (p:FilledCylinder):Set Vec4:=
  principalAngleDomain∩cylinderAngleParam ⁻¹' (cylinderRawChart p).source

theorem rawAngleTransitionDomain_open (p:FilledCylinder):IsOpen (rawAngleTransitionDomain p):=
  principalAngleDomain_open.inter ((cylinderRawChart p).open_source.preimage cylinderAngleParam_smooth.continuous)

theorem rawAngleTransition_mapsTo (p:FilledCylinder):
    MapsTo (rawAngleTransition p) (rawAngleTransitionDomain p) (cylinderRawChart p).target:=
  fun _ hq=>(cylinderRawChart p).map_source hq.2

theorem rawAngleTransition_smooth (p:FilledCylinder):
    ContDiffOn ℝ ∞ (rawAngleTransition p) (rawAngleTransitionDomain p):=by
  intro q hq
  have H:ContMDiffAt IV IV ∞ (rawAngleTransition p) q:=
    (cylinderRawChart_smoothAt hq.2).comp q (cylinderAngleParam_smooth q)
  exact H.contDiffAt.contDiffWithinAt

theorem rawAngleTransition_image (p:FilledCylinder):
    rawAngleTransition p '' rawAngleTransitionDomain p=
      cylinderRawChart p '' (principalCylinderSet∩(cylinderRawChart p).source):=by
  ext y
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact ⟨cylinderAngleParam q,⟨cylinderAngleParam_principal q hq.1,hq.2⟩,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨q,hq,hqz⟩:=cylinderAngleParam_image_principal.symm ▸ hz.1
    exact ⟨q,⟨hq,by change cylinderAngleParam q∈(cylinderRawChart p).source;rw [hqz];exact hz.2⟩,congrArg (cylinderRawChart p) hqz⟩

theorem rawAngleTransition_dense (p:FilledCylinder):
    (cylinderRawChart p).target⊆closure (rawAngleTransition p '' rawAngleTransitionDomain p):=by
  intro y hy
  let c:=cylinderRawChart p
  have hz:c.symm y∈c.source:=c.map_target hy
  have hcl:c.symm y∈closure (principalCylinderSet∩c.source):=by
    rw [inter_comm]
    exact principalCylinderSet_dense.open_subset_closure_inter c.open_source hz
  have hc:ContinuousAt c (c.symm y):=c.continuousAt hz
  rw [rawAngleTransition_image,←c.right_inv hy]
  exact mem_closure_image hc hcl

/-- Actual raw matrix Jacobian, using the original raw coordinate basis. -/
def rawCoordinateProj (i:Fin 4):Vec4→L[ℝ]ℝ:=
  ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin 4=>ℝ) i

theorem rawCoordinateProj_apply (i:Fin 4)(v:Vec4):rawCoordinateProj i v=v i:=rfl

theorem rawAngleTransition_inverse_derivative {p:FilledCylinder}{q:Vec4}
    (hq:q∈rawAngleTransitionDomain p)(u:Vec4):
    mfderiv IV IX (cylinderRawChart p).symm (rawAngleTransition p q)
      (fderiv ℝ (rawAngleTransition p) q u)=mfderiv IV IX cylinderAngleParam q u:=by
  let c:=cylinderRawChart p
  let f:=rawAngleTransition p
  have hE:c.symm ∘ f=ᶠ[𝓝 q] cylinderAngleParam:=by
    filter_upwards [(rawAngleTransitionDomain_open p).mem_nhds hq] with x hx
    exact c.left_inv hx.2
  have hS:MDifferentiableAt IV IX c.symm (f q):=
    (cylinderRawChart_inverse_smoothAt (rawAngleTransition_mapsTo p hq)).mdifferentiableAt (by simp)
  have hF:MDifferentiableAt IV IV f q:=
    ((rawAngleTransition_smooth p).contDiffAt ((rawAngleTransitionDomain_open p).mem_nhds hq)).contMDiffAt.mdifferentiableAt (by simp)
  have hD:mfderiv IV IV f q u=fderiv ℝ f q u:=by rw [mfderiv_eq_fderiv];rfl
  change mfderiv IV IX c.symm (f q) (fderiv ℝ f q u)=_
  rw [←hD,←mfderiv_comp_apply q hS hF,hE.mfderiv_eq (I:=IV) (I':=IX)]
  rfl

theorem rawAngleTransition_metric_pullback {R:ℝ}(F:FilledStaticProfiles R)
    (G:PseudoRiemannianMetric IX FilledCylinder)
    (hG:∀z∈principalCylinderSet,G.form z=cylinderPolarForm F false z)
    (p:FilledCylinder){q:Vec4}(hq:q∈rawAngleTransitionDomain p):
    staticMetric F.density F.pField F.sigmaField q=
      (Coordinate.jacobian basisVec4 rawCoordinateProj (rawAngleTransition p) q).transpose*
      cylinderRawChartMetric G p (rawAngleTransition p q)*
      Coordinate.jacobian basisVec4 rawCoordinateProj (rawAngleTransition p) q:=by
  ext i j
  rw [Coordinate.pullback_entry]
  let c:=cylinderRawChart p
  let f:=rawAngleTransition p
  have he:c.symm (f q)=cylinderAngleParam q:=c.left_inv hq.2
  have H:=cylinderRawChartMetric_pair G p (f q)
    (fderiv ℝ f q (basisVec4 i)) (fderiv ℝ f q (basisVec4 j))
  rw [rawAngleTransition_inverse_derivative hq,rawAngleTransition_inverse_derivative hq,he] at H
  rw [filledCylinder_angle_pullback_entry F G hG q hq.1 i j] at H
  have hf:DifferentiableAt ℝ f q:=((rawAngleTransition_smooth p).contDiffAt
    ((rawAngleTransitionDomain_open p).mem_nhds hq)).differentiableAt (by simp)
  have hJ (a b:Fin 4):Coordinate.jacobian basisVec4 rawCoordinateProj f q a b=
      (fderiv ℝ f q (basisVec4 b)) a:=by
    unfold Coordinate.jacobian Coordinate.partialAlong
    change fderiv ℝ (⇑(rawCoordinateProj a) ∘ f) q (basisVec4 b)=_
    rw [((rawCoordinateProj a).hasFDerivAt.comp q hf.hasFDerivAt).fderiv]
    rfl
  change _ = ∑ a:Fin 4,∑ b:Fin 4,cylinderRawChartMetric G p (f q) a b*
    Coordinate.jacobian basisVec4 rawCoordinateProj f q a i*
      Coordinate.jacobian basisVec4 rawCoordinateProj f q b j
  simp_rw [hJ]
  exact H

theorem rawStaticMetric_smoothOn_angles {R:ℝ}(F:FilledStaticProfiles R)(i j:Fin 4):
    ContDiffOn ℝ ∞ (fun q=>staticMetric F.density F.pField F.sigmaField q i j) principalAngleDomain:=by
  have hm:MapsTo orbitProj principalAngleDomain ((univ:Set ℝ)×ˢIoo 0 (Real.pi/2)):=
    fun _ hq=>⟨mem_univ _,hq⟩
  have hD:=F.density_smooth.comp orbitProj.contDiff.contDiffOn hm
  have hP:=F.p_smooth.comp orbitProj.contDiff.contDiffOn hm
  have hS:=F.sigma_smooth.comp orbitProj.contDiff.contDiffOn hm
  have hA:ContDiffOn ℝ ∞ (filledA F ∘ orbitProj) principalAngleDomain:=
    (hD.log (fun q hq=>(F.density_positive _ (hm hq)).ne')).sub hP
  have hPE:= ((contDiffOn_const (c:=(2:ℝ))).mul hP).exp
  have hAE:= ((contDiffOn_const (c:=(2:ℝ))).mul hA).exp
  have hSE:= ((contDiffOn_const (c:=(2:ℝ))).mul hS).exp
  simp_rw [←filledPolarDiagonal_eq_staticMetric]
  fin_cases i <;> fin_cases j <;> first
    | exact hPE
    | exact hAE
    | exact hSE
    | exact contDiffOn_const

set_option maxHeartbeats 1600000 in
/-- Transport the true raw static Einstein equation to every point of
every actual extended chart, including the two filled circles. -/
theorem cylinderRawChart_einstein {R:ℝ}(F:FilledStaticProfiles R)
    (G:PseudoRiemannianMetric IX FilledCylinder)
    (hG:∀z∈principalCylinderSet,G.form z=cylinderPolarForm F false z)
    (hpos:∀z (u:TangentSpace IX z),u≠0→0<G.form z u u)
    (κ:ℝ)
    (hEinstein:∀q∈principalAngleDomain,∀i j:Fin 4,
      ricci4 (staticMetric F.density F.pField F.sigmaField) q i j =
        κ*staticMetric F.density F.pField F.sigmaField q i j)
    (p:FilledCylinder){y:Vec4}(hy:y∈(cylinderRawChart p).target)(i j:Fin 4):
    ricci4 (cylinderRawChartMetric G p) y i j=κ*cylinderRawChartMetric G p y i j:=by
  let B:=cylinderRawChartMetric G p
  let g:=staticMetric F.density F.pField F.sigmaField
  let f:=rawAngleTransition p
  let U:=rawAngleTransitionDomain p
  let V:=(cylinderRawChart p).target
  have hu:IsOpen U:=rawAngleTransitionDomain_open p
  have hv:IsOpen V:=(cylinderRawChart p).open_target
  have hB:∀i j,ContDiffOn ℝ ∞ (fun y=>B y i j) V:=
    cylinderRawChartMetric_smooth G p
  have hg:∀i j,ContDiffOn ℝ ∞ (fun q=>g q i j) U:=
    fun a b=>(rawStaticMetric_smoothOn_angles F a b).mono inter_subset_left
  have hs:∀y∈V,(B y).IsSymm:=fun y _=>cylinderRawChartMetric_symm G p y
  have hdetB:∀y∈V,(B y).det≠0:=fun _ hy=>(cylinderRawChartMetric_posDef G hpos hy).det_pos.ne'
  have hdetg:∀q∈U,(g q).det≠0:=by
    intro q _
    change (staticMetric F.density F.pField F.sigmaField q).det≠0
    rw [←filledPolarDiagonal_eq_staticMetric]
    exact (filledPolarDiagonal_posDef F (orbitProj q)).det_pos.ne'
  have hpb:∀q∈U,g q=(Coordinate.jacobian basisVec4 rawCoordinateProj f q).transpose*B (f q)*
      Coordinate.jacobian basisVec4 rawCoordinateProj f q:=
    fun _ hq=>rawAngleTransition_metric_pullback F G hG p hq
  have hImg:∀q∈U,∀a b:Fin 4,ricci4 B (f q) a b=κ*B (f q) a b:=by
    intro q hq
    let J:=Coordinate.jacobian basisVec4 rawCoordinateProj f q
    have hdetJ:J.det≠0:=by
      intro h0
      have hd:=congrArg Matrix.det (hpb q hq)
      change (g q).det=(J.transpose*B (f q)*J).det at hd
      rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,h0,mul_zero] at hd
      exact hdetg q hq hd
    let Ric:Matrix (Fin 4) (Fin 4) ℝ:=fun a b=>ricci4 B (f q) a b
    have hRM:J.transpose*Ric*J=κ • g q:=by
      ext a b
      rw [Coordinate.pullback_entry]
      have H:=Coordinate.ricci_pullback basisVec4 rawCoordinateProj
        (fun u=>(raw_sum_basis u).symm) hu hv (rawAngleTransition_smooth p)
        (rawAngleTransition_mapsTo p) hB hs hg hpb hdetg hdetB hq a b
      change ricci4 g q a b=∑ k:Fin 4,∑ l:Fin 4,Ric k l*J k a*J l b at H
      rw [←H]
      exact hEinstein q hq.1 a b
    have hT:J.transpose*(Ric-κ • B (f q))*J=0:=by
      rw [Matrix.mul_sub,Matrix.sub_mul,hRM,Matrix.mul_smul,Matrix.smul_mul,←hpb q hq,sub_self]
    have hJt:IsUnit J.transpose.det:=isUnit_iff_ne_zero.mpr (by rwa [Matrix.det_transpose])
    have hJ:IsUnit J.det:=isUnit_iff_ne_zero.mpr hdetJ
    have hzero:Ric-κ • B (f q)=0:=by
      calc
        _ = (1:Matrix (Fin 4) (Fin 4) ℝ)*(Ric-κ • B (f q))*1:=by simp
        _ = ((J.transpose)⁻¹*J.transpose)*(Ric-κ • B (f q))*(J*J⁻¹):=by
          rw [Matrix.nonsing_inv_mul _ hJt,Matrix.mul_nonsing_inv _ hJ]
        _ = (J.transpose)⁻¹*(J.transpose*(Ric-κ • B (f q))*J)*J⁻¹:=by simp [Matrix.mul_assoc]
        _ = 0:=by rw [hT,Matrix.mul_zero,Matrix.zero_mul]
    intro a b
    exact congr_fun (congr_fun (sub_eq_zero.mp hzero) a) b
  have hcl:y∈closure (f '' U):=rawAngleTransition_dense p hy
  let L:Vec4→ℝ:=fun z=>ricci4 B z i j-κ*B z i j
  have hL:ContinuousAt L y:=by
    have h:=Coordinate.smooth_ricci basisVec4 hv hB hdetB i j
    change ContDiffOn ℝ ∞ (fun z=>ricci4 B z i j) V at h
    exact ((h.sub (contDiffOn_const.mul (hB i j))).contDiffAt (hv.mem_nhds hy)).continuousAt
  have hsub:L '' (f '' U)⊆({0}:Set ℝ):=by
    rintro _ ⟨_,⟨q,hq,rfl⟩,rfl⟩
    exact sub_eq_zero.mpr (hImg q hq i j)
  have H:=closure_mono hsub (mem_closure_image hL hcl)
  rw [closure_singleton] at H
  exact sub_eq_zero.mp H

/-- A conditional global filled metric whose actual raw extended
charts all satisfy the coordinate Einstein equation. -/
theorem filledCylinder_metric_chart_einstein_exists {R:ℝ}(hR:0<R)(F:FilledStaticProfiles R)
    (κ:ℝ)
    (hEinstein:∀q∈principalAngleDomain,∀i j:Fin 4,
      ricci4 (staticMetric F.density F.pField F.sigmaField) q i j =
        κ*staticMetric F.density F.pField F.sigmaField q i j):
    ∃G:PseudoRiemannianMetric IX FilledCylinder,
      (∀z∈principalCylinderSet,G.form z=cylinderPolarForm F false z)∧
      (∀z (u:TangentSpace IX z),u≠0→0<G.form z u u)∧
      ∀p:FilledCylinder,∀y∈(cylinderRawChart p).target,∀i j:Fin 4,
        ricci4 (cylinderRawChartMetric G p) y i j=κ*cylinderRawChartMetric G p y i j:=by
  obtain ⟨_,G,hG,_,hpos⟩:=filledCylinder_metric_exists hR F
  exact ⟨G,hG,hpos,fun p _ hy i j=>cylinderRawChart_einstein F G hG hpos κ hEinstein p hy i j⟩

end TruthMines.Results.KerrDeSitterUniqueness.FilledSphere
