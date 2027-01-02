/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisCurrentGeometry
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskSecondBlowupScaling
public import TruthMines.Results.KerrDeSitterUniqueness.NativeMicroscopicLapse
import all TruthMines.Results.KerrDeSitterUniqueness.NativeAxisSuperharmonic
import all TruthMines.Results.KerrDeSitterUniqueness.NativeAxisCurrentGeometry

/-! # Actual ordinary-axis physical half-plane target system

The original semilinear target equations in the physical ordinary-axis
chart, including the southern inward sign. No radial conformal factor
appears in these affine Euclidean coordinates.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology ContDiff Laplacian BigOperators RealInnerProductSpace
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- The true interior of the ordinary signed meridian chart. -/
def nativeOpenAxisHalfPlaneDomain (S:Space)(north:Bool)(c:ℝ):Set E₂:=
  nativeOpenAxisChart S north c ⁻¹' Exterior

theorem nativeOpenAxisHalfPlaneDomain_open (S:Space)(north:Bool)(c:ℝ):
    IsOpen (nativeOpenAxisHalfPlaneDomain S north c):=
  (isOpen_Ioo.prod isOpen_Ioo).preimage (nativeOpenAxisChart_smooth S north c).continuous

/-- Physical gradient pairing in the inward affine chart, using the
actual signed partial derivatives. The two southern signs cancel. -/
theorem nativeOpenAxisChart_physicalGradientDot (S:Space)(north:Bool)(c:ℝ)
    {u v:OrbitPlane→ℝ}{z:E₂}
    (hu:DifferentiableAt ℝ u (nativeOpenAxisChart S north c z))
    (hv:DifferentiableAt ℝ v (nativeOpenAxisChart S north c z)):
    physicalGradientDot (u∘nativeOpenAxisChart S north c)
      (v∘nativeOpenAxisChart S north c) z=
        targetGradientDot S.μ u v (nativeOpenAxisChart S north c z):=by
  unfold physicalGradientDot targetGradientDot
  apply Finset.sum_congr rfl
  intro i _
  rw [nativeOpenAxisChart_partial S north c hu i,nativeOpenAxisChart_partial S north c hv i]
  calc
    _=(openAxisCurrentSign north i)^2*
       (d S.μ i u (nativeOpenAxisChart S north c z)*d S.μ i v (nativeOpenAxisChart S north c z)):=by ring
    _=_:=by rw [openAxisCurrentSign_sq,one_mul]

/-- The physical scalar Laplacian has no additional scale in this
ordinary-axis affine chart. -/
theorem nativeOpenAxisChart_laplacian (S:Space)(north:Bool)(c:ℝ)
    {u:OrbitPlane→ℝ}{z:E₂}
    (hu:ContDiffAt ℝ ∞ u (nativeOpenAxisChart S north c z)):
    Δ (u∘nativeOpenAxisChart S north c) z=
      laplacian S.μ u (nativeOpenAxisChart S north c z):=by
  have hu':ContDiffAt ℝ ∞ u (physicalTargetPoint S (nativeOpenAxisAffine north c z)):=hu
  have h0:ContDiffAt ℝ ∞ (physicalTargetScalar S u) (nativeOpenAxisAffine north c z):=
    hu'.comp (nativeOpenAxisAffine north c z) (physicalTargetPoint_smooth S).contDiffAt
  have hh:Δ (physicalTargetScalar S u∘nativeOpenAxisAffine north c) z=
      Δ (physicalTargetScalar S u) (nativeOpenAxisAffine north c z):=
    polarAffine_laplacian c (if north then 0 else Real.pi) (!north) h0
  change Δ (physicalTargetScalar S u∘nativeOpenAxisAffine north c) z=_
  rw [hh,physicalTargetScalar_laplacian_at S hu',laplacian_eq_dsum S.μ hu']
  rfl

private theorem nativeOpenAxis_actual_log_value (S:Space)(T:GlobalTwist S){x:OrbitPlane}
    (hx:x∈Exterior):
    Real.log (nativeCurrentDensity S x)=nativeAxisLogLapse S x+(actualTargetBackground S T).p x:=by
  rw [nativeCurrentDensity_eq S T]
  exact (native_axis_f_germ S T hx).eq_of_nhds

private theorem ordinary_orbit_fields_smoothAt (S:Space)(T:GlobalTwist S)
    {x:OrbitPlane}(hx:x∈Exterior):
    ContDiffAt ℝ ∞ (actualTargetBackground S T).p x∧
    ContDiffAt ℝ ∞ (actualTargetBackground S T).Y x∧
    ContDiffAt ℝ ∞ (nativeAxisLogLapse S) x∧
    ContDiffAt ℝ ∞ (fun q=>Real.log (nativeCurrentDensity S q)) x:=by
  let A:=actualTargetBackground S T
  have O:IsOpen Exterior:=isOpen_Ioo.prod isOpen_Ioo
  have hρ:0<nativeCurrentDensity S x:=by
    rw [nativeCurrentDensity_eq S T]
    exact native_axis_rho_pos S T hx
  exact ⟨(nativeRegularFields S T).logAxial_smoothOn.contDiffAt (O.mem_nhds hx),
    T.smooth.contDiffAt,(U_smooth S).contDiffAt.log (U_pos S hx).ne',
    (nativeCurrentDensity_smooth S).contDiffAt.log hρ.ne'⟩

/-- Actual local smoothness of the fields and drift in the true
ordinary-axis positive interior. -/
theorem nativeOpenAxis_halfPlane_fields_smooth (S:Space)(T:GlobalTwist S)(north:Bool)(c:ℝ):
    let U:=nativeOpenAxisHalfPlaneDomain S north c
    let chart:=nativeOpenAxisChart S north c
    let p:=(actualTargetBackground S T).p∘chart
    let Y:=(actualTargetBackground S T).Y∘chart
    let a:=nativeAxisLogLapse S∘chart
    let f:=(fun w=>Real.log (nativeCurrentDensity S w))∘chart
    let V:=targetPotential (actualTargetBackground S T)∘chart
    ContDiffOn ℝ ∞ p U∧ContDiffOn ℝ ∞ Y U∧ContDiffOn ℝ ∞ a U∧
      ContDiffOn ℝ ∞ f U∧ContDiffOn ℝ ∞ V U∧
      ∀i:Fin 2,ContDiffOn ℝ ∞ (partialDeriv i f) U:=by
  intro U chart p Y a f V
  have hs(z:E₂)(hz:z∈U):ContDiffAt ℝ ∞ p z∧ContDiffAt ℝ ∞ Y z∧
      ContDiffAt ℝ ∞ a z∧ContDiffAt ℝ ∞ f z:=by
    obtain ⟨hp,hY,ha,hf⟩:=ordinary_orbit_fields_smoothAt S T hz
    have hc:ContDiffAt ℝ ∞ chart z:=(nativeOpenAxisChart_smooth S north c).contDiffAt
    exact ⟨hp.comp z hc,hY.comp z hc,ha.comp z hc,hf.comp z hc⟩
  have hf:ContDiffOn ℝ ∞ f U:=fun z hz=>(hs z hz).2.2.2.contDiffWithinAt
  have hVeq:V=fun z=>S.Λ*Real.exp (2*nativeOpenAxisReflectedSigma S north c z):=by
    funext z
    exact actualTargetPotential_eq S T (chart z)
  have hV:ContDiff ℝ ∞ V:=by
    rw [hVeq]
    exact contDiff_const.mul (Real.contDiff_exp.comp
      (contDiff_const.mul (nativeOpenAxisReflectedSigma_smooth S north c)))
  exact ⟨fun z hz=>(hs z hz).1.contDiffWithinAt,fun z hz=>(hs z hz).2.1.contDiffWithinAt,
    fun z hz=>(hs z hz).2.2.1.contDiffWithinAt,hf,hV.contDiffOn,
    fun i=>((hf.fderiv_of_isOpen (nativeOpenAxisHalfPlaneDomain_open S north c) (m:=∞)
      (by simp)).clm_apply contDiffOn_const)⟩

/-- The literal ordinary-axis half-plane equations and physical
energy identities before any rescaling or point selection. -/
theorem nativeOpenAxis_halfPlane_system (S:Space)(T:GlobalTwist S)(north:Bool)(c:ℝ)
    {z:E₂}(hz:z∈nativeOpenAxisHalfPlaneDomain S north c):
    let chart:=nativeOpenAxisChart S north c
    let x:=chart z
    let A:=actualTargetBackground S T
    let p:=A.p∘chart
    let Y:=A.Y∘chart
    let a:=nativeAxisLogLapse S∘chart
    let f:=(fun w=>Real.log (nativeCurrentDensity S w))∘chart
    let V:=targetPotential A∘chart
    let D:=fun z i=>partialDeriv i f z
    Δ p z=halfPlanePSource p Y D V z∧
    Δ Y z=halfPlaneYSource p Y D z∧
    (∑i:Fin 2,(hyperbolicZ p Y i z)^2)=targetTwistEnergy S.μ A x∧
    gradSq p z=conformalDot S.μ A.p A.p x∧
    gradSq a z=conformalDot S.μ (nativeAxisLogLapse S) (nativeAxisLogLapse S) x∧
    f z=a z+p z∧
    planarGradient a z+planarGradient p z=planarGradient f z:=by
  intro chart x A p Y a f V D
  have hx:x∈Exterior:=hz
  have hρs:ContDiffAt ℝ ∞ A.ρ x:=(nativeRegularFields S T).rho_smooth.contDiffAt
  have hρ:0<A.ρ x:=native_axis_rho_pos S T hx
  obtain ⟨hp,hY,ha,hf⟩:=ordinary_orbit_fields_smoothAt S T hx
  let F:=fun w=>Real.log (A.ρ w)
  have hF:ContDiffAt ℝ ∞ F x:=hρs.log hρ.ne'
  have fE:f=F∘chart:=by
    change (fun w=>Real.log (nativeCurrentDensity S w))∘chart=_
    rw [nativeCurrentDensity_eq S T]
  obtain ⟨_,hp0,_,hy0⟩:=targetEquations_semilinear S.μ A hρs hp hY hρ
    (actualTargetBackground_equations S T hx)
  have hL(u:OrbitPlane→ℝ)(hu:ContDiffAt ℝ ∞ u x):
      Δ (u∘chart) z=laplacian S.μ u x:=nativeOpenAxisChart_laplacian S north c hu
  have hG(u v:OrbitPlane→ℝ)(hu:DifferentiableAt ℝ u x)(hv:DifferentiableAt ℝ v x):
      physicalGradientDot (u∘chart) (v∘chart) z=targetGradientDot S.μ u v x:=
    nativeOpenAxisChart_physicalGradientDot S north c hu hv
  have hFD(u:OrbitPlane→ℝ)(hu:DifferentiableAt ℝ u x):
      halfPlaneDriftDot D (u∘chart) z=targetGradientDot S.μ A.ρ u x/A.ρ x:=by
    change physicalGradientDot f (u∘chart) z=_
    rw [fE,hG F u (hF.differentiableAt (by simp)) hu]
    unfold targetGradientDot
    simp only [Fin.sum_univ_two]
    rw [d_log_rate S.μ 0 (hρs.differentiableAt (by simp)) hρ.ne',
      d_log_rate S.μ 1 (hρs.differentiableAt (by simp)) hρ.ne']
    ring
  have hPY:physicalGradientDot p Y z=targetGradientDot S.μ A.p A.Y x:=
    hG A.p A.Y (hp.differentiableAt (by simp)) (hY.differentiableAt (by simp))
  have hZ(i:Fin 2):hyperbolicZ p Y i z=openAxisCurrentSign north i*targetB S.μ A i x:=by
    unfold hyperbolicZ
    change (1/2:ℝ)*Real.exp (-2*A.p x)*partialDeriv i (A.Y∘chart) z=_
    rw [nativeOpenAxisChart_partial S north c (hY.differentiableAt (by simp)) i,targetB_eq]
    ring
  have hZS:(∑i:Fin 2,(hyperbolicZ p Y i z)^2)=targetTwistEnergy S.μ A x:=by
    rw [targetTwistEnergy_eq_sum_B]
    apply Finset.sum_congr rfl
    intro i _
    rw [hZ,mul_pow,openAxisCurrentSign_sq,one_mul]
  have hpf:Δ p z=halfPlanePSource p Y D V z:=by
    rw [hL A.p hp,halfPlanePSource,hFD A.p (hp.differentiableAt (by simp)),hZS]
    simpa only [neg_div,V,Function.comp_apply] using hp0
  have hyf:Δ Y z=halfPlaneYSource p Y D z:=by
    rw [hL A.Y hY,halfPlaneYSource,hFD A.Y (hY.differentiableAt (by simp)),hPY]
    simpa only [neg_div] using hy0
  have hpG:gradSq p z=conformalDot S.μ A.p A.p x:=by
    rw [show gradSq p z=physicalGradientDot p p z by simp [gradSq,physicalGradientDot,pow_two],
      hG A.p A.p (hp.differentiableAt (by simp)) (hp.differentiableAt (by simp)),dot_eq_dsum]
    rfl
  have haG:gradSq a z=conformalDot S.μ (nativeAxisLogLapse S) (nativeAxisLogLapse S) x:=by
    rw [show gradSq a z=physicalGradientDot a a z by simp [gradSq,physicalGradientDot,pow_two],
      hG (nativeAxisLogLapse S) (nativeAxisLogLapse S) (ha.differentiableAt (by simp))
        (ha.differentiableAt (by simp)),dot_eq_dsum]
    rfl
  have hval:f z=a z+p z:=nativeOpenAxis_actual_log_value S T hx
  have hgerm:f=ᶠ[𝓝 z] fun w=>a w+p w:=by
    filter_upwards [(nativeOpenAxisHalfPlaneDomain_open S north c).mem_nhds hz] with w hw
    exact nativeOpenAxis_actual_log_value S T hw
  have hc:ContDiffAt ℝ ∞ chart z:=(nativeOpenAxisChart_smooth S north c).contDiffAt
  have hAd:DifferentiableAt ℝ a z:=(ha.comp z hc).differentiableAt (by simp)
  have hPd:DifferentiableAt ℝ p z:=(hp.comp z hc).differentiableAt (by simp)
  have hgrad:planarGradient a z+planarGradient p z=planarGradient f z:=by
    ext i
    change partialDeriv i a z+partialDeriv i p z=partialDeriv i f z
    rw [←partialDeriv_add hAd hPd]
    unfold partialDeriv
    rw [hgerm.fderiv_eq]
  exact ⟨hpf,hyf,hZS,hpG,haG,hval,hgrad⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
