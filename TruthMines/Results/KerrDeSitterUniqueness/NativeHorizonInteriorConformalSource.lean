/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeHorizonInteriorRegularSource
public import TruthMines.Results.KerrDeSitterUniqueness.NativeUnitPhysicalSignedPacked
import all TruthMines.Results.KerrDeSitterUniqueness.NativeUnitPhysicalSignedConformal
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerStaticSignedRegularC1
import all TruthMines.Results.KerrDeSitterUniqueness.NativePositiveAngularLift
import Mathlib.Tactic

/-! The true signed planar conformal source in the remaining
horizon and interior charts. The complementary logarithm is
formed from the positive normalized density. The only active
horizon quotient is a genuine smooth even extension of the
normal derivative of the axial logarithm, not division by zero. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Metric Filter Function MeasureTheory
open scoped Topology ContDiff Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

private theorem normalizedComplement_partial {q v:E₂→ℝ}
    (qs:ContDiff ℝ ∞ q)(hq0:0<q 0){z:E₂}(hz:0<q z)(i:Fin 2):
    partialDeriv i (fun w=>Real.log (densityNormalizedAt q 0 w)-v w) z=
      partialDeriv i (fun w=>Real.log (q w)-v w) z:=by
  have hq:∀ᶠ x in 𝓝 z,0<q x:=qs.continuous.continuousAt.eventually (lt_mem_nhds hz)
  have E:(fun w=>Real.log (densityNormalizedAt q 0 w)-v w)=ᶠ[𝓝 z]
      fun w=>(Real.log (q w)-v w)-Real.log (q 0):=by
    filter_upwards [hq] with w hw
    rw [densityNormalizedAt,Real.log_div hw.ne' hq0.ne']
    ring
  unfold partialDeriv
  rw [E.fderiv_eq,fderiv_sub_const]

private theorem unitWindow_conformal_source_continuousOn {U:Set E₂}(hU:IsOpen U)
    {v l Tk hv hl:E₂→ℝ}
    (vs:ContDiffOn ℝ ∞ v U)(ls:ContDiffOn ℝ ∞ l U)
    (Tc:ContinuousOn Tk U)(hvc:ContinuousOn hv U)(hlc:ContinuousOn hl U):
    ContinuousOn (unitWindowConformalSource v l Tk hv hl) U:=by
  have dV(i:Fin 2):ContinuousOn (partialDeriv i v) U:=
    ((vs.fderiv_of_isOpen hU (m:=∞) (by simp)).clm_apply contDiffOn_const).continuousOn
  have dL(i:Fin 2):ContinuousOn (partialDeriv i l) U:=
    ((ls.fderiv_of_isOpen hU (m:=∞) (by simp)).clm_apply contDiffOn_const).continuousOn
  unfold unitWindowConformalSource unitWindowJetDot
  simp only [Fin.sum_univ_two]
  exact (((Tc.add hvc).add hlc).add (((dL 0).mul (dV 0)).add ((dL 1).mul (dV 1))))

/-- Genuine signed sigma source closure in a chart with no active
angular normal. The horizon quotient, if present, is an explicitly
given smooth factor of the actual normal derivative. -/
theorem normalizedNonangularSigma_source {R:ℝ}(hR:0<R)(active:Bool)
    {q v σ Tk hv:E₂→ℝ}
    (qs:ContDiff ℝ ∞ q)(vs:ContDiff ℝ ∞ v)(σs:ContDiff ℝ ∞ σ)
    (Ts:ContDiff ℝ ∞ Tk)(hvs:ContDiff ℝ ∞ hv)
    (hq0:0<q 0)(hq:∀z∈ball 0 (2*R),0<q z)
    (hfac:active=true→∀z:E₂,partialDeriv 0 v z=z 0*hv z)
    (hzero:active=false→hv=0)
    (hEq:Δ σ=ᵐ[volume.restrict (ball 0 R)]
      planarSignedSigmaSource active false v (fun z=>Real.log (q z)-v z) Tk):
    let qN:=densityNormalizedAt q 0
    let ell:=fun z=>Real.log (qN z)-v z
    EqOn (Δ σ) (unitWindowConformalSource v ell Tk hv 0) (ball 0 R):=by
  let qN:=densityNormalizedAt q 0
  let ell:=fun z=>Real.log (qN z)-v z
  let F:=unitWindowConformalSource v ell Tk hv 0
  have hN:ContDiff ℝ ∞ qN:=qs.div_const _
  have hE:ContDiffOn ℝ ∞ ell (ball 0 (2*R)):=
    (hN.contDiffOn.log (fun z hz=>(div_pos (hq z hz) hq0).ne')).sub vs.contDiffOn
  have hsub:ball (0:E₂) R⊆ball 0 (2*R):=ball_subset_ball (by linarith)
  have hFc:ContinuousOn F (ball 0 R):=
    unitWindow_conformal_source_continuousOn isOpen_ball vs.contDiffOn (hE.mono hsub)
      Ts.continuous.continuousOn hvs.continuous.continuousOn continuousOn_const
  have hae:Δ σ=ᵐ[volume.restrict (ball 0 R)] F:=by
    filter_upwards [hEq,ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae (euclidean_coordinate_ae_ne_zero_all (0:Fin 2))] with z hE0 hz hz0
    have hd(i:Fin 2):partialDeriv i (fun w=>Real.log (q w)-v w) z=partialDeriv i ell z:=
      (normalizedComplement_partial qs hq0 (hq z (hsub hz)) i).symm
    have hg:(if active then partialDeriv 0 v z/z 0 else 0)=hv z:=by
      cases active with
      | false=>simp [hzero rfl]
      | true=>
        simp only [ite_true]
        rw [hfac rfl]
        field_simp [hz0]
    rw [hE0]
    unfold planarSignedSigmaSource F unitWindowConformalSource unitWindowJetDot
    simp only [Bool.false_eq_true,ite_false,Pi.zero_apply,add_zero]
    rw [hg]
    simp_rw [hd]
    ring
  exact Measure.eqOn_open_of_ae_eq hae isOpen_ball (euclidean_laplacian_smooth σs).continuous.continuousOn hFc

/-- On the actual horizon the correct normal quotient is smooth,
even and satisfies the derivative factorization globally for the
safe axial logarithm. The matched sigma source is exact throughout
the admitted disk, including radius zero. -/
theorem horizonWindow_conformal_source (S:Space)(T:GlobalTwist S)(right:Bool)
    {d r R:ℝ}(hr:0<r)(hd:2*r<d)(hd':d+2*r<Real.pi)(hR:0<R)
    (hRx:2*R<S.μ*Real.pi)(hRy:2*R≤r):
    let A:=horizonTranslatedOrbit S right d
    let q:=horizonTranslatedDensity S right d∘euclideanPlane
    let qN:=densityNormalizedAt q 0
    let v:=horizonTranslatedVLog S right d r∘euclideanPlane
    let ell:=fun z=>Real.log (qN z)-v z
    let σ:=S.a∘A∘euclideanPlane
    let Tk:=twistEnergy S T∘A∘euclideanPlane
    ∃hv:E₂→ℝ,ContDiff ℝ ∞ hv∧
      (∀x y:ℝ,hv (microscopicEuclidean (-x,y))=hv (microscopicEuclidean (x,y)))∧
      (∀z:E₂,partialDeriv 0 v z=z 0*hv z)∧
      EqOn (Δ σ) (unitWindowConformalSource v ell Tk hv 0) (ball 0 R)∧
      (∀x y:ℝ,microscopicEuclidean (x,y)∈ball (0:E₂) R→
        unitWindowConformalSource v ell Tk hv 0 (microscopicEuclidean (-x,y))=
          unitWindowConformalSource v ell Tk hv 0 (microscopicEuclidean (x,y))):=by
  let A:=horizonTranslatedOrbit S right d
  let q:=horizonTranslatedDensity S right d∘euclideanPlane
  let qN:=densityNormalizedAt q 0
  let vo:=horizonTranslatedVLog S right d r
  let v:=vo∘euclideanPlane
  let ell:=fun z=>Real.log (qN z)-v z
  let σo:=S.a∘A
  let σ:=σo∘euclideanPlane
  let Tk:=twistEnergy S T∘A∘euclideanPlane
  have qs:ContDiff ℝ ∞ q:=(horizonTranslatedDensity_smooth S right d).comp euclideanPlane.contDiff
  have vos:=horizonTranslatedVLog_smooth S right hr hd hd'
  have vs:=vos.comp euclideanPlane.contDiff
  have σos:=S.a_smooth.comp (horizonTranslatedOrbit_smooth S right d)
  have σs:=σos.comp euclideanPlane.contDiff
  have Ts:ContDiff ℝ ∞ Tk:=(horizonPhysicalTwistEnergy_smooth S T right d).comp euclideanPlane.contDiff
  have H:=horizonPhysical_signed_sigma_data S T right (d:=d) (r0:=r) (R:=R) hR hr hRx hRy (by linarith) (by linarith)
  obtain ⟨g,gs,ge,hg⟩:=even_normal_derivative_quotient vos (horizonTranslatedVLog_even S right d r)
  let hv:=g∘euclideanPlane
  have hvs:=gs.comp euclideanPlane.contDiff
  have he(x y:ℝ):hv (microscopicEuclidean (-x,y))=hv (microscopicEuclidean (x,y)):=by
    simp only [hv,Function.comp_apply,microscopicEuclidean_plane,ge]
  have hfac(z:E₂):partialDeriv 0 v z=z 0*hv z:=by
    rw [plane_partial (vos.differentiable (by simp) _),hg]
    rfl
  have hq0:0<q 0:=H.density_positive 0 (mem_ball_self (by positivity))
  have E:EqOn (Δ σ) (unitWindowConformalSource v ell Tk hv 0) (ball 0 R):=
    normalizedNonangularSigma_source hR true qs vs σs Ts hvs hq0 H.density_positive
      (fun _=>hfac) (by simp) H.equation
  refine ⟨hv,hvs,he,hfac,E,?_⟩
  intro x y hy
  have hx:microscopicEuclidean (-x,y)∈ball (0:E₂) R:=by
    rw [mem_ball_zero_iff,signedMeridian_reflect_norm]
    exact mem_ball_zero_iff.mp hy
  rw [←E hx,←E hy,plane_angularLap σos,plane_angularLap σos,
    microscopicEuclidean_plane,microscopicEuclidean_plane]
  simpa [flatRadialLaplacian,flatRadialCoefficientX,flatRadialCoefficientY] using
    conformal_lap_evenX σos (fun x y=>horizonOrbit_even S right S.a_reflected x (d+y)) x y

/-- Literal interior conformal source, with both normal quotients
absent and the same normalized complementary logarithm. -/
theorem interiorWindow_conformal_source (S:Space)(T:GlobalTwist S)(c:E₂)
    {r R:ℝ}(hr:0<r)(hd:2*r<c 0)(hd':c 0+2*r<Real.pi)
    (hR:0<R)(hRx:2*R<c 1)(hRx':c 1+2*R<S.μ*Real.pi)(hRy:2*R≤r):
    let A:=interiorAxialChart S c
    let q:=interiorAxialDensity S c
    let qN:=densityNormalizedAt q 0
    let v:=interiorAxialVLog S c r
    let ell:=fun z=>Real.log (qN z)-v z
    let σ:=S.a∘A
    let Tk:=twistEnergy S T∘A
    EqOn (Δ σ) (unitWindowConformalSource v ell Tk 0 0) (ball 0 R):=by
  let A:=interiorAxialChart S c
  let q:=interiorAxialDensity S c
  let v:=interiorAxialVLog S c r
  let ellRaw:=fun z=>Real.log (q z)-v z
  let σ:=S.a∘A
  let Tk:=twistEnergy S T∘A
  let Aold:=fun z:E₂=>axisPhysicalOrbit S true (c 1) (c 0+z 0,z 1)
  let qold:=fun z=>S.U (Aold z)*S.V (Aold z)
  let vold:=fun z=>Real.log (S.V (Aold z))
  let lold:=fun z=>Real.log (qold z)-vold z
  have hA:Aold=A:=by
    funext z
    unfold Aold A interiorAxialChart
    rw [axisPhysicalOrbit_coords,nativeOpenAxisNormalChart_coords]
    simp only [ite_true,zero_add,PiLp.add_apply]
    rw [add_comm (c 1),add_comm (c 0)]
  have H:UnitPhysicalSignedPackedData R false false qold lold vold (S.a∘Aold) (twistEnergy S T∘Aold):=
    interiorPhysical_signed_sigma_data S T (c 1) (c 0) hR hRx hRx' (by linarith) (by linarith)
  have hq:qold=q:=by funext z;change S.U (Aold z)*S.V (Aold z)=S.U (A z)*S.V (A z);rw [hA]
  have hv:EqOn vold v (ball 0 (2*R)):=by
    intro z hz
    have ha:|z 0|≤r:=
      ((show |z 0|≤‖z‖ from by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z (0:Fin 2)).trans
        (mem_ball_zero_iff.mp hz).le).trans hRy
    change Real.log (S.V (Aold z))=interiorAxialVLog S c r z
    rw [hA,interiorAxialVLog_eq S c hr ha]
  have hl:EqOn lold ellRaw (ball 0 (2*R)):=by
    intro z hz
    change Real.log (qold z)-vold z=Real.log (q z)-v z
    rw [hq,hv hz]
  have H':UnitPhysicalSignedPackedData R false false q ellRaw v σ Tk:=
    H.congr_fields hR (fun z _=>congrFun hq z) hl hv (by rw [hA]) (by rw [hA])
  have hEq:Δ σ=ᵐ[volume.restrict (ball 0 R)] planarSignedSigmaSource false false v ellRaw Tk:=by
    filter_upwards [H'.equation] with z hz
    rw [hz]
    simp only [planarSignedSigmaSource,Bool.false_eq_true,ite_false,add_zero,Fin.sum_univ_two]
    ring
  have As:ContDiff ℝ ∞ A:=(nativeOpenAxisNormalChart_smooth S true 0).comp (contDiff_id.add contDiff_const)
  have qs:ContDiff ℝ ∞ q:=(nativeOpenAxisNormalDensity_smooth S true 0).comp (contDiff_id.add contDiff_const)
  have vs:=interiorAxialVLog_smooth S c hr hd hd'
  have σs:=S.a_smooth.comp As
  have Ts:ContDiff ℝ ∞ Tk:=(nativeTwistEnergy_smooth S T).comp As
  have hq0:0<q 0:=H'.density_positive 0 (mem_ball_self (by positivity))
  exact normalizedNonangularSigma_source hR false qs vs σs Ts contDiff_const hq0
    H'.density_positive (by simp) (by simp) hEq

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
