/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeWindowContinuousConformalSource
import Mathlib.Tactic

/-! Actual near conformal source, with true normalized
complementary logarithm and its continuous normal quotient. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function
open scoped Topology ContDiff NNReal ENNReal Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

/-- At a positive normalized density the actual derivative of
ell is the difference of the genuine logarithm and axial
derivatives. The normal factor is exact, including zero. -/
private theorem nearWindow_lambda_factor {q v g h:OrbitPlane→ℝ}
    (qs:ContDiff ℝ ∞ q)(vs:ContDiff ℝ ∞ v)(hq0:0<q (0,0))(i:Fin 2)
    (gq:∀p,orbD i (normalizedOrbitDensity q) p=(if i=0 then p.1 else p.2)*g p)
    (hv:∀p,orbD i v p=(if i=0 then p.1 else p.2)*h p)
    {x:E₂}(hq:0<q (euclideanPlane x)):
    let Q:=normalizedOrbitDensity q∘euclideanPlane
    let V:=v∘euclideanPlane
    let ell:=fun x=>Real.log (Q x)-V x
    partialDeriv i ell x=x i*(g (euclideanPlane x)/Q x-h (euclideanPlane x)):=by
  intro Q V ell
  have hQ:partialDeriv i Q x=orbD i (normalizedOrbitDensity q) (euclideanPlane x):=
    plane_partial ((normalizedOrbitDensity_smooth qs).differentiable (by simp) _) i
  have hV:partialDeriv i V x=orbD i v (euclideanPlane x):=plane_partial (vs.differentiable (by simp) _) i
  have H:partialDeriv i ell x=partialDeriv i Q x/Q x-partialDeriv i V x:=by
    have hQQ:Q=densityNormalizedAt (q∘euclideanPlane) 0:=normalizedOrbitDensity_packed q
    change partialDeriv i (fun x=>Real.log (Q x)-V x) x=_
    rw [hQQ]
    exact (normalizedComplementaryLog_partial (qs.comp euclideanPlane.contDiff)
      (vs.comp euclideanPlane.contDiff) hq0 hq i).2
  rw [H,hQ,hV,gq,hv,euclideanPlane_apply]
  have hi:i=0∨i=1:=by omega
  have h10:(1:Fin 2)≠0:=by decide
  rcases hi with rfl|rfl <;> simp [h10] <;> ring

theorem cornerWindow_conformal_source (S:Space)(T:GlobalTwist S)(right north:Bool)
    {R:ℝ}(hR:0<R)(hRx:2*R<S.μ*Real.pi)(hRy:2*R≤1/4)
    (g h:OrbitPlane→ℝ)(gc:Continuous g)(hc:Continuous h)
    (gq:∀p,orbD 1 (normalizedOrbitDensity (cornerPhysicalDensityProfile S right north)) p=p.2*g p)
    (hv:∀p,orbD 1 (cornerPhysicalVLog S right north) p=p.2*h p):
    let q:=normalizedOrbitDensity (cornerPhysicalDensityProfile S right north)∘euclideanPlane
    let v:=cornerPhysicalVLog S right north∘euclideanPlane
    let ell:=fun x=>Real.log (q x)-v x
    let u:=S.a∘cornerPhysicalOrbit S right north∘euclideanPlane
    let Tkin:=twistEnergy S T∘cornerPhysicalOrbit S right north∘euclideanPlane
    let HLambda:=fun x=>g (euclideanPlane x)/q x-h (euclideanPlane x)
    ∃gx:OrbitPlane→ℝ,ContDiff ℝ ∞ gx∧DoublyEven gx∧
      (∀x∈ball (0:E₂) R,partialDeriv 0 v x=x 0*gx (euclideanPlane x))∧
      ContinuousOn HLambda (ball 0 R)∧(∀x∈ball (0:E₂) R,partialDeriv 1 ell x=x 1*HLambda x)∧
      (∀x∈ball (0:E₂) R,Δ u x=unitWindowConformalSource v ell Tkin (gx∘euclideanPlane) HLambda x):=by
  intro q v ell u Tkin HLambda
  let p:=cornerPhysicalDensityProfile S right north
  let V:=cornerPhysicalVLog S right north
  let qraw:=p∘euclideanPlane
  have ps:=cornerPhysicalDensityProfile_smooth S right north
  have vs:=cornerPhysicalVLog_smooth S right north
  have H:=cornerPhysical_signed_sigma_data S T right north hR hRx hRy
  have hq0:0<p (0,0):=H.density_positive 0 (by simp;positivity)
  have hqp(x:E₂)(hx:x∈ball 0 R):0<p (euclideanPlane x):=
    H.density_positive x (ball_subset_ball (by linarith) hx)
  have hq(x:E₂)(hx:x∈ball 0 R):0<q x:=div_pos (hqp x hx) hq0
  obtain ⟨gx,gxs,gxe,hgx⟩:=doublyEven_quotientX vs (cornerPhysicalVLog_even S right north)
  have hF:∀x∈ball (0:E₂) R,partialDeriv 0 v x=x 0*gx (euclideanPlane x):=by
    intro x _
    rw [show v=V∘euclideanPlane from rfl,plane_partial (vs.differentiable (by simp) _) 0,hgx]
    rfl
  have hLambdac:ContinuousOn HLambda (ball 0 R):=
    ((gc.comp euclideanPlane.continuous).continuousOn.div
      ((normalizedOrbitDensity_smooth ps).comp euclideanPlane.contDiff).continuous.continuousOn
        (fun x hx=>(hq x hx).ne')).sub (hc.comp euclideanPlane.continuous).continuousOn
  have hLambda:∀x∈ball (0:E₂) R,partialDeriv 1 ell x=x 1*HLambda x:=by
    intro x hx
    exact nearWindow_lambda_factor ps vs hq0 1 (by simpa using gq) (by simpa using hv) (hqp x hx)
  have hT:ContinuousOn Tkin (ball 0 R):=
    ((cornerPhysicalTwistEnergy_smooth S T right north).comp euclideanPlane.contDiff).continuous.continuousOn
  have hU:ContDiff ℝ ∞ u:=H.sigma_smooth
  refine ⟨gx,gxs,gxe,hF,hLambdac,hLambda,?_⟩
  exact normalizedWindowSigma_source hR false (ps.comp euclideanPlane.contDiff)
    (vs.comp euclideanPlane.contDiff) hq0 hU hT
      (gxs.continuous.comp euclideanPlane.continuous).continuousOn hLambdac H hF hLambda

theorem axisWindow_conformal_source (S:Space)(T:GlobalTwist S)(north:Bool)(c:ℝ)
    {R:ℝ}(hR:0<R)(hc:2*R<c)(hc':c+2*R<S.μ*Real.pi)(hRy:2*R≤1/4)
    (g h:OrbitPlane→ℝ)(gc:Continuous g)(hhc:Continuous h)
    (gq:∀p,orbD 0 (normalizedOrbitDensity (axisPhysicalDensityProfile S north c)) p=p.1*g p)
    (hv:∀p,orbD 0 (axisPhysicalVLog S north c) p=p.1*h p):
    let q:=normalizedOrbitDensity (axisPhysicalDensityProfile S north c)∘euclideanPlane
    let v:=axisPhysicalVLog S north c∘euclideanPlane
    let ell:=fun x=>Real.log (q x)-v x
    let u:=S.a∘axisPhysicalOrbit S north c∘euclideanPlane
    let Tkin:=twistEnergy S T∘axisPhysicalOrbit S north c∘euclideanPlane
    let HLambda:=fun x=>g (euclideanPlane x)/q x-h (euclideanPlane x)
    ContinuousOn HLambda (ball 0 R)∧(∀x∈ball (0:E₂) R,partialDeriv 0 ell x=x 0*HLambda x)∧
      (∀x∈ball (0:E₂) R,Δ u x=unitWindowConformalSource v ell Tkin HLambda (fun _=>0) x):=by
  intro q v ell u Tkin HLambda
  let p:=axisPhysicalDensityProfile S north c
  let V:=axisPhysicalVLog S north c
  have ps:=axisPhysicalDensityProfile_smooth S north c
  have vs:=axisPhysicalVLog_smooth S north c
  have H:=axisPhysical_signed_sigma_data S T north c hR hc hc' hRy
  have hq0:0<p (0,0):=H.density_positive 0 (by simp;positivity)
  have hqp(x:E₂)(hx:x∈ball 0 R):0<p (euclideanPlane x):=
    H.density_positive x (ball_subset_ball (by linarith) hx)
  have hq(x:E₂)(hx:x∈ball 0 R):0<q x:=div_pos (hqp x hx) hq0
  have hLambdac:ContinuousOn HLambda (ball 0 R):=
    ((gc.comp euclideanPlane.continuous).continuousOn.div
      ((normalizedOrbitDensity_smooth ps).comp euclideanPlane.contDiff).continuous.continuousOn
        (fun x hx=>(hq x hx).ne')).sub (hhc.comp euclideanPlane.continuous).continuousOn
  have hLambda:∀x∈ball (0:E₂) R,partialDeriv 0 ell x=x 0*HLambda x:=by
    intro x hx
    exact nearWindow_lambda_factor ps vs hq0 0 (by simpa using gq) (by simpa using hv) (hqp x hx)
  have hT:ContinuousOn Tkin (ball 0 R):=
    ((axisPhysicalTwistEnergy_smooth S T north c).comp euclideanPlane.contDiff).continuous.continuousOn
  have hU:ContDiff ℝ ∞ u:=H.sigma_smooth
  refine ⟨hLambdac,hLambda,?_⟩
  exact normalizedWindowSigma_source hR true (ps.comp euclideanPlane.contDiff)
    (vs.comp euclideanPlane.contDiff) hq0 hU hT hLambdac continuousOn_const H hLambda (fun _ _=>rfl)

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
