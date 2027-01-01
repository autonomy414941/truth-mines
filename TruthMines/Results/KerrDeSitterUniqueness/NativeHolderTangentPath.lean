/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderBaseZero
public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderAffineFamily
public import TruthMines.Results.KerrDeSitterUniqueness.NativeFixedCornerKernel
import Mathlib.Tactic

/-! # The actual affine smooth tangent path

The smooth trial family and the native high-order Holder affine path
have the same coefficients, moving modulus, and the four scalar
boundary rows. The raw target and trial target are compared on the
open interior, rather than identified at a boundary logarithm.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 350000
set_option maxHeartbeats 700000
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology BigOperators Matrix
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces
open TruthMines.Results.KerrDeSitterUniqueness.RegularTrialFields

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem residualAt_eqOn (μ:ℝ){U:Set OrbitPlane}(ho:IsOpen U){A G:TargetBackground}
    (hρ:EqOn A.ρ G.ρ U)(hp:EqOn A.p G.p U)(hq:EqOn A.q G.q U)
    (hY:EqOn A.Y G.Y U)(hΛ:A.Λ=G.Λ){z:OrbitPlane}(hz:z∈U)(k:Fin 4):
    residualAt μ A k z=residualAt μ G k z:=by
  have B0(i:Fin 2):EqOn (targetB μ A i) (targetB μ G i) U:=by
    intro q hq'
    unfold targetB
    rw [hp hq',d_eqOn μ i ho hY hq']
  have L0:EqOn (targetPotential A) (targetPotential G) U:=by
    intro q hq'
    unfold targetPotential
    rw [hΛ,hp hq',hq hq']
  have D0(i:Fin 2):d μ i (fun q=>A.ρ q*d μ i A.p q) z=d μ i (fun q=>G.ρ q*d μ i G.p q) z:=
    d_eqOn μ i ho (fun q h=>by rw [hρ h,d_eqOn μ i ho hp h]) hz
  have D1(i:Fin 2):d μ i (fun q=>A.ρ q*targetB μ A i q) z=d μ i (fun q=>G.ρ q*targetB μ G i q) z:=
    d_eqOn μ i ho (fun q h=>by rw [hρ h,B0 i h]) hz
  unfold residualAt targetDivergence
  simp only [D0,D1,B0 _ hz,L0 hz,hρ hz,d_eqOn μ _ ho hp hz,
    laplacian_eqOn μ ho hρ hz,laplacian_eqOn μ ho hq hz]

namespace JointRegularFamily

variable (F:JointRegularFamily)

/-- Equality of the actual raw residuals on the open interior; both
logarithms are differentiated only where the polar sine is positive. -/
theorem rawResidual_trial_eq (hrefl:F.ReflectedFamily)(μ₀ Λ J t:ℝ)
    {p:OrbitPlane}(hp:p∈Exterior)(k:Fin 4):
    F.rawResidual μ₀ Λ J k (t,p)=
      residualAt (μ₀/F.scale t) ((F.rawTrial hrefl t).trialTarget Λ J) k p:=by
  let A:=(F.rawTarget Λ J).slice t
  let G:=(F.rawTrial hrefl t).trialTarget Λ J
  have hρ:EqOn A.ρ G.ρ Exterior:=fun q _=>by rfl
  have hh:EqOn A.p G.p Exterior:=by
    intro q hq
    change Real.log (Real.sin q.2)+F.a (t,q)=
      Real.log (Real.sin q.2*Real.exp (F.a (t,q)))
    rw [Real.log_mul (Real.sin_pos_of_pos_of_lt_pi hq.2.1 hq.2.2).ne' (Real.exp_ne_zero _),Real.log_exp]
  have hq:EqOn A.q G.q Exterior:=by
    intro q hq'
    change Real.log (Real.sin q.2)+F.a (t,q)+F.b (t,q)=
      Real.log (Real.sin q.2*Real.exp (F.a (t,q)))+F.b (t,q)
    exact congrArg (fun r:ℝ=>r+F.b (t,q)) (hh hq')
  have hY:EqOn A.Y G.Y Exterior:=fun q _=>by rfl
  exact residualAt_eqOn (μ₀/F.scale t) (isOpen_Ioo.prod isOpen_Ioo) hρ hh hq hY rfl hp k

end JointRegularFamily
end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
namespace TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients

variable {m:ℕ}{α:ℝ≥0}
local notation "X" => EvenPeriodic2 (m+2) α

variable (ha:α≤1)(S:Space)(T:GlobalTwist S)(v:Fin 4→EvenPeriodic2 (m+2) α)
  (vs:∀i,ContDiff ℝ ∞ (v i:OrbitPlane→ℝ))(dk:ℝ)

theorem nativeHolderPath_trial (t:ℝ):
    let F:=nativeAffineFamily S T v vs dk
    trialHolderCoefficients (m:=m) ha (F.rawTrial (nativeAffineFamily_reflected S T v vs dk) t)=
      nativeHolderFields (n:=m+2) ha S T+t•v:=by
  let F:=nativeAffineFamily S T v vs dk
  let R:=F.rawTrial (nativeAffineFamily_reflected S T v vs dk) t
  obtain ⟨r,a,b,w⟩:=trialHolderCoefficients_eq (m:=m) ha R
  funext j
  apply EvenPeriodic2.ext
  intro p
  obtain ⟨hr,hA,hb,hw,_⟩:=nativeAffineFamily_holder_path (n:=m+2) ha S T v vs dk t p
  fin_cases j
  · change trialHolderCoefficients (m:=m) ha R 0 p=_
    rw [show trialHolderCoefficients (m:=m) ha R 0 p=R.r p from congrFun r p]
    exact hr
  · change trialHolderCoefficients (m:=m) ha R 1 p=_
    rw [show trialHolderCoefficients (m:=m) ha R 1 p=R.a p from congrFun a p]
    exact hA
  · change trialHolderCoefficients (m:=m) ha R 2 p=_
    rw [show trialHolderCoefficients (m:=m) ha R 2 p=R.b p from congrFun b p]
    exact hb
  · change trialHolderCoefficients (m:=m) ha R 3 p=_
    rw [show trialHolderCoefficients (m:=m) ha R 3 p=R.W p from congrFun w p]
    exact hw

theorem nativeHolderPath_inverseModulus (t:ℝ):
    (S.μ/(nativeAffineFamily S T v vs dk).scale t)⁻¹=S.μ⁻¹+t*dk:=by
  have hμ:S.μ≠0:=S.μ_pos.ne'
  have H:(nativeAffineFamily S T v vs dk).scale t=S.μ*(S.μ⁻¹+t*dk):=by
    change 1+S.μ*dk*t=_
    field_simp [hμ]
  rw [H]
  have e:S.μ/(S.μ*(S.μ⁻¹+t*dk))=(S.μ⁻¹+t*dk)⁻¹:=by
    by_cases hz:S.μ⁻¹+t*dk=0
    · simp [hz]
    · field_simp [hμ,hz]
  rw [e,inv_inv]

/-- The same four regular residual rows, along the actual affine
Holder path and the actual smooth trial path. -/
theorem nativeHolderPath_regular_eval (hα:0<α)(t:ℝ){p:OrbitPlane}(hp:p∈Exterior)(j:Fin 4):
    let F:=nativeAffineFamily S T v vs dk
    holderRegularResidual (m:=m) hα ha S.Λ T.J
      (nativeHolderFields (n:=m+2) ha S T+t•v,S.μ⁻¹+t*dk) j p=
      (F.rawTrial (nativeAffineFamily_reflected S T v vs dk) t).regularTrialRow
        (S.μ/F.scale t) S.Λ T.J j p:=by
  let F:=nativeAffineFamily S T v vs dk
  let R:=F.rawTrial (nativeAffineFamily_reflected S T v vs dk) t
  rw [←nativeHolderPath_trial (m:=m) ha S T v vs dk t,
    ←nativeHolderPath_inverseModulus (m:=m) S T v vs dk t]
  exact holderRegularResidual_eval_trial (m:=m) hα ha R (S.μ/F.scale t) S.Λ T.J hp j

/-- All scalar boundary rows evaluate to the actual raw geometric
boundary functions, along the same affine path. -/
theorem nativeHolderPath_boundary_eval (t:ℝ):
    let F:=nativeAffineFamily S T v vs dk
    let u₀:Fin 4→X:=nativeHolderFields (n:=m+2) ha S T
    let u:Fin 4→X:=u₀+t•v
    holderBoundaryRows ha (u₀ 0) (u,S.horizonAreaLeft) 0=F.rawAxisDefect (Real.pi/2) 0 t∧
    holderBoundaryRows ha (u₀ 0) (u,S.horizonAreaLeft) 1=F.rawAxisDefect (Real.pi/2) Real.pi t∧
    holderBoundaryRows ha (u₀ 0) (u,S.horizonAreaLeft) 2=F.rawNormalization (nativeRegularFields S T).r t∧
    holderBoundaryRows ha (u₀ 0) (u,S.horizonAreaLeft) 3=F.rawArea 0 t-S.horizonAreaLeft:=by
  let F:=nativeAffineFamily S T v vs dk
  let u₀:Fin 4→X:=nativeHolderFields (n:=m+2) ha S T
  let u:Fin 4→X:=u₀+t•v
  have eq (p:OrbitPlane):F.r (t,p)=u 0 p∧F.a (t,p)=u 1 p∧F.b (t,p)=u 2 p:=
    let H:=nativeAffineFamily_holder_path (n:=m+2) ha S T v vs dk t p
    ⟨H.1,H.2.1,H.2.2.1⟩
  have h0:=eq (Real.pi/2,0)
  have h1:=eq (Real.pi/2,Real.pi)
  change holderBoundaryRows ha (u₀ 0) (u,S.horizonAreaLeft) 0=_∧
    holderBoundaryRows ha (u₀ 0) (u,S.horizonAreaLeft) 1=_∧
    holderBoundaryRows ha (u₀ 0) (u,S.horizonAreaLeft) 2=_∧
    holderBoundaryRows ha (u₀ 0) (u,S.horizonAreaLeft) 3=_
  refine ⟨?_,?_,?_,?_⟩
  · simp only [holderBoundaryRows,Matrix.cons_val_zero,evenEval_apply,EvenPeriodic2.sub_apply]
    exact congrArg₂ (·-·) h0.2.1.symm h0.2.2.symm
  · simp only [holderBoundaryRows,Matrix.cons_val_one,Matrix.cons_val_zero,evenEval_apply,EvenPeriodic2.sub_apply]
    exact congrArg₂ (·-·) h1.2.1.symm h1.2.2.symm
  · change rectangleIntegralCLM (u 0-u₀ 0)=F.rawNormalization (nativeRegularFields S T).r t
    rw [rectangleIntegralCLM_apply]
    apply setIntegral_congr_fun (show MeasurableSet closedOrbitRect2 from measurableSet_Icc.prod measurableSet_Icc)
    intro p _
    rw [EvenPeriodic2.sub_apply,←(eq p).1,(nativeHolderFields_values (n:=m+2) ha S T p).1]
  · change holderHorizonArea ha 0 (u 1) (u 2)-S.horizonAreaLeft=F.rawArea 0 t-S.horizonAreaLeft
    rw [holderHorizonArea_apply]
    unfold JointRegularFamily.rawArea
    congr 2

end HolderCoefficients
end TruthMines.Results.KerrDeSitterUniqueness
