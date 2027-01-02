/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeAxisHorizonAxialProduct3
public import TruthMines.Results.KerrDeSitterUniqueness.NativeAwayAxisAxialBounds
public import TruthMines.Results.KerrDeSitterUniqueness.NativeAxisSuperharmonic
import all TruthMines.Results.KerrDeSitterUniqueness.NativeRelativeTwistAxis
import all TruthMines.Results.KerrDeSitterUniqueness.NativeAxisSuperharmonic
import Mathlib.Tactic

/-! The actual bounded twist correction in the axial upper
comparison. The drift inequality follows from the exact
relative-twist equation and a sum of squares. It is subsequently
pulled back to the physical radial product equation. No local
maximum absorption or uniform estimate for the axial log is
asserted here. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

def nativeAxialCorrection (S:Space)(T:GlobalTwist S)(north:Bool)(p:OrbitPlane):ℝ:=
  Real.log (1+(nativeAxisNormalizedTwist S T north p)^2)/2

def nativeAxialUpperLog (S:Space)(T:GlobalTwist S)(north:Bool)(p:OrbitPlane):ℝ:=
  Real.log (S.V p)+nativeAxialCorrection S T north p

theorem nativeAxialCorrection_bound (S:Space)(T:GlobalTwist S)(north:Bool)
    {B:ℝ}(_hB:0≤B){p:OrbitPlane}(hb:|nativeAxisNormalizedTwist S T north p|≤B):
    0≤nativeAxialCorrection S T north p∧nativeAxialCorrection S T north p≤Real.log (1+B^2)/2:=by
  unfold nativeAxialCorrection
  refine ⟨div_nonneg (Real.log_nonneg (by nlinarith [sq_nonneg (nativeAxisNormalizedTwist S T north p)])) (by norm_num),?_⟩
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Real.log_le_log (by positivity)
  have H:=pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs] at H
  linarith

theorem fixedSpin_axialCorrection_collar_bound {Λ J A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδ':δ<Real.pi/2):
    ∃C≥0,∀(S:Space)(T:GlobalTwist S),S.Λ=Λ→T.J=J→
      S.horizonAreaLeft≤A→S.horizonAreaRight≤A→
      ∀north:Bool,∀p∈relativeAxisCollar north δ,
        0≤nativeAxialCorrection S T north p∧nativeAxialCorrection S T north p≤C:=by
  obtain ⟨B,hB,hHb⟩:=fixedSpin_axisNormalizedTwist_collar_bound (A:=A) hΛ hJ hδ hδ'
  exact ⟨Real.log (1+B^2)/2,div_nonneg (Real.log_nonneg (by nlinarith [sq_nonneg B])) (by norm_num),
    fun S T hS hT hL hR north p hp=>
      nativeAxialCorrection_bound S T north hB (hHb S T hS hT hL hR north p hp)⟩

theorem nativeAxialCorrection_smoothAt (S:Space)(T:GlobalTwist S)(north:Bool)
    {p:OrbitPlane}(hp:p∈Exterior):
    ContDiffAt ℝ ∞ (nativeAxialCorrection S T north) p:=
  ((contDiffAt_const.add ((native_b_data S T north hp).pow 2)).log (by positivity)).div_const _

theorem nativeAxialUpperLog_smoothAt (S:Space)(T:GlobalTwist S)(north:Bool)
    {p:OrbitPlane}(hp:p∈Exterior):ContDiffAt ℝ ∞ (nativeAxialUpperLog S T north) p:=
  ((V_smooth S).contDiffAt.log (V_pos S hp).ne').add (nativeAxialCorrection_smoothAt S T north hp)

/-- The actual source identity for the upper comparison, with
the true physical gradient components. -/
theorem nativeAxialUpperLog_drift_identity (S:Space)(T:GlobalTwist S)(north:Bool)
    {p:OrbitPlane}(hp:p∈Exterior):
    let A:=actualTargetBackground S T
    let b:=nativeAxisNormalizedTwist S T north
    drift S.μ A.ρ (nativeAxialUpperLog S T north) p+targetPotential A p=
      2*(b p)^2/(1+(b p)^2)*targetPotential A p+
        ∑i:Fin 2,2*(((1-(b p)^2)*targetB S.μ A i p-
          2*b p*d S.μ i A.p p)/(1+(b p)^2))^2:=by
  let μ:=S.μ
  let A:=actualTargetBackground S T
  let b:=nativeAxisNormalizedTwist S T north
  let F:=fun w=>Real.log (1+(b w)^2)
  obtain ⟨ρs,ps,Ys,hρ,bs⟩:=actual_target_relative_data S T north hp
  have hP:drift μ A.ρ A.p p= -targetPotential A p-2*targetTwistEnergy μ A p:=
    (targetRelativeTwist_weighted_equation μ A (relativeAxisTwistValue T north)
      ρs ps Ys hρ (actualTargetBackground_equations S T hp)).1
  have hB:=nativeAxisNormalizedTwist_weighted_equation S T north hp
  have hD(i:Fin 2):d μ i b p=2*targetB μ A i p-2*b p*d μ i A.p p:=
    nativeAxisNormalizedTwist_gradient S T north hp i
  have Fs:ContDiffAt ℝ ∞ F p:=(contDiffAt_const.add (bs.pow 2)).log (by positivity)
  have hF:=drift_chain μ A.ρ (f:=b) (bs.of_le (by simp))
    (Eventually.of_forall square_log_deriv) (square_log_deriv₂ (b p))
  have hLog:nativeAxialUpperLog S T north=fun w=>(1/2:ℝ)*F w+A.p w:=by
    funext w
    unfold nativeAxialUpperLog nativeAxialCorrection F b
    rw [actual_target_p_eq_logV S T]
    ring
  change drift μ A.ρ (nativeAxialUpperLog S T north) p+targetPotential A p=_
  rw [hLog,drift_linear μ (1/2) A.ρ (Fs.of_le (by simp)) (ps.of_le (by simp)),hP]
  change drift μ A.ρ F p=_ at hF
  rw [hF,hB,targetTwistEnergy_eq_sum_B]
  unfold targetRelativeTwistCoefficient targetGradientDot
  rw [targetTwistEnergy_eq_sum_B,dot_eq_dsum μ]
  simp only [Fin.sum_univ_two,hD]
  field_simp [show (1+b p^2)≠0 by positivity]
  ring

theorem nativeAxialUpperLog_drift_ge (S:Space)(T:GlobalTwist S)(north:Bool)
    {p:OrbitPlane}(hp:p∈Exterior):
    drift S.μ (fun z=>S.U z*S.V z) (nativeAxialUpperLog S T north) p≥
      -S.Λ*Real.exp (2*S.a p):=by
  let A:=actualTargetBackground S T
  have H:=nativeAxialUpperLog_drift_identity S T north hp
  change drift S.μ A.ρ (nativeAxialUpperLog S T north) p+targetPotential A p=_ at H
  have hpot:targetPotential A p=S.Λ*Real.exp (2*S.a p):=by
    unfold targetPotential
    change S.Λ*Real.exp (2*((nativeRegularFields S T).conformalLogField p-
      (nativeRegularFields S T).logAxial p))=_
    unfold RegularTrialFields.conformalLogField
    congr 2
    change 2*((nativeRegularFields S T).logAxial p+S.a p-
      (nativeRegularFields S T).logAxial p)=2*S.a p
    ring
  have E:0≤2*(nativeAxisNormalizedTwist S T north p)^2/
      (1+(nativeAxisNormalizedTwist S T north p)^2)*targetPotential A p:=by
    rw [hpot]
    have :=S.Λ_pos
    positivity
  have N:0≤∑i:Fin 2,2*(((1-(nativeAxisNormalizedTwist S T north p)^2)*targetB S.μ A i p-
          2*nativeAxisNormalizedTwist S T north p*d S.μ i A.p p)/
          (1+(nativeAxisNormalizedTwist S T north p)^2))^2:=
    Finset.sum_nonneg (fun _ _=>by positivity)
  have J:0≤drift S.μ A.ρ (nativeAxialUpperLog S T north) p+targetPotential A p:=by
    rw [H];exact add_nonneg E N
  rw [hpot,show A.ρ=(fun z=>S.U z*S.V z) from nativeRegularFields_rho S T] at J
  linarith only [J]

/-- Product lower inequality from a true axial-log upper
comparison. All radial division uses positive radii. -/
theorem flatRadial_axial_super_equations (i j:Bool){q v:OrbitPlane→ℝ}{p:OrbitPlane}
    (qs:ContDiffAt ℝ 2 q p)(vs:ContDiffAt ℝ 2 v p)
    (hq:0<q p)(hx:i=true→0<p.1)(hy:j=true→0<p.2)(Q:ℝ)
    (hEq:drift 1 (fun z=>flatRadialWeight i j z*q z) (fun z=>v z+(if j then Real.log z.2 else 0)) p≥ -Q/2):
    flatRadialLaplacian i j v p+conformalDot 1 q v p/q p≥
      -Q/2-(if j then orbD 1 q p/(p.2*q p) else 0) ∧
    flatRadialLaplacian i j (fun z=>q z*v z) p≥
      flatRadialDivGradient i j v q p-q p*Q/2-flatRadialCoefficientY j p*orbD 1 q p:=by
  rw [flatRadialWeight_axialLog_drift i j (qs.differentiableAt (by norm_num)) vs hq hx hy] at hEq
  refine ⟨by linarith only [hEq],?_⟩
  rw [flatRadialLaplacian_product i j qs vs,flatRadialDivGradient_eq i j qs (vs.differentiableAt (by norm_num))]
  have E:q p*(if j then orbD 1 q p/(p.2*q p) else 0)=flatRadialCoefficientY j p*orbD 1 q p:=by
    cases j
    · simp [flatRadialCoefficientY]
    · simp only [ite_true,flatRadialCoefficientY]
      field_simp [(hy rfl).ne',hq.ne']
  have H:=mul_le_mul_of_nonneg_left hEq hq.le
  have J:q p*(conformalDot 1 q v p/q p)=conformalDot 1 q v p:=by field_simp [hq.ne']
  rw [mul_add,mul_add,J,E] at H
  linarith only [H]

def unitPhysicalVPlus (S:Space)(T:GlobalTwist S)(i right north:Bool)(c:ℝ)(p:OrbitPlane):ℝ:=
  unitPhysicalVLog S i true right north c 0 p+
    nativeAxialCorrection S T north (unitPhysicalChart S i true right north c 0 p)

/-- Literal physical upper comparison on both the corner and
ordinary polar charts. The original q is not changed. -/
theorem unitPhysical_upper_axial_equations (S:Space)(T:GlobalTwist S)(i right north:Bool)(c:ℝ)
    {p:OrbitPlane}(hp:unitPhysicalChart S i true right north c 0 p∈Exterior)
    (hx:i=true→0<p.1)(hy:0<p.2):
    let A:=unitPhysicalChart S i true right north c 0
    let q:=unitPhysicalQ S i true right north c 0
    let v:=unitPhysicalVPlus S T i right north c
    let Q:=2*S.Λ*Real.exp (2*S.a (A p))
    flatRadialLaplacian i true v p+conformalDot 1 q v p/q p≥
      -Q/2-orbD 1 q p/(p.2*q p) ∧
    flatRadialLaplacian i true (fun z=>q z*v z) p≥
      flatRadialDivGradient i true v q p-q p*Q/2-flatRadialCoefficientY true p*orbD 1 q p:=by
  let A:=unitPhysicalChart S i true right north c 0
  let q:=unitPhysicalQ S i true right north c 0
  let v:=unitPhysicalVPlus S T i right north c
  let Q:=2*S.Λ*Real.exp (2*S.a (A p))
  let ρ:=fun z=>S.U z*S.V z
  let P:=nativeAxialUpperLog S T north
  have As:=unitPhysicalChart_smooth S i true right north c 0
  have ρs:ContDiff ℝ ∞ ρ:=(U_smooth S).mul (V_smooth S)
  have Ps:ContDiffAt ℝ 2 P (A p):=(nativeAxialUpperLog_smoothAt S T north hp).of_le (by simp)
  have qs:ContDiffAt ℝ 2 q p:=(unitPhysicalQ_smooth S i true right north c 0).contDiffAt.of_le (by simp)
  have qp:=unitPhysicalQ_pos S i true right north c 0 hp hx (fun _=>hy)
  have vs0:ContDiffAt ℝ 2 (unitPhysicalVLog S i true right north c 0) p:=
    ((unitPhysicalAxialFactor_smooth S i true right north c 0).contDiffAt.of_le (by simp)).log
      (unitPhysicalAxialFactor_pos S i true right north c 0 hp (fun _=>hy)).ne'
  have vs:ContDiffAt ℝ 2 v p:=vs0.add
    (((nativeAxialCorrection_smoothAt S T north hp).of_le (by simp : (2:ℕ∞)≤∞)).comp p
      (As.contDiffAt.of_le (by simp)))
  have hRad:(fun z=>flatRadialWeight i true z*q z)=ρ∘A:=funext (unitPhysicalQ_radius S i true right north c 0)
  have hDom:∀ᶠ z in 𝓝 p,A z∈Exterior:=
    As.continuous.continuousAt.tendsto.eventually
      ((isOpen_Ioo.prod isOpen_Ioo : IsOpen Exterior).mem_nhds hp)
  have hyN:∀ᶠ z:OrbitPlane in 𝓝 p,0<z.2:=
    continuous_snd.continuousAt.tendsto.eventually (Ioi_mem_nhds hy)
  have hVg:P∘A=ᶠ[𝓝 p]fun z=>v z+Real.log z.2:=by
    filter_upwards [hDom,hyN] with z hz hyz
    have H:=unitPhysicalVLog_relation S i true right north c 0 hz (fun _=>hyz)
    unfold P v nativeAxialUpperLog unitPhysicalVPlus
    change Real.log (S.V (A z))+nativeAxialCorrection S T north (A z)=_
    simp only [ite_true] at H
    rw [H]
    ring
  have hVS:ContDiffAt ℝ 2 (fun z=>v z+Real.log z.2) p:=vs.add (contDiff_snd.contDiffAt.log hy.ne')
  have hρpos:0<(ρ∘A) p:=mul_pos (U_pos S hp) (V_pos S hp)
  have hρd:DifferentiableAt ℝ (ρ∘A) p:=(ρs.comp As).differentiable (by simp) p
  have hV:=unitPhysicalChart_drift S i true right north c 0 (ρs.differentiable (by simp) _) Ps
  change drift 1 (ρ∘A) (P∘A) p=drift S.μ ρ P (A p) at hV
  rw [drift_germ_eq 1 hρd hρpos.ne' (Ps.comp p (As.contDiffAt.of_le (by simp))) hVS hVg,←hRad] at hV
  have hI:drift 1 (fun z=>flatRadialWeight i true z*q z) (fun z=>v z+Real.log z.2) p≥ -Q/2:=by
    rw [hV]
    have H:=nativeAxialUpperLog_drift_ge S T north hp
    dsimp [Q]
    linarith only [H]
  exact flatRadial_axial_super_equations i true qs vs qp hx (fun _=>hy) Q (by simpa using hI)

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
