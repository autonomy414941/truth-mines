/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeRelativeTwistEquations
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.NativeTwistRange
public import TruthMines.Results.KerrDeSitterUniqueness.NativeRegularRouthian

/-! # The genuine regular relative twist at either axis

The chosen regular twist profile is the existing global
Y=referenceTwist+sin^4(y) W representation. Factoring its reference
term by (1-cos y)^2 or (1+cos y)^2 gives a smooth expression for the
normalized twist on the collar of the corresponding axis (not
across the opposite axis). It agrees exactly with
(Y-Y_axis)/V^2 off the axis, is zero at the axis, and retains the
true reflected horizon symmetry. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- True denotes the north axis (y=0), false the south axis. -/
def relativeAxisSign (north:Bool):ℝ:=if north then 1 else -1

def relativeAxisTwistValue {S:Space}(T:GlobalTwist S)(north:Bool):ℝ:=
  -4*T.J*relativeAxisSign north

/-- A smooth-on-the-collar extension of the actual axial twist
quotient. The opposite axis is deliberately not included in its
regularity theorem. -/
def nativeAxisNormalizedTwist (S:Space)(T:GlobalTwist S)(north:Bool)(z:OrbitPlane):ℝ:=
  (2*T.J*(1-relativeAxisSign north*Real.cos z.2)*(Real.cos z.2+2*relativeAxisSign north)/
      (1+relativeAxisSign north*Real.cos z.2)+
    (Real.sin z.2)^2*(nativeRegularFields S T).W z)/(S.v₀ z)^2

theorem nativeAxisNormalizedTwist_eq_quotient (S:Space)(T:GlobalTwist S)(north:Bool)
    {z:OrbitPlane} (hv:S.v₀ z≠0)(hs:Real.sin z.2≠0):
    nativeAxisNormalizedTwist S T north z=
      (T.Y z-relativeAxisTwistValue T north)/(S.V z)^2:=by
  let k:=relativeAxisSign north
  let C:=Real.cos z.2
  have ht:Real.sin z.2^2=(1-k*C)*(1+k*C):=by
    cases north <;> simp [k,C,relativeAxisSign] <;> nlinarith [Real.sin_sq_add_cos_sq z.2]
  have h1:1-k*C≠0:=by
    intro h
    apply pow_ne_zero 2 hs
    rw [ht,h,zero_mul]
  have h2:1+k*C≠0:=by
    intro h
    apply pow_ne_zero 2 hs
    rw [ht,h,mul_zero]
  have hY:T.Y z=referenceTwist T.J z+(Real.sin z.2)^4*(nativeRegularFields S T).W z:=
    congrFun (nativeRegularFields_twist S T).symm z
  have href:referenceTwist T.J z-relativeAxisTwistValue T north=
      2*T.J*(1-k*C)^2*(C+2*k):=by
    cases north <;> simp [referenceTwist,relativeAxisTwistValue,k,C,relativeAxisSign] <;> ring
  have hnum:T.Y z-relativeAxisTwistValue T north=
      2*T.J*(1-k*C)^2*(C+2*k)+(Real.sin z.2)^4*(nativeRegularFields S T).W z:=by
    linarith only [hY,href]
  unfold nativeAxisNormalizedTwist
  rw [hnum,TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V,mul_pow]
  change ((2*T.J*(1-k*C)*(C+2*k)/(1+k*C)+(Real.sin z.2)^2*(nativeRegularFields S T).W z)/(S.v₀ z)^2)=_
  rw [show Real.sin z.2^4=(Real.sin z.2^2)^2 by ring,ht]
  field_simp [h1,h2,hv]

theorem nativeAxisNormalizedTwist_axis (S:Space)(T:GlobalTwist S)(north:Bool)(x:ℝ):
    nativeAxisNormalizedTwist S T north (x,if north then 0 else Real.pi)=0:=by
  cases north <;> simp [nativeAxisNormalizedTwist,relativeAxisSign]

theorem nativeAxisNormalizedTwist_smoothAt (S:Space)(T:GlobalTwist S)(north:Bool)
    {z:OrbitPlane}(hv:S.v₀ z≠0)(hd:1+relativeAxisSign north*Real.cos z.2≠0):
    ContDiffAt ℝ ∞ (nativeAxisNormalizedTwist S T north) z:=by
  let k:=relativeAxisSign north
  have cs:ContDiffAt ℝ ∞ (fun w:OrbitPlane=>Real.cos w.2) z:=(Real.contDiff_cos.comp contDiff_snd).contDiffAt
  have ss:ContDiffAt ℝ ∞ (fun w:OrbitPlane=>Real.sin w.2) z:=(Real.contDiff_sin.comp contDiff_snd).contDiffAt
  have W:ContDiffAt ℝ ∞ (nativeRegularFields S T).W z:=(nativeRegularFields S T).W_smooth.contDiffAt
  have d:ContDiffAt ℝ ∞ (fun w:OrbitPlane=>1+k*Real.cos w.2) z:=contDiffAt_const.add (contDiffAt_const.mul cs)
  have a:ContDiffAt ℝ ∞ (fun w:OrbitPlane=>2*T.J*(1-k*Real.cos w.2)*(Real.cos w.2+2*k)) z:=
    (contDiffAt_const.mul (contDiffAt_const.sub (contDiffAt_const.mul cs))).mul (cs.add contDiffAt_const)
  exact ((a.div d hd).add ((ss.pow 2).mul W)).div (S.v₀_smooth.contDiffAt.pow 2) (pow_ne_zero _ hv)

theorem nativeAxisNormalizedTwist_reflected (S:Space)(T:GlobalTwist S)(north:Bool):
    IsReflectedEven2D (nativeAxisNormalizedTwist S T north):=by
  intro x y
  have A:=S.v₀_reflected x y
  have B:=(nativeRegularFields S T).W_reflected x y
  simp [nativeAxisNormalizedTwist,A.1,A.2.1,A.2.2.1,A.2.2.2,B.1,B.2.1,B.2.2.1,B.2.2.2,
    Real.cos_sub,Real.sin_sub]

private theorem native_axis_denom_nonzero (north:Bool){y:ℝ}(hy:y∈Ioo 0 Real.pi):
    1+relativeAxisSign north*Real.cos y≠0:=by
  have H:Real.sin y^2=(1-relativeAxisSign north*Real.cos y)*(1+relativeAxisSign north*Real.cos y):=by
    cases north <;> simp [relativeAxisSign] <;> nlinarith [Real.sin_sq_add_cos_sq y]
  intro h
  exact (pow_ne_zero 2 (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2).ne') (by rw [H,h,mul_zero])

private theorem actual_target_p_eq_logV (S:Space)(T:GlobalTwist S):
    (actualTargetBackground S T).p=fun z=>Real.log (S.V z):=by
  change (nativeRegularFields S T).logAxial=_
  unfold RegularTrialFields.logAxial
  rw [nativeRegularFields_axial]

private theorem actual_target_ρ_eq (S:Space)(T:GlobalTwist S):
    (actualTargetBackground S T).ρ=fun z=>S.U z*S.V z:=nativeRegularFields_rho S T

theorem nativeAxisNormalizedTwist_eq_target (S:Space)(T:GlobalTwist S)(north:Bool)
    {z:OrbitPlane}(hz:z∈Exterior):
    nativeAxisNormalizedTwist S T north z=
      targetRelativeTwist (actualTargetBackground S T) (relativeAxisTwistValue T north) z:=by
  have hz' : z∈closedOrbitRect2:=⟨Ioo_subset_Icc_self hz.1,Ioo_subset_Icc_self hz.2⟩
  rw [nativeAxisNormalizedTwist_eq_quotient S T north (S.quotient_pos z hz').2.ne'
    (Real.sin_pos_of_pos_of_lt_pi hz.2.1 hz.2.2).ne']
  unfold targetRelativeTwist
  rw [actual_target_p_eq_logV]
  change (_-_) / (S.V z)^2=(T.Y z-_)*Real.exp (-2*Real.log (S.V z))
  rw [show -2*Real.log (S.V z)= -(Real.log (S.V z)+Real.log (S.V z)) by ring,Real.exp_neg,
    Real.exp_add,Real.exp_log (V_pos S hz)]
  ring

private theorem drift_germ_eq (μ:ℝ){ρ f g:OrbitPlane→ℝ}{z:OrbitPlane}
    (hρ:DifferentiableAt ℝ ρ z)(hρ0:ρ z≠0)(hf:ContDiffAt ℝ 2 f z)(hg:ContDiffAt ℝ 2 g z)
    (H:f=ᶠ[𝓝 z]g):drift μ ρ f z=drift μ ρ g z:=by
  apply mul_left_cancel₀ hρ0
  rw [←div_eq_drift μ hρ hf hρ0,←div_eq_drift μ hρ hg hρ0]
  exact conformalDiv_germ_congr μ ρ H

private theorem nativeAxisNormalizedTwist_germ (S:Space)(T:GlobalTwist S)(north:Bool)
    {z:OrbitPlane}(hz:z∈Exterior):
    nativeAxisNormalizedTwist S T north=ᶠ[𝓝 z]
      targetRelativeTwist (actualTargetBackground S T) (relativeAxisTwistValue T north):=by
  filter_upwards [(isOpen_Ioo.prod isOpen_Ioo : IsOpen Exterior).mem_nhds hz] with p hp
  exact nativeAxisNormalizedTwist_eq_target S T north hp

private theorem actual_target_relative_data (S:Space)(T:GlobalTwist S)(north:Bool)
    {z:OrbitPlane}(hz:z∈Exterior):
    let A:=actualTargetBackground S T
    ContDiffAt ℝ ∞ A.ρ z∧ContDiffAt ℝ ∞ A.p z∧ContDiffAt ℝ ∞ A.Y z∧
      0<A.ρ z∧ContDiffAt ℝ ∞ (nativeAxisNormalizedTwist S T north) z:=by
  let F:=nativeRegularFields S T
  let A:=actualTargetBackground S T
  have hO:IsOpen Exterior:=isOpen_Ioo.prod isOpen_Ioo
  have hz':z∈closedOrbitRect2:=⟨Ioo_subset_Icc_self hz.1,Ioo_subset_Icc_self hz.2⟩
  refine ⟨F.rho_smooth.contDiffAt,F.logAxial_smoothOn.contDiffAt (hO.mem_nhds hz),
    T.smooth.contDiffAt,?_,nativeAxisNormalizedTwist_smoothAt S T north
      (S.quotient_pos z hz').2.ne' (native_axis_denom_nonzero north hz.2)⟩
  rw [actual_target_ρ_eq]
  exact mul_pos (U_pos S hz) (V_pos S hz)

/-- The actual weighted relative twist equation (2.2), including
the same regular field that is smooth across its own axis. -/
theorem nativeAxisNormalizedTwist_weighted_equation (S:Space)(T:GlobalTwist S)(north:Bool)
    {z:OrbitPlane}(hz:z∈Exterior):
    let A:=actualTargetBackground S T
    drift S.μ A.ρ (nativeAxisNormalizedTwist S T north) z=
      targetRelativeTwistCoefficient S.μ A z*nativeAxisNormalizedTwist S T north z:=by
  let A:=actualTargetBackground S T
  let b:=nativeAxisNormalizedTwist S T north
  let b':=targetRelativeTwist A (relativeAxisTwistValue T north)
  obtain ⟨ρs,ps,Ys,hρ,bs⟩:=actual_target_relative_data S T north hz
  have H:b=ᶠ[𝓝 z]b':=nativeAxisNormalizedTwist_germ S T north hz
  have bs':ContDiffAt ℝ ∞ b' z:=targetRelativeTwist_smoothAt A _ ps Ys
  change drift S.μ A.ρ b z=targetRelativeTwistCoefficient S.μ A z*b z
  rw [drift_germ_eq S.μ (ρs.differentiableAt (by simp)) hρ.ne' (bs.of_le (by simp)) (bs'.of_le (by simp)) H,
    (targetRelativeTwist_weighted_equation S.μ A _ ρs ps Ys hρ (actualTargetBackground_equations S T hz)).2]
  rw [H.self_of_nhds]

theorem nativeAxisNormalizedTwist_divergence (S:Space)(T:GlobalTwist S)(north:Bool)
    {z:OrbitPlane}(hz:z∈Exterior):
    let A:=actualTargetBackground S T
    conformalDiv S.μ A.ρ (nativeAxisNormalizedTwist S T north) z=
      A.ρ z*nativeAxisNormalizedTwist S T north z*targetRelativeTwistCoefficient S.μ A z:=by
  let A:=actualTargetBackground S T
  let b:=nativeAxisNormalizedTwist S T north
  obtain ⟨ρs,ps,Ys,hρ,bs⟩:=actual_target_relative_data S T north hz
  change conformalDiv S.μ A.ρ b z=_
  rw [div_eq_drift S.μ (ρs.differentiableAt (by simp)) (bs.of_le (by simp)) hρ.ne',
    nativeAxisNormalizedTwist_weighted_equation S T north hz]
  ring

/-- The exact physical completed-square identity (2.4) for the
regular axis-normalized field, not a substitute boundary datum. -/
theorem nativeAxisNormalizedTwist_square_identity (S:Space)(T:GlobalTwist S)(north:Bool)
    {z:OrbitPlane}(hz:z∈Exterior):
    let A:=actualTargetBackground S T
    let b:=nativeAxisNormalizedTwist S T north
    drift S.μ A.ρ (fun w=>(b w)^2) z-4*targetTwistEnergy S.μ A z=
      (∑i:Fin 2,(d S.μ i b z-2*b z*d S.μ i A.p z)^2)+
      2*(b z)^2*(2*targetPotential A z+4*targetTwistEnergy S.μ A z):=by
  let A:=actualTargetBackground S T
  let b:=nativeAxisNormalizedTwist S T north
  let b':=targetRelativeTwist A (relativeAxisTwistValue T north)
  obtain ⟨ρs,ps,Ys,hρ,bs⟩:=actual_target_relative_data S T north hz
  have H:b=ᶠ[𝓝 z]b':=nativeAxisNormalizedTwist_germ S T north hz
  have bs':ContDiffAt ℝ ∞ b' z:=targetRelativeTwist_smoothAt A _ ps Ys
  have H₂:(fun w=>(b w)^2)=ᶠ[𝓝 z](fun w=>(b' w)^2):=H.mono fun _ h=>congrArg (·^2) h
  have hd(i:Fin 2):d S.μ i b z=d S.μ i b' z:=d_local_eq S.μ i H
  change drift S.μ A.ρ (fun w=>(b w)^2) z-4*targetTwistEnergy S.μ A z=
    (∑i:Fin 2,(d S.μ i b z-2*b z*d S.μ i A.p z)^2)+
      2*(b z)^2*(2*targetPotential A z+4*targetTwistEnergy S.μ A z)
  rw [drift_germ_eq S.μ (ρs.differentiableAt (by simp)) hρ.ne'
    ((bs.pow 2).of_le (by simp)) ((bs'.pow 2).of_le (by simp)) H₂]
  simp only [hd,H.self_of_nhds]
  exact targetRelativeTwist_square_identity S.μ A _ ρs ps Ys hρ (actualTargetBackground_equations S T hz)

/-- The sign consequence of the same true square identity. -/
theorem nativeAxisNormalizedTwist_square_ge (S:Space)(T:GlobalTwist S)(north:Bool)
    {z:OrbitPlane}(hz:z∈Exterior):
    let A:=actualTargetBackground S T
    4*targetTwistEnergy S.μ A z≤drift S.μ A.ρ (fun w=>(nativeAxisNormalizedTwist S T north w)^2) z:=by
  let A:=actualTargetBackground S T
  let b:=nativeAxisNormalizedTwist S T north
  have H:=nativeAxisNormalizedTwist_square_identity S T north hz
  have T0:0≤targetTwistEnergy S.μ A z:=by
    rw [targetTwistEnergy_eq_sum_B]
    exact Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have q0:0≤targetPotential A z:=mul_nonneg S.Λ_pos.le (Real.exp_pos _).le
  have G:0≤∑i:Fin 2,(d S.μ i b z-2*b z*d S.μ i A.p z)^2:=
    Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have G':0≤2*(b z)^2*(2*targetPotential A z+4*targetTwistEnergy S.μ A z):=by positivity
  change 4*targetTwistEnergy S.μ A z≤drift S.μ A.ρ (fun w=>(b w)^2) z
  change drift S.μ A.ρ (fun w=>(b w)^2) z-4*targetTwistEnergy S.μ A z=_ at H
  linarith

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
