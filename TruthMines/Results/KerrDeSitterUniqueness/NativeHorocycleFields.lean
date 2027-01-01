/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeTargetHorocycleEquations
public import TruthMines.Results.KerrDeSitterUniqueness.NativeRelativeTwistCollar
import Mathlib.Tactic

/-! # The actual smooth horocycle and own-axis twist square

The horocycle product is smooth at both polar axes: near either
one, use that axis's already regular normalized twist. The
individual square quotient is regular on its own collar only.
The literal interior equations then transfer by equality of
germs, retaining the true vanishing density on the rods. -/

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

def nativeHorocycleProduct (S:Space)(T:GlobalTwist S)(z:OrbitPlane):ℝ:=
  (T.Y z-relativeAxisTwistValue T true)*(T.Y z-relativeAxisTwistValue T false)/(S.V z)^2

def nativeHorocycle (S:Space)(T:GlobalTwist S)(z:OrbitPlane):ℝ:=
  (S.V z)^2+nativeHorocycleProduct S T z

def nativeTwistSquarePotential (S:Space)(T:GlobalTwist S)(north:Bool)(z:OrbitPlane):ℝ:=
  (T.Y z-relativeAxisTwistValue T north)^2/(S.V z)^2

theorem nativeAxisNormalizedTwist_quotient_at_regular_side (S:Space)(T:GlobalTwist S)(north:Bool)
    {z:OrbitPlane}(hd:1+relativeAxisSign north*Real.cos z.2≠0):
    nativeAxisNormalizedTwist S T north z=
      (T.Y z-relativeAxisTwistValue T north)/(S.V z)^2:=by
  by_cases hs:Real.sin z.2=0
  · have H:(Real.cos z.2-1)*(Real.cos z.2+1)=0:=by nlinarith [Real.sin_sq_add_cos_sq z.2]
    rcases mul_eq_zero.mp H with hc|hc
    · have C:Real.cos z.2=1:=by linarith
      cases north
      · simp [relativeAxisSign,C] at hd
      · simp [nativeAxisNormalizedTwist,relativeAxisSign,C,hs,TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V]
    · have C:Real.cos z.2= -1:=by linarith
      cases north
      · simp [nativeAxisNormalizedTwist,relativeAxisSign,C,hs,TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V]
      · simp [relativeAxisSign,C] at hd
  · exact nativeAxisNormalizedTwist_eq_quotient S T north (vProfile_pos S z).ne' hs

theorem nativeHorocycleProduct_eq_side (S:Space)(T:GlobalTwist S)(north:Bool)
    {z:OrbitPlane}(hd:1+relativeAxisSign north*Real.cos z.2≠0):
    nativeHorocycleProduct S T z=
      (T.Y z-relativeAxisTwistValue T (!north))*nativeAxisNormalizedTwist S T north z:=by
  rw [nativeAxisNormalizedTwist_quotient_at_regular_side S T north hd]
  cases north <;> simp [nativeHorocycleProduct,div_eq_mul_inv] <;> ring

theorem nativeTwistSquarePotential_eq_side (S:Space)(T:GlobalTwist S)(north:Bool)
    {z:OrbitPlane}(hd:1+relativeAxisSign north*Real.cos z.2≠0):
    nativeTwistSquarePotential S T north z=
      (T.Y z-relativeAxisTwistValue T north)*nativeAxisNormalizedTwist S T north z:=by
  rw [nativeAxisNormalizedTwist_quotient_at_regular_side S T north hd]
  unfold nativeTwistSquarePotential
  ring

private theorem regular_side_eventually (north:Bool){z:OrbitPlane}
    (hd:1+relativeAxisSign north*Real.cos z.2≠0):
    ∀ᶠ w in 𝓝 z,1+relativeAxisSign north*Real.cos w.2≠0:=by
  have H:Continuous (fun w:OrbitPlane=>1+relativeAxisSign north*Real.cos w.2):=
    continuous_const.add (continuous_const.mul (Real.continuous_cos.comp continuous_snd))
  exact H.continuousAt.tendsto.eventually (eventually_ne_nhds hd)

theorem nativeHorocycleProduct_smooth (S:Space)(T:GlobalTwist S):
    ContDiff ℝ ∞ (nativeHorocycleProduct S T):=by
  rw [contDiff_iff_contDiffAt]
  intro z
  have Hex:∃north:Bool,1+relativeAxisSign north*Real.cos z.2≠0:=by
    by_cases h:1+Real.cos z.2=0
    · refine ⟨false,?_⟩
      simp [relativeAxisSign]
      linarith
    · exact ⟨true,by simpa [relativeAxisSign] using h⟩
  obtain ⟨north,hn⟩:=Hex
  have bs:=nativeAxisNormalizedTwist_smoothAt S T north (vProfile_pos S z).ne' hn
  have H:ContDiffAt ℝ ∞ (fun w=>(T.Y w-relativeAxisTwistValue T (!north))*
        nativeAxisNormalizedTwist S T north w) z:=(T.smooth.contDiffAt.sub contDiffAt_const).mul bs
  apply H.congr_of_eventuallyEq
  filter_upwards [regular_side_eventually north hn] with w hw
  exact nativeHorocycleProduct_eq_side S T north hw

theorem nativeHorocycle_smooth (S:Space)(T:GlobalTwist S):
    ContDiff ℝ ∞ (nativeHorocycle S T):=
  ((V_smooth S).pow 2).add (nativeHorocycleProduct_smooth S T)

theorem nativeTwistSquarePotential_smoothAt (S:Space)(T:GlobalTwist S)(north:Bool)
    {z:OrbitPlane}(hn:1+relativeAxisSign north*Real.cos z.2≠0):
    ContDiffAt ℝ ∞ (nativeTwistSquarePotential S T north) z:=by
  have bs:=nativeAxisNormalizedTwist_smoothAt S T north (vProfile_pos S z).ne' hn
  have H:ContDiffAt ℝ ∞ (fun w=>(T.Y w-relativeAxisTwistValue T north)*
        nativeAxisNormalizedTwist S T north w) z:=(T.smooth.contDiffAt.sub contDiffAt_const).mul bs
  apply H.congr_of_eventuallyEq
  filter_upwards [regular_side_eventually north hn] with w hw
  exact nativeTwistSquarePotential_eq_side S T north hw

theorem nativeHorocycle_axis (S:Space)(T:GlobalTwist S)(x:ℝ):
    nativeHorocycle S T (x,0)=0 ∧ nativeHorocycle S T (x,Real.pi)=0:=by
  constructor <;> simp [nativeHorocycle,nativeHorocycleProduct,TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V]

theorem nativeTwistSquarePotential_axis (S:Space)(T:GlobalTwist S)(north:Bool)(x:ℝ):
    nativeTwistSquarePotential S T north (x,if north then 0 else Real.pi)=0:=by
  cases north <;> simp [nativeTwistSquarePotential,TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V]

theorem nativeTwistSquarePotential_nonneg (S:Space)(T:GlobalTwist S)(north:Bool)(z:OrbitPlane):
    0≤nativeTwistSquarePotential S T north z:=div_nonneg (sq_nonneg _) (sq_nonneg _)

private theorem side_interior_denom (north:Bool){y:ℝ}(hy:y∈Ioo (0:ℝ) Real.pi):
    1+relativeAxisSign north*Real.cos y≠0:=by
  have H:Real.sin y^2=(1-relativeAxisSign north*Real.cos y)*(1+relativeAxisSign north*Real.cos y):=by
    cases north <;> simp [relativeAxisSign] <;> nlinarith [Real.sin_sq_add_cos_sq y]
  intro h
  exact (pow_ne_zero 2 (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2).ne') (by rw [H,h,mul_zero])

theorem targetAxialSquare_eq_native (S:Space)(T:GlobalTwist S){z:OrbitPlane}(hz:z∈Exterior):
    targetAxialSquare (actualTargetBackground S T) z=(S.V z)^2:=by
  have E:(actualTargetBackground S T).p=fun p=>Real.log (S.V p):=by
    change (nativeRegularFields S T).logAxial=_
    unfold RegularTrialFields.logAxial
    rw [nativeRegularFields_axial]
  unfold targetAxialSquare
  rw [E,show 2*Real.log (S.V z)=Real.log (S.V z)+Real.log (S.V z) by ring,Real.exp_add,
    Real.exp_log (V_pos S hz),pow_two]

theorem nativeHorocycleProduct_eq_target (S:Space)(T:GlobalTwist S){z:OrbitPlane}(hz:z∈Exterior):
    nativeHorocycleProduct S T z=targetHorocycleProduct (actualTargetBackground S T)
      (relativeAxisTwistValue T true) (relativeAxisTwistValue T false) z:=by
  rw [nativeHorocycleProduct_eq_side S T true (side_interior_denom true hz.2),
    nativeAxisNormalizedTwist_eq_target S T true hz]
  rfl

theorem nativeHorocycle_eq_target (S:Space)(T:GlobalTwist S){z:OrbitPlane}(hz:z∈Exterior):
    nativeHorocycle S T z=targetHorocycle (actualTargetBackground S T)
      (relativeAxisTwistValue T true) (relativeAxisTwistValue T false) z:=by
  unfold nativeHorocycle targetHorocycle
  rw [nativeHorocycleProduct_eq_target S T hz,targetAxialSquare_eq_native S T hz]

theorem nativeTwistSquarePotential_eq_target (S:Space)(T:GlobalTwist S)(north:Bool)
    {z:OrbitPlane}(hz:z∈Exterior):
    nativeTwistSquarePotential S T north z=targetHorocycleProduct (actualTargetBackground S T)
      (relativeAxisTwistValue T north) (relativeAxisTwistValue T north) z:=by
  rw [nativeTwistSquarePotential_eq_side S T north (side_interior_denom north hz.2),
    nativeAxisNormalizedTwist_eq_target S T north hz]
  rfl

private theorem horizon_target_data (S:Space)(T:GlobalTwist S){z:OrbitPlane}(hz:z∈Exterior):
    let A:=actualTargetBackground S T
    ContDiffAt ℝ ∞ A.ρ z ∧ ContDiffAt ℝ ∞ A.p z ∧ ContDiffAt ℝ ∞ A.Y z ∧ 0<A.ρ z:=by
  let F:=nativeRegularFields S T
  let A:=actualTargetBackground S T
  have hO:IsOpen Exterior:=isOpen_Ioo.prod isOpen_Ioo
  refine ⟨F.rho_smooth.contDiffAt,F.logAxial_smoothOn.contDiffAt (hO.mem_nhds hz),T.smooth.contDiffAt,?_⟩
  change 0<F.rho z
  rw [nativeRegularFields_rho]
  exact mul_pos (U_pos S hz) (V_pos S hz)

theorem nativeHorocycle_divergence (S:Space)(T:GlobalTwist S){z:OrbitPlane}(hz:z∈Exterior):
    let A:=actualTargetBackground S T
    conformalDiv S.μ A.ρ (nativeHorocycle S T) z=
      A.ρ z*(4*(targetGradientDot S.μ A.p A.p z+targetTwistEnergy S.μ A z)*nativeHorocycle S T z-
        2*targetPotential A z*((S.V z)^2-nativeHorocycleProduct S T z)):=by
  let A:=actualTargetBackground S T
  let h:=targetHorocycle A (relativeAxisTwistValue T true) (relativeAxisTwistValue T false)
  obtain ⟨ρs,ps,Ys,hρ⟩:=horizon_target_data S T hz
  have he:nativeHorocycle S T=ᶠ[𝓝 z]h:=by
    filter_upwards [(isOpen_Ioo.prod isOpen_Ioo : IsOpen Exterior).mem_nhds hz] with w hw
    exact nativeHorocycle_eq_target S T hw
  change conformalDiv S.μ A.ρ (nativeHorocycle S T) z=_
  rw [conformalDiv_germ_congr S.μ A.ρ he,div_eq_drift S.μ
    (ρs.differentiableAt (by simp)) ((targetHorocycle_smoothAt A _ _ ps Ys).of_le (by simp)) hρ.ne',
    targetHorocycle_drift S.μ A _ _ ρs ps Ys hρ (actualTargetBackground_equations S T hz),
    targetAxialSquare_eq_native S T hz,←nativeHorocycleProduct_eq_target S T hz,←nativeHorocycle_eq_target S T hz]

/-- Exact divergence of the own-axis square quotient. Since the
relative-twist coefficient is positive, this is strictly positive
where the square quotient is positive in the open exterior. -/
theorem nativeTwistSquarePotential_divergence (S:Space)(T:GlobalTwist S)(north:Bool)
    {z:OrbitPlane}(hz:z∈Exterior):
    let A:=actualTargetBackground S T
    conformalDiv S.μ A.ρ (nativeTwistSquarePotential S T north) z=
      A.ρ z*(targetRelativeTwistCoefficient S.μ A z*nativeTwistSquarePotential S T north z+
        8*(S.V z)^2*targetTwistEnergy S.μ A z):=by
  let A:=actualTargetBackground S T
  let h:=targetHorocycleProduct A (relativeAxisTwistValue T north) (relativeAxisTwistValue T north)
  obtain ⟨ρs,ps,Ys,hρ⟩:=horizon_target_data S T hz
  have he:nativeTwistSquarePotential S T north=ᶠ[𝓝 z]h:=by
    filter_upwards [(isOpen_Ioo.prod isOpen_Ioo : IsOpen Exterior).mem_nhds hz] with w hw
    exact nativeTwistSquarePotential_eq_target S T north hw
  change conformalDiv S.μ A.ρ (nativeTwistSquarePotential S T north) z=_
  rw [conformalDiv_germ_congr S.μ A.ρ he,div_eq_drift S.μ
    (ρs.differentiableAt (by simp)) ((targetHorocycleProduct_smoothAt A _ _ ps Ys).of_le (by simp)) hρ.ne',
    targetHorocycleProduct_drift S.μ A _ _ ρs ps Ys hρ (actualTargetBackground_equations S T hz),
    targetAxialSquare_eq_native S T hz,←nativeTwistSquarePotential_eq_target S T north hz]

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
