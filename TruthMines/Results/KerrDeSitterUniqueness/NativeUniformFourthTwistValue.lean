/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualAxialValueCover
public import TruthMines.Results.KerrDeSitterUniqueness.NativeQuarticTwistCollar
public import TruthMines.Results.KerrDeSitterUniqueness.NativeUnitPhysicalTwistZ
import all TruthMines.Results.KerrDeSitterUniqueness.NativeRelativeTwistCollar
import Mathlib.Tactic

/-! Theorem C in the unit-window argument: the actual fourth-order
flux maximum and the length-independent axial radius comparison
give the uniform sine-fourth twist estimate. The real regular
fourth twist and its near-axis rescaled oscillation then have the
required value bounds. No gradient or kinetic-energy estimate is
inferred here. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

theorem fixedSpin_native_quartic_twist_sine_collar {Λ J A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2):
    ∃C≥0,∀(S:Space)(T:GlobalTwist S),S.Λ=Λ→T.J=J→
      S.horizonAreaLeft≤A→S.horizonAreaRight≤A→∀north:Bool,
      ∀z∈relativeAxisCollar north δ,
        |T.Y z-relativeAxisTwistValue T north|≤C*(Real.sin z.2)^4:=by
  obtain ⟨K,hK,HK⟩:=fixedSpin_native_quartic_twist_collar (A:=A) hΛ hJ hδ hδπ
  obtain ⟨M,hM,HM⟩:=fixedSpin_axial_radius_sine_compare (A:=A) hΛ hJ hδ hδπ
  refine ⟨K*(Real.exp M)^4,by positivity,?_⟩
  intro S T hS hT hAl hAr north z hz
  have hrect:=relativeAxisCollar_closed north hδ (hδπ.trans (by linarith [Real.pi_pos])) hz
  have hs:0≤Real.sin z.2:=Real.sin_nonneg_of_nonneg_of_le_pi hrect.2.1 hrect.2.2
  have hv:=HM S T hS hT hAl hAr z hrect
  have hv0:0≤S.V z:=(mul_nonneg (Real.exp_pos _).le hs).trans hv.1
  calc
    _≤K*(S.V z)^4:=HK S T hS hT hAl hAr north z hz
    _≤K*(Real.exp M*Real.sin z.2)^4:=mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hv0 hv.2 _) hK
    _=K*(Real.exp M)^4*(Real.sin z.2)^4:=by rw [mul_pow];ring

private theorem unitPhysicalChart_collar (S:Space)(i right north:Bool)(c d x y δ:ℝ)
    (hx:(unitPhysicalChart S i true right north c d (x,0)).1∈Icc 0 Real.pi)
    (hy:y∈Icc 0 δ):
    unitPhysicalChart S i true right north c d (x,y)∈relativeAxisCollar north δ:=by
  rw [unitPhysicalChart_coords] at hx ⊢
  refine ⟨hx,?_⟩
  cases north
  · exact ⟨by simp [relativeAxisCollarLower];linarith [hy.2],
      by simp [relativeAxisCollarUpper];linarith [hy.1]⟩
  · exact hy

private theorem unitPhysicalChart_sine (S:Space)(i right north:Bool)(c d x y:ℝ):
    Real.sin (unitPhysicalChart S i true right north c d (x,y)).2=Real.sin y:=by
  rw [unitPhysicalChart_coords]
  cases north <;> simp [Real.sin_pi_sub]

/-- Uniform value of the existing, smooth signed fourth-order
regular twist. The axis value is the actual smooth native value,
not a separately assigned value to the missing quotient. -/
theorem fixedSpin_native_regularTwistZ_uniform {Λ J A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2):
    ∃C≥0,∀(S:Space)(T:GlobalTwist S),S.Λ=Λ→T.J=J→
      S.horizonAreaLeft≤A→S.horizonAreaRight≤A→∀i right north:Bool,∀c d x y:ℝ,
      (unitPhysicalChart S i true right north c d (x,0)).1∈Icc 0 Real.pi→
      |y|≤min δ (1/4)→|unitPhysicalRegularTwistZ S T i right north c d (x,y)|≤C:=by
  obtain ⟨C,hC,HC⟩:=fixedSpin_native_quartic_twist_sine_collar (A:=A) hΛ hJ hδ hδπ
  let ε:=min δ (1/4)
  have hε:0<ε:=lt_min hδ (by norm_num)
  refine ⟨C,hC,?_⟩
  intro S T hS hT hAl hAr i right north c d x y hx hy
  let z:=unitPhysicalRegularTwistZ S T i right north c d
  have hpos(t:ℝ)(ht:t∈Ioc 0 ε):|z (x,t)|≤C:=by
    have htδ:t≤δ:=ht.2.trans (min_le_left _ _)
    have ht4:t≤1/4:=ht.2.trans (min_le_right _ _)
    have hcol:=unitPhysicalChart_collar S i right north c d x t δ hx ⟨ht.1.le,htδ⟩
    have H:=HC S T hS hT hAl hAr north _ hcol
    rw [unitPhysicalChart_sine,←unitPhysicalRegularTwistZ_factor S T i right north c d
      (show |(x,t).2|≤1/4 by simpa [abs_of_pos ht.1] using ht4),abs_mul,
      abs_of_nonneg (pow_nonneg ht.1.le 4)] at H
    have hs:0≤Real.sin t:=Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le
      (htδ.trans (hδπ.trans (by linarith [Real.pi_pos])).le)
    have H':t^4*|z (x,t)|≤C*t^4:=H.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs (Real.sin_le ht.1.le) _) hC)
    exact le_of_mul_le_mul_left (by simpa [mul_comm] using H') (pow_pos ht.1 4)
  have hnonneg(t:ℝ)(ht:t∈Icc 0 ε):|z (x,t)|≤C:=by
    let P: Set ℝ:={s:ℝ| |z (x,s)|≤C}
    have hclosed:IsClosed P:=isClosed_le
      (((unitPhysicalRegularTwistZ_smooth S T i right north c d).continuous.comp
        (continuous_const.prodMk continuous_id)).abs) continuous_const
    have hsub: Ioc (0:ℝ) ε⊆P:=fun _ h=>hpos _ h
    have ht':t∈closure (Ioc (0:ℝ) ε):=by rw [closure_Ioc hε.ne];exact ht
    exact closure_minimal hsub hclosed ht'
  have hy':|y|∈Icc 0 ε:=⟨abs_nonneg _,hy⟩
  have H:=hnonneg _ hy'
  by_cases hn:0≤y
  · simpa [abs_of_nonneg hn,z] using H
  · rw [abs_of_neg (lt_of_not_ge hn)] at H
    simpa only [z,unitPhysicalRegularTwistZ_evenY] using H

/-- Near-axis rescaling in Theorem D. This is the real difference
of the native twist values divided by the squared positive angular
center scale. The estimate is (O(d_0^2)), with no derivative
estimate or elliptic absorption assumed. -/
theorem fixedSpin_native_regularTwist_near_oscillation {Λ J A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2):
    ∃C≥0,∀(S:Space)(T:GlobalTwist S),S.Λ=Λ→T.J=J→
      S.horizonAreaLeft≤A→S.horizonAreaRight≤A→∀i right north:Bool,∀c d d₀:ℝ,
      0<d₀→2*d₀≤min δ (1/4)→∀p q:OrbitPlane,
      (unitPhysicalChart S i true right north c d (p.1,0)).1∈Icc 0 Real.pi→
      (unitPhysicalChart S i true right north c d (q.1,0)).1∈Icc 0 Real.pi→
      |p.2|≤2*d₀→ |q.2|≤2*d₀→
      |(T.Y (unitPhysicalChart S i true right north c d p)-relativeAxisTwistValue T north)/d₀^2-
       (T.Y (unitPhysicalChart S i true right north c d q)-relativeAxisTwistValue T north)/d₀^2|
        ≤C*d₀^2:=by
  obtain ⟨C,hC,HC⟩:=fixedSpin_native_regularTwistZ_uniform (A:=A) hΛ hJ hδ hδπ
  refine ⟨32*C,by positivity,?_⟩
  intro S T hS hT hAl hAr i right north c d d₀ hd₀ hsmall p q hp hq hp' hq'
  have bound(z:OrbitPlane)
      (hz:(unitPhysicalChart S i true right north c d (z.1,0)).1∈Icc 0 Real.pi)
      (hz':|z.2|≤2*d₀):
      |(T.Y (unitPhysicalChart S i true right north c d z)-relativeAxisTwistValue T north)/d₀^2|
        ≤16*C*d₀^2:=by
    have hc:=HC S T hS hT hAl hAr i right north c d z.1 z.2 hz (hz'.trans hsmall)
    have hf:=unitPhysicalRegularTwistZ_factor S T i right north c d
      (hz'.trans (hsmall.trans (min_le_right _ _)))
    rw [←hf,abs_div,abs_mul,abs_pow,abs_of_nonneg (pow_nonneg hd₀.le 2)]
    refine (div_le_iff₀ (pow_pos hd₀ 2)).mpr ?_
    calc
      _≤(2*d₀)^4*C:=mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hz' _) hc
        (abs_nonneg _) (by positivity)
      _=(16*C*d₀^2)*d₀^2:=by ring
  exact (abs_sub _ _).trans ((add_le_add (bound p hp hp') (bound q hq hq')).trans_eq (by ring))

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
