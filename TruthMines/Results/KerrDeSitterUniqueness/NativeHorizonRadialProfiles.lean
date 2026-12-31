/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeEvenRadialLift
public import TruthMines.Results.KerrDeSitterUniqueness.ScalarEinsteinEquations
public import TruthMines.Results.KerrDeSitterUniqueness.RegularTwistProfile
public import TruthMines.Core.Analysis.SmoothDivision.Hadamard
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-! # Smooth positive conductivity profiles at either horizon

Use the signed physical normal coordinate measured from the selected
horizon, so the original conductivity `U/V^3` equals radius times the
actual positive smooth even profile. The radial lift is smooth across
the horizon; no analyticity or nonsingular radial norm is assumed.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Core.Analysis.SmoothDivision

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

def sineRatio:ℝ→ℝ:=hadamardQuotient Real.sin 0

theorem sineRatio_smooth:ContDiff ℝ ∞ sineRatio:=contDiff_hadamardQuotient Real.contDiff_sin 0

theorem sineRatio_factor (x:ℝ):Real.sin x=x*sineRatio x:=by
  simpa only [sineRatio,Real.sin_zero,sub_zero,zero_add] using hadamardQuotient_spec Real.contDiff_sin 0 x

theorem sineRatio_zero:sineRatio 0=1:=by
  unfold sineRatio
  rw [hadamardQuotient_self,Real.deriv_sin,Real.cos_zero]

theorem sineRatio_even (x:ℝ):sineRatio (-x)=sineRatio x:=by
  by_cases h:x=0
  · simp [h]
  · have E:=sineRatio_factor (-x)
    rw [Real.sin_neg,sineRatio_factor x] at E
    exact sub_eq_zero.mp ((mul_eq_zero.mp (show x*(sineRatio (-x)-sineRatio x)=0 by linear_combination E)).resolve_left h)

theorem sineRatio_pos {x:ℝ}(hx:x∈Ico (0:ℝ) Real.pi):0<sineRatio x:=by
  rcases eq_or_lt_of_le hx.1 with h|h
  · rw [←h,sineRatio_zero];norm_num
  · have H:=Real.sin_pos_of_pos_of_lt_pi h hx.2
    rw [sineRatio_factor] at H
    exact pos_of_mul_pos_right H hx.1

def horizonOrbit (S:Space)(right:Bool)(p:OrbitPlane):OrbitPlane:=
  ((if right then Real.pi-p.1/S.μ else p.1/S.μ),p.2)

theorem horizonOrbit_smooth (S:Space)(right:Bool):ContDiff ℝ ∞ (horizonOrbit S right):=by
  cases right
  · exact (contDiff_fst.div_const _).prodMk contDiff_snd
  · exact (contDiff_const.sub (contDiff_fst.div_const _)).prodMk contDiff_snd

theorem horizonOrbit_even (S:Space)(right:Bool){f:OrbitPlane→ℝ}(hf:IsReflectedEven2D f)(x y:ℝ):
    f (horizonOrbit S right (-x,y))=f (horizonOrbit S right (x,y)):=by
  cases right
  · change f ((-x)/S.μ,y)=f (x/S.μ,y)
    rw [neg_div,(hf (x/S.μ) y).1]
  · change f (Real.pi-(-x)/S.μ,y)=f (Real.pi-x/S.μ,y)
    rw [show Real.pi-(-x)/S.μ=2*Real.pi-(Real.pi-x/S.μ) by ring]
    exact (hf (Real.pi-x/S.μ) y).2.1

theorem horizonOrbit_closed (S:Space)(right:Bool){p:OrbitPlane}
    (hx:p.1∈Icc 0 (S.μ*Real.pi))(hy:p.2∈Icc (0:ℝ) Real.pi):
    horizonOrbit S right p∈closedOrbitRect2:=by
  have h0:0≤p.1/S.μ:=div_nonneg hx.1 S.μ_pos.le
  have h1:p.1/S.μ≤Real.pi:=(div_le_iff₀ S.μ_pos).2 (by simpa [mul_comm] using hx.2)
  cases right
  · exact ⟨⟨h0,h1⟩,hy⟩
  · exact ⟨⟨sub_nonneg.mpr h1,sub_le_self _ h0⟩,hy⟩

theorem horizonOrbit_exterior (S:Space)(right:Bool){p:OrbitPlane}
    (hx:p.1∈Ioo 0 (S.μ*Real.pi))(hy:p.2∈Ioo (0:ℝ) Real.pi):
    horizonOrbit S right p∈Exterior:=by
  have h0:0<p.1/S.μ:=div_pos hx.1 S.μ_pos
  have h1:p.1/S.μ<Real.pi:=(div_lt_iff₀ S.μ_pos).2 (by simpa [mul_comm] using hx.2)
  cases right
  · exact ⟨⟨h0,h1⟩,hy⟩
  · exact ⟨⟨sub_pos.mpr h1,sub_lt_self _ h0⟩,hy⟩

def horizonNumerator (S:Space)(right:Bool)(p:OrbitPlane):ℝ:=
  S.μ⁻¹*sineRatio (p.1/S.μ)*S.u₀ (horizonOrbit S right p)

def horizonDenominator (S:Space)(right:Bool)(p:OrbitPlane):ℝ:=
  (S.V (horizonOrbit S right p))^3

def horizonTwist (S:Space)(Q:GlobalTwist S)(right:Bool):OrbitPlane→ℝ:=Q.Y∘horizonOrbit S right

theorem horizonNumerator_smooth (S:Space)(right:Bool):ContDiff ℝ ∞ (horizonNumerator S right):=
  (contDiff_const.mul (sineRatio_smooth.comp (contDiff_fst.div_const _))).mul
    (S.u₀_smooth.comp (horizonOrbit_smooth S right))

theorem horizonDenominator_smooth (S:Space)(right:Bool):ContDiff ℝ ∞ (horizonDenominator S right):=
  ((V_smooth S).comp (horizonOrbit_smooth S right)).pow 3

theorem horizonTwist_smooth (S:Space)(Q:GlobalTwist S)(right:Bool):ContDiff ℝ ∞ (horizonTwist S Q right):=
  Q.smooth.comp (horizonOrbit_smooth S right)

theorem horizonNumerator_even (S:Space)(right:Bool)(x y:ℝ):
    horizonNumerator S right (-x,y)=horizonNumerator S right (x,y):=by
  unfold horizonNumerator
  rw [neg_div,sineRatio_even,horizonOrbit_even S right S.u₀_reflected x y]

theorem horizonDenominator_even (S:Space)(right:Bool)(x y:ℝ):
    horizonDenominator S right (-x,y)=horizonDenominator S right (x,y):=by
  unfold horizonDenominator
  have E:S.V (horizonOrbit S right (-x,y))=S.V (horizonOrbit S right (x,y)):=by
    unfold TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V
    change Real.sin y*S.v₀ (horizonOrbit S right (-x,y))=Real.sin y*S.v₀ (horizonOrbit S right (x,y))
    rw [horizonOrbit_even S right S.v₀_reflected x y]
  rw [E]

theorem horizonTwist_even (S:Space)(Q:GlobalTwist S)(right:Bool)(x y:ℝ):
    horizonTwist S Q right (-x,y)=horizonTwist S Q right (x,y):=
  horizonOrbit_even S right Q.reflected x y

def horizonConductivity (S:Space)(right:Bool)(p:OrbitPlane):ℝ:=
  horizonNumerator S right p/horizonDenominator S right p

theorem horizonConductivity_radius (S:Space)(right:Bool)(p:OrbitPlane):
    p.1*horizonConductivity S right p=S.U (horizonOrbit S right p)/(S.V (horizonOrbit S right p))^3:=by
  unfold horizonConductivity horizonNumerator horizonDenominator
  have H:Real.sin (horizonOrbit S right p).1=Real.sin (p.1/S.μ):=by
    cases right
    · rfl
    · exact Real.sin_pi_sub _
  unfold TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.U
  rw [H,sineRatio_factor (p.1/S.μ)]
  ring

theorem horizonNumerator_pos (S:Space)(right:Bool){p:OrbitPlane}(hx:p.1∈Ico 0 (S.μ*Real.pi)):
    0<horizonNumerator S right p:=by
  have hp:p.1/S.μ∈Ico (0:ℝ) Real.pi:=⟨div_nonneg hx.1 S.μ_pos.le,
    (div_lt_iff₀ S.μ_pos).2 (by simpa [mul_comm] using hx.2)⟩
  exact mul_pos (mul_pos (inv_pos.mpr S.μ_pos) (sineRatio_pos hp)) (uProfile_pos S _)

theorem horizonDenominator_pos (S:Space)(right:Bool){p:OrbitPlane}(hy:p.2∈Ioo (0:ℝ) Real.pi):
    0<horizonDenominator S right p:=by
  unfold horizonDenominator TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V
  change 0<(Real.sin p.2*S.v₀ (horizonOrbit S right p))^3
  exact pow_pos (mul_pos (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2) (vProfile_pos S _)) _

variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def horizonCylinder (S:Space):Set (E×ℝ):=
  {p|‖p.1‖<S.μ*Real.pi ∧ p.2∈Ioo (0:ℝ) Real.pi}

omit [InnerProductSpace ℝ E] in
theorem horizonCylinder_open (S:Space):IsOpen (horizonCylinder (E:=E) S):=
  (isOpen_lt continuous_fst.norm continuous_const).inter (isOpen_Ioo.preimage continuous_snd)

theorem horizonCylinder_preconnected (S:Space):IsPreconnected (horizonCylinder (E:=E) S):=by
  have H:horizonCylinder (E:=E) S=Metric.ball (0:E) (S.μ*Real.pi) ×ˢ Ioo (0:ℝ) Real.pi:=by
    ext p
    simp [horizonCylinder,Metric.mem_ball,dist_zero_right]
  rw [H]
  exact ((convex_ball _ _).prod (convex_Ioo _ _)).isPreconnected

def horizonConductivityLift (S:Space)(right:Bool)(p:E×ℝ):ℝ:=
  lift (horizonNumerator S right) p/lift (horizonDenominator S right) p

def horizonTwistLift (S:Space)(Q:GlobalTwist S)(right:Bool):E×ℝ→ℝ:=
  lift (horizonTwist S Q right)

theorem horizonConductivityLift_smoothOn (S:Space)(right:Bool):
    ContDiffOn ℝ ∞ (horizonConductivityLift (E:=E) S right) (horizonCylinder S):=
  (even_lift_contDiff (horizonNumerator_smooth S right) (horizonNumerator_even S right)).contDiffOn.div
    (even_lift_contDiff (horizonDenominator_smooth S right) (horizonDenominator_even S right)).contDiffOn
    (fun p hp=>(horizonDenominator_pos S right (p:=(‖p.1‖,p.2)) hp.2).ne')

omit [InnerProductSpace ℝ E] in
theorem horizonConductivityLift_pos (S:Space)(right:Bool){p:E×ℝ}(hp:p∈horizonCylinder S):
    0<horizonConductivityLift S right p:=
  div_pos (horizonNumerator_pos S right (p:=(‖p.1‖,p.2)) ⟨norm_nonneg _,hp.1⟩)
    (horizonDenominator_pos S right (p:=(‖p.1‖,p.2)) hp.2)

theorem horizonTwistLift_smooth (S:Space)(Q:GlobalTwist S)(right:Bool):
    ContDiff ℝ ∞ (horizonTwistLift (E:=E) S Q right):=
  even_lift_contDiff (horizonTwist_smooth S Q right) (horizonTwist_even S Q right)

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
