/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.ConfluentModelTwistAlgebra
import all TruthMines.Results.KerrDeSitterUniqueness.RegularTwistProfile
import Mathlib.Tactic

/-! # A nonsingular closed expression for the actual fourth-order twist

The algebra is valid for a jointly smooth polar clock as well as a single
clock. Its divided difference uses the complementary expression near
the axes, where the denominator is the nonzero sum of the cosines.
-/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Real
open scoped ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.SmoothAxisDivision
namespace TruthMines.Results.KerrDeSitterUniqueness.ModelRealization

def polarCosDifference (u q : OrbitPlane→ℝ) (p : OrbitPlane) : ℝ :=
  if sin p.2 = 0 then (1-q p^2)/(u p+cos p.2) else (u p-cos p.2)/(sin p.2)^2

theorem polarCosDifference_factor {u q : OrbitPlane→ℝ}
    (haxis : ∀p, sin p.2=0→u p=cos p.2) (p : OrbitPlane) :
    (sin p.2)^2*polarCosDifference u q p = u p-cos p.2 := by
  by_cases h : sin p.2=0
  · simp [polarCosDifference,h,haxis p h]
  · rw [polarCosDifference,ite_eq_right h,mul_div_cancel₀ _ (pow_ne_zero _ h)]

theorem polarCosDifference_smoothAt {u q : OrbitPlane→ℝ} {p : OrbitPlane}
    (hu : ContDiffAt ℝ ∞ u p) (hq : ContDiffAt ℝ ∞ q p)
    (heq : ∀ᶠ z in 𝓝 p, (sin z.2)^2*q z^2=1-u z^2)
    (haxis : sin p.2=0→u p=cos p.2) :
    ContDiffAt ℝ ∞ (polarCosDifference u q) p := by
  have hs : ContDiff ℝ ∞ (fun p : OrbitPlane=>sin p.2) := contDiff_sin.comp contDiff_snd
  have hc : ContDiff ℝ ∞ (fun p : OrbitPlane=>cos p.2) := contDiff_cos.comp contDiff_snd
  by_cases h : sin p.2=0
  · have hc0 : cos p.2≠0 := by
      intro h0
      nlinarith [sin_sq_add_cos_sq p.2]
    have hp : u p+cos p.2≠0 := by rw [haxis h]; exact fun h0=>hc0 (by linarith)
    have hn : ContinuousAt (fun z=>u z+cos z.2) p := hu.continuousAt.add hc.continuous.continuousAt
    have ev : ∀ᶠ z in 𝓝 p, u z+cos z.2≠0 := hn.eventually_ne hp
    have H : ContDiffAt ℝ ∞ (fun z=> (1-q z^2)/(u z+cos z.2)) p :=
      (contDiffAt_const.sub (hq.pow 2)).div (hu.add hc.contDiffAt) hp
    apply H.congr_of_eventuallyEq
    filter_upwards [heq,ev] with z hz hzn
    by_cases hz0 : sin z.2=0
    · simp [polarCosDifference,hz0]
    · rw [polarCosDifference,ite_eq_right hz0]
      field_simp [hzn,pow_ne_zero 2 hz0]
      nlinarith [sin_sq_add_cos_sq z.2]
  · have ev : ∀ᶠ z in 𝓝 p, sin z.2≠0 := hs.continuous.continuousAt.eventually_ne h
    apply ((hu.sub hc.contDiffAt).div (hs.contDiffAt.pow 2) (pow_ne_zero 2 h)).congr_of_eventuallyEq
    filter_upwards [ev] with z hz
    simp [polarCosDifference,hz]

theorem polarCosDifference_smooth {u q : OrbitPlane→ℝ}
    (hu : ContDiff ℝ ∞ u) (hq : ContDiff ℝ ∞ q)
    (heq : ∀p, (sin p.2)^2*q p^2=1-u p^2)
    (haxis : ∀p, sin p.2=0→u p=cos p.2) :
    ContDiff ℝ ∞ (polarCosDifference u q) := by
  rw [contDiff_iff_contDiffAt]
  exact fun p=>polarCosDifference_smoothAt hu.contDiffAt hq.contDiffAt
    (Filter.Eventually.of_forall heq) (haxis p)

theorem polar_axis_cos {l a : ℝ} (D : PolarClock l a) {y : ℝ} (hy : sin y=0) :
    Polar.u D y = cos y := by
  let F := fun p : OrbitPlane=>Polar.u D p.2-cos p.2
  have hr : IsReflectedEven2D F := by
    intro x t
    simp [F,Polar.u_reflect_zero,Polar.u_reflect_pi,cos_two_pi_sub]
  have h0 (x : ℝ) : F (x,0)=0 := by simp [F,Polar.u_zero]
  have hπ (x : ℝ) : F (x,π)=0 := by simp [F,Polar.u_pi]
  exact sub_eq_zero.mp (periodic_axis_zero hr h0 hπ (0,y) hy)

theorem polar_quotient_sq {l a : ℝ} (D : PolarClock l a) (y : ℝ) :
    (sin y)^2*(Polar.quotient D y)^2=1-(Polar.u D y)^2 := by
  rw [←mul_pow,←Polar.sine_factor,Polar.sine_sq]

/-- The single rational expression applies to the Kerr and Nariai radii
without choosing a side of the signed horizon separation. -/
def confluentTwistW (J : ℝ) (r a u q : OrbitPlane→ℝ) (p : OrbitPlane) : ℝ :=
  -J*polarCosDifference u q p *
    (3*(1+q p^2)+(sin p.2)^2*(polarCosDifference u q p)^2) -
    2*J*a p^2*u p*q p^4/(r p^2+a p^2*u p^2)

theorem confluentTwistW_factor (J : ℝ) (r a u q : OrbitPlane→ℝ)
    (heq : ∀p, (sin p.2)^2*q p^2=1-u p^2)
    (haxis : ∀p, sin p.2=0→u p=cos p.2)
    (hden : ∀p,r p^2+a p^2*u p^2≠0) (p : OrbitPlane) :
    -2*J*Kerr.komarPrimitive (r p) (a p) (u p) =
      referenceTwist J p+(sin p.2)^4*confluentTwistW J r a u q p := by
  let Z := polarCosDifference u q p
  have hZ : (sin p.2)^2*Z=u p-cos p.2 := polarCosDifference_factor haxis p
  have h1 := heq p
  have h2 := sin_sq_add_cos_sq p.2
  have hprim : Kerr.komarPrimitive (r p) (a p) (u p) =
      u p*(3-u p^2)+a p^2*u p*(1-u p^2)^2/(r p^2+a p^2*u p^2) := by
    calc
      _ = (u p*(3-u p^2)*(r p^2+a p^2*u p^2)+a p^2*u p*(1-u p^2)^2) /
        (r p^2+a p^2*u p^2) := by unfold Kerr.komarPrimitive; congr 1; ring
      _ = _ := by rw [add_div,mul_div_cancel_right₀ _ (hden p)]
  have hdiff : u p*(3-u p^2)-cos p.2*(3-(cos p.2)^2) =
      (sin p.2)^4*Z*(3*(1+q p^2)+(sin p.2)^2*Z^2)/2 := by
    calc
      _ = (u p-cos p.2)*(3*(1-u p^2+1-(cos p.2)^2)+(u p-cos p.2)^2)/2 := by ring
      _ = _ := by
        rw [←hZ,show 1-u p^2+1-(cos p.2)^2=(sin p.2)^2*(1+q p^2) by
          linear_combination -h1-h2]
        ring
  have hq4 : (1-u p^2)^2=(sin p.2)^4*q p^4 := by rw [←h1]; ring
  rw [hprim,hq4]
  unfold referenceTwist confluentTwistW
  change _ = _ + (sin p.2)^4*(-J*Z*(3*(1+q p^2)+(sin p.2)^2*Z^2)-
    2*J*a p^2*u p*q p^4/(r p^2+a p^2*u p^2))
  linear_combination -2*J*hdiff

theorem confluentTwistW_smooth (J : ℝ) {r a u q : OrbitPlane→ℝ}
    (hr : ContDiff ℝ ∞ r) (ha : ContDiff ℝ ∞ a)
    (hu : ContDiff ℝ ∞ u) (hq : ContDiff ℝ ∞ q)
    (heq : ∀p, (sin p.2)^2*q p^2=1-u p^2)
    (haxis : ∀p, sin p.2=0→u p=cos p.2)
    (hden : ∀p,r p^2+a p^2*u p^2≠0) :
    ContDiff ℝ ∞ (confluentTwistW J r a u q) := by
  have hZ := polarCosDifference_smooth hu hq heq haxis
  unfold confluentTwistW
  exact (by fun_prop : ContDiff ℝ ∞
    (fun p=> -J*polarCosDifference u q p*(3*(1+q p^2)+(sin p.2)^2*(polarCosDifference u q p)^2))).sub
    ((by fun_prop : ContDiff ℝ ∞ (fun p=>2*J*a p^2*u p*q p^4)).div (by fun_prop) hden)

theorem continuous_fourth_twist_unique {S : Space} (T : GlobalTwist S)
    {W W' : OrbitPlane→ℝ} (hW : Continuous W) (hW' : Continuous W')
    (h : ∀p,T.Y p=referenceTwist T.J p+(sin p.2)^4*W p)
    (h' : ∀p,T.Y p=referenceTwist T.J p+(sin p.2)^4*W' p) :
    W = W' := by
  funext p
  apply eq_all_y hW hW' _ p
  intro z hz
  apply mul_left_cancel₀ (pow_ne_zero 4 hz)
  linarith [h z,h' z]

namespace Kerr
variable (P : SubextremalKerrDeSitterParams) (C : RadialClock P) (D : AngleClock P)

theorem regular_twist_closed_algebra (hEin : ∀ q∈exteriorRectDomain4,∀ α β,
    ricci4 (modelMetric P C D) q α β = P.Λ * modelMetric P C D q α β)
    (T : GlobalTwist (realized P C D hEin)) :
    let W := confluentTwistW T.J (r P C) (fun _=>P.a) (u P D)
      (fun p=>Polar.quotient D p.2)
    ContDiff ℝ ∞ W ∧ IsReflectedEven2D W ∧
      ∀p,T.Y p=referenceTwist T.J p+(sin p.2)^4*W p := by
  dsimp only
  let W := confluentTwistW T.J (r P C) (fun _=>P.a) (u P D)
      (fun p=>Polar.quotient D p.2)
  have hs : ContDiff ℝ ∞ W :=
    confluentTwistW_smooth _ ((Radial.r_smooth P C).comp contDiff_fst)
      contDiff_const (u_smooth P D)
      ((Polar.quotient_smooth D (div_nonneg P.Λ_pos.le (by norm_num))).comp contDiff_snd)
      (fun p=>polar_quotient_sq D p.2) (fun _ h=>polar_axis_cos D h)
      (fun p=>(sig_pos P C D p).ne')
  have hW (p : OrbitPlane) : T.Y p=referenceTwist T.J p+(sin p.2)^4*W p := by
    rw [twist_closed_algebra P C D hEin T]
    exact confluentTwistW_factor _ _ _ _ _
      (fun p=>polar_quotient_sq D p.2) (fun _ h=>polar_axis_cos D h)
      (fun p=>(sig_pos P C D p).ne') p
  obtain ⟨W',hs',hr',hW'⟩ := T.exists_regularProfile
  refine ⟨hs,?_,hW⟩
  change IsReflectedEven2D W
  rw [continuous_fourth_twist_unique T hs.continuous hs'.continuous hW hW']
  exact hr'
end Kerr

namespace Nariai
variable (Q : KerrNariaiParams) (C : AngleClock Q)

theorem regular_twist_closed_algebra (hEin : ∀ q∈exteriorRectDomain4,∀ α β,
    ricci4 (modelMetric Q C) q α β = Q.Λ * modelMetric Q C q α β)
    (T : GlobalTwist (realized Q C hEin)) :
    let W := confluentTwistW T.J (fun _=>sqrt (radiusSq Q))
      (fun _=>Q.s_p*sqrt (radiusSq Q)) (fun p=>Polar.u C p.2)
      (fun p=>Polar.quotient C p.2)
    ContDiff ℝ ∞ W ∧ IsReflectedEven2D W ∧
      ∀p,T.Y p=referenceTwist T.J p+(sin p.2)^4*W p := by
  dsimp only
  let W := confluentTwistW T.J (fun _=>sqrt (radiusSq Q))
      (fun _=>Q.s_p*sqrt (radiusSq Q)) (fun p=>Polar.u C p.2)
      (fun p=>Polar.quotient C p.2)
  have hn (p : OrbitPlane) : (sqrt (radiusSq Q))^2+
      (Q.s_p*sqrt (radiusSq Q))^2*(Polar.u C p.2)^2 ≠ 0 := by
    exact (add_pos_of_pos_of_nonneg (sq_pos_of_pos (sqrt_pos.mpr (radiusSq_pos Q)))
      (mul_nonneg (sq_nonneg _) (sq_nonneg _))).ne'
  have hs : ContDiff ℝ ∞ W :=
    confluentTwistW_smooth _ contDiff_const contDiff_const
      ((Polar.u_smooth C (polConst_pos Q).le).comp contDiff_snd)
      ((Polar.quotient_smooth C (polConst_pos Q).le).comp contDiff_snd)
      (fun p=>polar_quotient_sq C p.2) (fun _ h=>polar_axis_cos C h) hn
  have hW (p : OrbitPlane) : T.Y p=referenceTwist T.J p+(sin p.2)^4*W p := by
    rw [twist_common_algebra Q C hEin T]
    exact confluentTwistW_factor _ _ _ _ _
      (fun p=>polar_quotient_sq C p.2) (fun _ h=>polar_axis_cos C h) hn p
  obtain ⟨W',hs',hr',hW'⟩ := T.exists_regularProfile
  refine ⟨hs,?_,hW⟩
  change IsReflectedEven2D W
  rw [continuous_fourth_twist_unique T hs.continuous hs'.continuous hW hW']
  exact hr'
end Nariai

theorem swap_regular_twist_algebra (S : Space) (T : GlobalTwist S)
    (R : GlobalTwist (HorizonReversal.swap S)) {W : OrbitPlane→ℝ}
    (hW : ∀p,T.Y p=referenceTwist T.J p+(sin p.2)^4*W p) (p : OrbitPlane) :
    R.Y p=referenceTwist R.J p+(sin p.2)^4*(-W (HorizonReversal.orbitRev p)) := by
  rw [swap_twist_algebra S T R,swap_twist_charge S T R]
  dsimp only
  rw [hW]
  simp [referenceTwist,HorizonReversal.orbitRev]
  ring

end TruthMines.Results.KerrDeSitterUniqueness.ModelRealization
end
