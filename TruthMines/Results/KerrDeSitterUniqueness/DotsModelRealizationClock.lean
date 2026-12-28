/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.IsothermalAngles
public import TruthMines.Results.KerrDeSitterUniqueness.SmoothAxisDivision
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic

/-! # Normalized smooth reflected isothermal clocks

The angle is the genuine inverse of the positive speed integral,
normalized to carry the two endpoints to 0 and π. Its signed sine
has a positive smooth even quotient by the rectangular sine,
including both endpoints. -/

@[expose] public noncomputable section
open Set Filter Real
open scoped ContDiff Topology
namespace TruthMines.Results.KerrDeSitterUniqueness.ModelRealization
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Background
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open SmoothAxisDivision

variable {f : ℝ → ℝ} {m M : ℝ} (C : Clock f m M)

def clockScale : ℝ := C.time π / π

def clockAngle (x : ℝ) : ℝ := C.time.symm (clockScale C * x)

def clockAngleInv (t : ℝ) : ℝ := C.time t / clockScale C

theorem clockScale_pos : 0 < clockScale C := by
  apply div_pos _ pi_pos
  simpa only [C.zero] using C.time.strictMono pi_pos

theorem clockAngle_zero : clockAngle C 0 = 0 := by
  unfold clockAngle
  rw [mul_zero, ← C.zero, C.time.symm_apply_apply, C.zero]

theorem clockAngle_pi : clockAngle C π = π := by
  unfold clockAngle clockScale
  rw [div_mul_cancel₀ _ pi_ne_zero, C.time.symm_apply_apply]

theorem clockAngle_strictMono : StrictMono (clockAngle C) :=
  C.time.symm.strictMono.comp (fun _ _ h => mul_lt_mul_of_pos_left h (clockScale_pos C))

theorem clockAngleInv_left (x : ℝ) : clockAngleInv C (clockAngle C x) = x := by
  simp [clockAngleInv,clockAngle, mul_div_cancel_left₀ _ (clockScale_pos C).ne']

theorem clockAngleInv_right (t : ℝ) : clockAngle C (clockAngleInv C t) = t := by
  unfold clockAngle clockAngleInv
  rw [show clockScale C * (C.time t / clockScale C) = C.time t by
    field_simp [(clockScale_pos C).ne'], C.time.symm_apply_apply]

theorem clockAngle_mem (x : ℝ) :
    clockAngle C x ∈ Ioo 0 π ↔ x ∈ Ioo 0 π := by
  constructor
  · intro h
    have h₀ : clockAngle C 0 < clockAngle C x := by simpa only [clockAngle_zero] using h.1
    have hπ : clockAngle C x < clockAngle C π := by simpa only [clockAngle_pi] using h.2
    exact ⟨(clockAngle_strictMono C).lt_iff_lt.mp h₀, (clockAngle_strictMono C).lt_iff_lt.mp hπ⟩
  · intro h
    exact ⟨by simpa only [clockAngle_zero] using clockAngle_strictMono C h.1,
      by simpa only [clockAngle_pi] using clockAngle_strictMono C h.2⟩

theorem clockAngle_rate (x : ℝ) :
    HasDerivAt (clockAngle C) (clockScale C * f (clockAngle C x)) x := by
  convert (C.inverseDerivative (clockScale C * x)).comp x
    ((hasDerivAt_id x).const_mul (clockScale C)) using 1
  · rfl
  · simp only [clockAngle]; ring

theorem clock_smooth (hf : ContDiff ℝ ∞ f) (hpos : ∀ x, 0 < f x) :
    ContDiff ℝ ∞ C.time := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun x => (C.derivative x).differentiableAt,?_⟩
  rw [show deriv (C.time : ℝ → ℝ) = fun x => (f x)⁻¹ from
    funext fun x => (C.derivative x).deriv]
  exact hf.inv (fun x => (hpos x).ne')

theorem clockAngle_smooth (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (clockAngle C) := by
  rw [contDiff_infty]
  intro n
  induction n with
  | zero =>
    exact contDiff_zero.mpr (C.time.symm.continuous.comp (continuous_const.mul continuous_id))
  | succ n ih =>
    rw [Nat.cast_succ]
    apply contDiff_succ_iff_deriv.mpr
    refine ⟨fun x => (clockAngle_rate C x).differentiableAt,by simp,?_⟩
    rw [show deriv (clockAngle C) = fun x => clockScale C * f (clockAngle C x) from
      funext fun x => (clockAngle_rate C x).deriv]
    exact contDiff_const.mul ((contDiff_infty.mp hf n).comp ih)

theorem clockAngleInv_smooth (hf : ContDiff ℝ ∞ f) (hpos : ∀ x, 0 < f x) :
    ContDiff ℝ ∞ (clockAngleInv C) := (clock_smooth C hf hpos).div_const _

private theorem constant_of_zero_rate (g : ℝ → ℝ) (hg : ∀ x, HasDerivAt g 0 x)
    (x y : ℝ) : g x = g y := by
  have hD : Differentiable ℝ g := fun t => (hg t).differentiableAt
  have hm : Monotone g := monotone_of_deriv_nonneg hD (fun t => by rw [(hg t).deriv])
  have ha : Antitone g := antitone_of_deriv_nonpos hD (fun t => by rw [(hg t).deriv])
  rcases le_total x y with h|h
  · exact le_antisymm (hm h) (ha h)
  · exact le_antisymm (ha h) (hm h)

theorem clock_reflect_zero (h : ∀ x, f (-x) = f x) (x : ℝ) :
    C.time (-x) = - C.time x := by
  let g : ℝ → ℝ := fun t => C.time (-t) + C.time t
  have D (t : ℝ) : HasDerivAt g 0 t := by
    convert ((C.derivative (-t)).comp t ((hasDerivAt_id t).neg)).add
      (C.derivative t) using 1
    · rfl
    · rw [h]; ring
  have e := constant_of_zero_rate g D x 0
  dsimp [g] at e
  rw [neg_zero,C.zero] at e
  linarith

theorem clock_reflect_pi (h : ∀ x, f (2*π-x) = f x) (x : ℝ) :
    C.time (2*π-x) = 2*C.time π - C.time x := by
  let g : ℝ → ℝ := fun t => C.time (2*π-t) + C.time t
  have D (t : ℝ) : HasDerivAt g 0 t := by
    convert ((C.derivative (2*π-t)).comp t ((hasDerivAt_id t).const_sub (2*π))).add
      (C.derivative t) using 1
    · rfl
    · rw [h]; ring
  have e := constant_of_zero_rate g D x π
  dsimp [g] at e
  rw [show 2*π-π=π by ring] at e
  linarith

theorem clockAngle_reflect_zero (h : ∀ x, f (-x) = f x) (x : ℝ) :
    clockAngle C (-x) = -clockAngle C x := by
  apply C.time.injective
  change C.time (C.time.symm (clockScale C * (-x))) =
    C.time (-(C.time.symm (clockScale C*x)))
  rw [C.time.apply_symm_apply, clock_reflect_zero C h,C.time.apply_symm_apply]
  ring

theorem clockAngle_reflect_pi (h : ∀ x, f (2*π-x) = f x) (x : ℝ) :
    clockAngle C (2*π-x) = 2*π-clockAngle C x := by
  apply C.time.injective
  unfold clockAngle
  rw [C.time.apply_symm_apply,clock_reflect_pi C h,C.time.apply_symm_apply]
  unfold clockScale
  field_simp [pi_ne_zero]

theorem clockAngle_sin_odd (h : ∀ x, f (-x) = f x) (x : ℝ) :
    sin (clockAngle C (-x)) = - sin (clockAngle C x) := by
  rw [clockAngle_reflect_zero C h, sin_neg]

theorem clockAngle_sin_periodic (h₀ : ∀ x, f (-x) = f x)
    (hπ : ∀ x, f (2*π-x) = f x) :
    Function.Periodic (fun x=>sin (clockAngle C x)) (2*π) := by
  intro x
  change sin (clockAngle C (x+2*π)) = sin (clockAngle C x)
  rw [show x+2*π=2*π-(-x) by ring,clockAngle_reflect_pi C hπ,clockAngle_reflect_zero C h₀]
  rw [sub_neg_eq_add, add_comm (2*π),sin_add_two_pi]

/-- Globally regular quotient of the signed angle sine by the signed
rectangular sine. The values at the axis are the derivative limits. -/
def clockSineQuot (x : ℝ) : ℝ :=
  if sin x=0 then (cos (clockAngle C x) * (clockScale C * f (clockAngle C x))) / cos x
  else sin (clockAngle C x) / sin x

theorem clockSineQuot_smooth (hf : ContDiff ℝ ∞ f)
    (h₀ : ∀ x, f (-x) = f x) (hπ : ∀ x, f (2*π-x) = f x) :
    ContDiff ℝ ∞ (clockSineQuot C) := by
  let H : ℝ × ℝ → ℝ := fun p => sin (clockAngle C p.1)
  have Hs : ContDiff ℝ ∞ H := (Real.contDiff_sin.comp (clockAngle_smooth C hf)).comp contDiff_fst
  have Hv (p : ℝ × ℝ) (h : sin p.1=0) : H p=0 :=
    odd_periodic_vanish (clockAngle_sin_periodic C h₀ hπ) (clockAngle_sin_odd C h₀) h
  let L : ℝ → ℝ × ℝ := fun x => (x,0)
  have Ls : ContDiff ℝ ∞ L := contDiff_id.prodMk contDiff_const
  have Eq : clockSineQuot C = smoothSinQuotientX H ∘ L := by
    funext x
    have E : orbitD 0 H (L x) = cos (clockAngle C x) * (clockScale C * f (clockAngle C x)) := by
      have d : HasDerivAt (fun y:ℝ => H (L y)) (orbitD 0 H (L x)) x := by
        exact (Hs.differentiable (by simp) (L x)).hasFDerivAt.comp_hasDerivAt x
          ((hasDerivAt_id x).prodMk (hasDerivAt_const x (0:ℝ)))
      have d' : HasDerivAt (fun y:ℝ => H (L y)) _ x := (clockAngle_rate C x).sin
      exact d.unique d'
    simp only [clockSineQuot, Function.comp_apply, smoothSinQuotientX, L, H]
    exact congrArg (fun a => if sin x=0 then a / cos x else sin (clockAngle C x) / sin x) E.symm
  rw [Eq]
  exact (smooth_sin_quotient_x Hs Hv).comp Ls

theorem clockSineQuot_factor (h₀ : ∀ x, f (-x) = f x)
    (hπ : ∀ x, f (2*π-x) = f x) (x : ℝ) :
    sin (clockAngle C x) = sin x * clockSineQuot C x := by
  by_cases h : sin x=0
  · rw [h,zero_mul]
    exact odd_periodic_vanish (clockAngle_sin_periodic C h₀ hπ) (clockAngle_sin_odd C h₀) h
  · rw [clockSineQuot,ite_eq_right h]
    field_simp

theorem clockSineQuot_even_zero (h₀ : ∀ x, f (-x)=f x) (x : ℝ) :
    clockSineQuot C (-x) = clockSineQuot C x := by
  unfold clockSineQuot
  rw [clockAngle_reflect_zero C h₀,sin_neg,sin_neg,cos_neg,cos_neg,h₀]
  by_cases h : sin x=0
  · simp [h]
  · simp [h]

theorem clockSineQuot_even_pi (hπ : ∀ x, f (2*π-x)=f x) (x : ℝ) :
    clockSineQuot C (2*π-x) = clockSineQuot C x := by
  unfold clockSineQuot
  rw [clockAngle_reflect_pi C hπ,sin_two_pi_sub,sin_two_pi_sub,
    cos_two_pi_sub,cos_two_pi_sub,hπ]
  by_cases h : sin x=0
  · simp [h]
  · simp [h]

theorem clockSineQuot_zero :
    clockSineQuot C 0 = clockScale C * f 0 := by
  simp [clockSineQuot,clockAngle_zero]

theorem clockSineQuot_pi :
    clockSineQuot C π = clockScale C * f π := by
  simp [clockSineQuot,clockAngle_pi]

theorem clockSineQuot_pos (hpos : ∀ x, 0<f x) {x : ℝ} (hx : x ∈ Icc 0 π) :
    0 < clockSineQuot C x := by
  rcases eq_or_lt_of_le hx.1 with h|h
  · rw [← h,clockSineQuot_zero]
    exact mul_pos (clockScale_pos C) (hpos 0)
  rcases eq_or_lt_of_le hx.2 with h'|h'
  · rw [h',clockSineQuot_pi]
    exact mul_pos (clockScale_pos C) (hpos π)
  have hx' : x∈Ioo 0 π := ⟨h,h'⟩
  have ht := (clockAngle_mem C x).2 hx'
  have sx := sin_pos_of_pos_of_lt_pi h h'
  rw [clockSineQuot,ite_eq_right sx.ne']
  exact div_pos (sin_pos_of_pos_of_lt_pi ht.1 ht.2) sx

end TruthMines.Results.KerrDeSitterUniqueness.ModelRealization
