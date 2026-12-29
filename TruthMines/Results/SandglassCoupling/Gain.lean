module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-!
# Selecting the strength of the negative correlation

For a conditional bit of mean x, the coupling score U has conditional
mean zero, absolute value at most one, second moment at most 0.36 and
cross moment E[U bit] equal to gain(x). We need a large gain, subject
to these constraints and a quadratic bound on its loss under averaging.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Sandglass.Antithetic

open Real
open scoped Classical

def variance (x : ℝ) := x*(1-x)

def clamp (x : ℝ) := max (1/3) (min x (2/3))

def parabola (x c : ℝ) := 0.3 - 2/3*(x-0.5)^2 - 9/4*(x-c)^2

def cap (x : ℝ) := parabola x (clamp x)

def gain (x : ℝ) := max 0 (cap x)

theorem clamp_bounds (x : ℝ) : 1/3 ≤ clamp x ∧ clamp x ≤ 2/3 :=
  ⟨le_max_left ..,max_le (by norm_num) (min_le_right ..)⟩

theorem cap_max (x : ℝ) {c : ℝ} (hc : 1/3 ≤ c) (hc' : c ≤ 2/3) :
    parabola x c ≤ cap x := by
  have he : (x-clamp x)^2 ≤ (x-c)^2 := by
    rcases le_total x (1/3) with hx|hx
    · rw [clamp,max_eq_left ((min_le_left ..).trans hx)]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hx),sq_nonneg (c-1/3)]
    · rcases le_total x (2/3) with hx'|hx'
      · rw [clamp,min_eq_left hx',max_eq_right hx,sub_self,zero_pow (by decide)]
        exact sq_nonneg _
      · rw [clamp,min_eq_right hx',max_eq_right (by norm_num : (1:ℝ)/3 ≤ 2/3)]
        nlinarith only [mul_nonneg (sub_nonneg.mpr hc') (sub_nonneg.mpr hx'),sq_nonneg (c-2/3)]
  unfold cap parabola
  linarith

theorem gain_nonneg (x : ℝ) : 0 ≤ gain x := le_max_left ..

theorem gain_center (x : ℝ) : cap x ≤ 0.3 - 2/3*(x-0.5)^2 :=
  sub_le_self _ (by positivity)

theorem gain_le (x : ℝ) : gain x ≤ 0.3 :=
  max_le (by norm_num) ((gain_center x).trans (sub_le_self _ (by positivity)))

theorem gain_left {x : ℝ} (hx : 0 ≤ x) : gain x ≤ x := by
  rcases le_total (1/3) x with h|h
  · exact (gain_le x).trans (by linarith)
  refine max_le hx ?_
  rw [cap,clamp,max_eq_left ((min_le_left ..).trans h),parabola]
  linarith only [sq_nonneg (x-0.2)]

theorem gain_right {x : ℝ} (hx : x ≤ 1) : gain x ≤ 1-x := by
  rcases le_total x (2/3) with h|h
  · exact (gain_le x).trans (by linarith)
  refine max_le (sub_nonneg.mpr hx) ?_
  rw [cap,clamp,min_eq_right h,max_eq_right (by norm_num : (1:ℝ)/3 ≤ 2/3),parabola]
  linarith only [sq_nonneg (x-0.8)]

theorem gain_moment {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    gain x ^ 2 ≤ 0.36 * variance x := by
  unfold variance
  rcases le_total x 0.2 with h|h
  · refine (pow_le_pow_left₀ (gain_nonneg _) (gain_left hx) 2).trans ?_
    nlinarith [mul_nonneg hx (sub_nonneg.mpr h)]
  rcases le_total 0.8 x with h'|h'
  · refine (pow_le_pow_left₀ (gain_nonneg _) (gain_right hx') 2).trans ?_
    nlinarith [mul_nonneg (sub_nonneg.mpr hx') (sub_nonneg.mpr h')]
  have hq : (x-0.5)^2 ≤ 0.09 := by nlinarith
  have hg : gain x ≤ 0.3-2/3*(x-0.5)^2 := max_le (by linarith) (gain_center x)
  refine (pow_le_pow_left₀ (gain_nonneg _) hg 2).trans ?_
  linarith only [mul_nonneg (sq_nonneg (x-0.5)) (sub_nonneg.mpr hq)]

theorem gain_support (x : ℝ) : ∃ d : ℝ, ∀ y : ℝ,
    gain x + d*(y-x) - 3*(y-x)^2 ≤ gain y := by
  rcases le_total (cap x) 0 with h|h
  · refine ⟨0,fun y ↦ le_trans ?_ (gain_nonneg y)⟩
    rw [gain,max_eq_left h]
    linarith only [sq_nonneg (y-x)]
  refine ⟨-4/3*(x-0.5)-9/2*(x-clamp x),fun y ↦ ?_⟩
  apply le_trans _ ((cap_max y (clamp_bounds x).1 (clamp_bounds x).2).trans (le_max_right ..))
  rw [gain,max_eq_right h,cap,parabola,parabola]
  linarith only [sq_nonneg (y-x)]


end TruthMines.Sandglass.Antithetic
