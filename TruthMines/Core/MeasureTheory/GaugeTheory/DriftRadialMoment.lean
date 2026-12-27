module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.Analytic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic

/-!
# Worst conditional field for one normalized spin tilt

The squared radius, rather than the radius, makes the logarithm of
the angular integral concave. This covers the SU(2) spin (n=1) and
its circle comparison (n=0), at arbitrary background magnitude.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.DriftRadial

open SU2WilsonBessel Set

def radial (n : ℕ) (t : ℝ) : ℝ := Real.log (angularMoment n 0 (Real.sqrt t))

def denom (n : ℕ) (t : ℝ) : ℝ :=
  2 * (2 * ((n+1 : ℕ) : ℝ) + Real.sqrt t * adjacentRatio (n+1) (Real.sqrt t))

theorem continuous_radial (n : ℕ) : Continuous (radial n) := by
  have h : Continuous (angularMoment n 0) :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_angularMoment n 0 x).continuousAt
  exact (h.comp Real.continuous_sqrt).log (fun y => (angularMoment_zero_pos _ _).ne')

theorem denom_ge (n : ℕ) (t : ℝ) : 4 * ((n+1 : ℕ) : ℝ) ≤ denom n t := by
  have hp := mul_nonneg (Real.sqrt_nonneg t)
    (adjacentRatio_nonneg (n+1) (Real.sqrt_nonneg t))
  unfold denom
  linarith

theorem mono_denom (n : ℕ) : Monotone (denom n) := by
  intro x y e
  have h := Real.sqrt_le_sqrt e
  have d := adjacentRatio_monoOn_nonneg (n+1) (Real.sqrt_nonneg x) (Real.sqrt_nonneg y) h
  exact mul_le_mul_of_nonneg_left (add_le_add (le_refl _)
    (mul_le_mul h d (adjacentRatio_nonneg (n+1) (Real.sqrt_nonneg x))
      (Real.sqrt_nonneg y))) (by norm_num)

theorem hasDeriv_radial (n : ℕ) {x : ℝ} (h : 0 < x) :
    HasDerivAt (radial n) (1 / denom n x) x := by
  have a := ((hasDerivAt_angularMoment n 0 (Real.sqrt x)).log
    (angularMoment_zero_pos n (Real.sqrt x)).ne').comp x (Real.hasDerivAt_sqrt h.ne')
  have hr := Real.sqrt_pos.mpr h
  have h₁ : 0 < 2 * ((n+1 : ℕ) : ℝ) +
      Real.sqrt x * adjacentRatio (n+1) (Real.sqrt x) :=
    add_pos_of_pos_of_nonneg (by positivity)
      (mul_nonneg hr.le (adjacentRatio_nonneg (n+1) hr.le))
  have e : adjacentRatio n (Real.sqrt x) * (1 / (2 * Real.sqrt x)) = 1 / denom n x := by
    rw [adjacentRatio_eq_cf]
    unfold denom
    field_simp
  rw [← e]
  exact a

theorem concave (n : ℕ) : ConcaveOn ℝ (Ici 0) (radial n) := by
  apply AntitoneOn.concaveOn_of_deriv (convex_Ici _) (continuous_radial n).continuousOn
  · rw [interior_Ici]
    intro x hx
    exact (hasDeriv_radial n hx).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro x hx y hy hxy
    rw [(hasDeriv_radial n hx).deriv,(hasDeriv_radial n hy).deriv]
    exact one_div_le_one_div_of_le ((by positivity : 0 < 4 * ((n+1 : ℕ) : ℝ)).trans_le
      (denom_ge n x)) (mono_denom n hxy)

theorem increment (n : ℕ) {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    radial n (x+t) - radial n x ≤ t/(4*((n+1 : ℕ) : ℝ)) := by
  rcases ht.eq_or_lt with h|h
  · simp [← h]
  obtain ⟨y, hy, he⟩ := exists_hasDerivAt_eq_slope (radial n) (fun y => 1 / denom n y)
    (show x < x+t by linarith) (continuous_radial n).continuousOn
    (fun u hu => hasDeriv_radial n (hx.trans_lt hu.1))
  rw [show x+t-x=t by ring] at he
  have le := one_div_le_one_div_of_le (by positivity : 0 < 4 * ((n+1 : ℕ) : ℝ))
    (denom_ge n y)
  rw [he,div_le_iff₀ h] at le
  rwa [one_div,inv_mul_eq_div] at le

theorem difference (n : ℕ) {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    radial n (x+t) - radial n x ≤ radial n t - radial n 0 := by
  rcases lt_or_eq_of_le (add_nonneg hx ht) with h|h
  · have hp := div_nonneg hx h.le
    have hq := div_nonneg ht h.le
    have hw : t/(x+t) + x/(x+t) = 1 := by field_simp; ring
    have a := (concave n).2 (x := 0) (y := x+t) le_rfl h.le hq hp hw
    have b := (concave n).2 (x := 0) (y := x+t) le_rfl h.le hp hq
      (by rw [add_comm]; exact hw)
    simp only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ _ h.ne'] at a b
    linarith only [a,b, congrArg (fun z => z * radial n 0) hw,
      congrArg (fun z => z * radial n (x+t)) hw]
  · obtain rfl : x = 0 := by linarith
    simp

/-- Take x to be the squared norm of the midpoint field, t that of the
added field. The parallelogram identity is the only geometric input. -/
theorem worst (n : ℕ) {x t a b : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b = 2*(x+t)) :
    radial n a + radial n b - 2*radial n x ≤ 2*(radial n t - radial n 0) := by
  have u := (concave n).2 (x := a) (y := b) ha hb (by norm_num : 0 ≤ (1/2:ℝ))
    (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)
  simp only [smul_eq_mul] at u
  rw [show 1/2*a+1/2*b = x+t by linarith] at u
  linarith only [u, difference n hx ht]

theorem sphere3 {x t a b : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b = 2*(x+t)) :
    radial 1 a + radial 1 b - 2*radial 1 x ≤ t/4 := by
  have e := increment 1 (x := 0) le_rfl ht
  norm_num at e
  linarith only [worst 1 hx ht ha hb h,e]

end TruthMines.Core.MeasureTheory.GaugeTheory.DriftRadial
