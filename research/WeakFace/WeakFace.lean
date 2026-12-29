import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Algebra in the singular weight, flat product and Lorentz basis estimates.
All frequency bounds hold for real data, with no angular lattice hypotheses.
-/

namespace WeakFace

/-- Mass coefficient in (5) of Weight.md. -/
theorem log_mass (r t : ℝ) (hr : 0 < r) (ht : 2 ≤ t) :
    2*t^3/r^4 ≤ -6*t/r^4 - 4*(t/r)^2*(-t/r^2) := by
  have ht' : 0 ≤ t := by linarith
  have h : 3 ≤ t^2 := by nlinarith
  have k := mul_le_mul_of_nonneg_left h ht'
  field_simp
  nlinarith

/-- The small interpolation remainder in Products.md can be paid for
with exactly one copy of the past norm. Here f^4 ≤ U^3 is normalized. -/
theorem product (f x y U c : ℝ) (hf : 0 ≤ f) (hx : 0 ≤ x) (hu : 0 ≤ U)
    (hc : 0 ≤ c) (hs : f ≤ x+y) (hp : f^4 ≤ U^3) (he : 4*y^2 ≤ c^3) :
    f^2 ≤ 2*x*f+c*U := by
  by_cases h : f ≤ 2*x
  · nlinarith only [mul_le_mul_of_nonneg_right h hf, mul_nonneg hc hu]
  have hy : f ≤ 2*y := by linarith
  have hl : f^2 ≤ c^3 := by nlinarith
  have hg : (f^2)^3 ≤ (c*U)^3 := by
    calc
      _ = f^2*f^4 := by ring
      _ ≤ c^3*U^3 := mul_le_mul hl hp (by positivity) (by positivity)
      _ = _ := by ring
  have hm : f^2 ≤ c*U := (pow_le_pow_iff_left₀ (by positivity) (by positivity)
    (by decide : (3:ℕ) ≠ 0)).mp hg
  exact hm.trans (le_add_of_nonneg_left (by positivity))

/-- Positive radial opening in the homogeneous inverse-form equation.
The last assumption bounds both the indefinite quadratic contribution
and the Taylor remainder as in section 2 of Boost.md. -/
theorem opening (f C d b p : ℝ) (hf : 0 ≤ f) (h1 : f ≤ 1) (hd : 0 ≤ d)
    (hc : 0 ≤ C) (hs : C*f ≤ 1/4)
    (hp : |p-(d+f*b^2)| ≤ C*(f*d+f^2*(d+b^2))) :
    (d+f*b^2)/2 ≤ p ∧ p ≤ 2*(d+f*b^2) := by
  have hfd := mul_le_mul_of_nonneg_left h1 (mul_nonneg (mul_nonneg hc hf) hd)
  have hCd := mul_le_mul_of_nonneg_right hs hd
  have hCb := mul_le_mul_of_nonneg_right hs (mul_nonneg hf (sq_nonneg b))
  have hpos := mul_nonneg hf (sq_nonneg b)
  obtain ⟨lo,hi⟩ := abs_le.mp hp
  constructor <;> linarith only [lo, hi, hfd, hCd, hCb, hpos, hd]

/-- A single scale d controls the null components and the compressed
coefficient x in the expanding column. C may bound both original columns. -/
theorem boost (u v m C x : ℝ) (hm : 1 ≤ m) (hc : 0 ≤ C)
    (hv : |v| ≤ u) (hq : 2*u*|v| ≤ m^2)
    (hx0 : x ≤ C) (hx1 : u*x ≤ m + |v| * C) :
    ∃ d : ℝ, 1 ≤ d ∧ d ≤ 1+u ∧ u/d ≤ m ∧ d*|v| ≤ m ∧ d*x ≤ 1+C := by
  have hu := (abs_nonneg v).trans hv
  have mp : 0 < m := by linarith
  by_cases h : u ≤ m
  · refine ⟨1, le_rfl, by linarith, by simpa using h, ?_, ?_⟩
    · simpa using hv.trans h
    · linarith
  have up : 0 < u := by linarith
  have hv' : |v| ≤ m := by
    by_contra! h'
    nlinarith only [hq, mul_lt_mul_of_pos_right (show m < u by linarith)
      (show 0 < |v| by linarith), mul_lt_mul_of_pos_left h' mp, sq_nonneg m]
  refine ⟨u/m, ?_, ?_, ?_, ?_, ?_⟩
  · exact (le_div_iff₀ mp).mpr (by linarith)
  · apply (div_le_iff₀ mp).mpr
    nlinarith
  · apply (div_le_iff₀ (div_pos up mp)).mpr
    field_simp
    exact le_rfl
  · rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ mp).mpr
    nlinarith
  · rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ mp).mpr
    linarith only [hx1, mul_le_mul_of_nonneg_right hv' hc]

end WeakFace
