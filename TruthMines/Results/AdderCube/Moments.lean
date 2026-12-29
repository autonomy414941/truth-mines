module

public import TruthMines.Results.AdderCube.Chords

/-!
# Moment estimates for the four-point law at conjugate exponent at least three
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.AdderCube

open Finset Function Real
open scoped Classical

namespace Index

variable (v : Index)

/-- Even moments of the symmetric variable with magnitudes extreme and radius. -/
def moment (k : ℕ) := v.outer * v.extreme^(2*k) + (1-v.outer)*v.radius^(2*k)

private theorem tau_cap (hq : 3 ≤ v.q) : v.tau ≤ 7/4 := by
  have hb : v.b ≤ 1/2 := by linarith [v.b_upper (k := 2) (by linarith)]
  refine (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3) hb).trans ?_
  rw [← sqrt_eq_rpow, sqrt_le_iff]
  norm_num

theorem second (hq : 3 ≤ v.q) : v.moment 1 ≤ v.b := by
  have ht := v.tau_pos
  have he : v.moment 1 = (v.tau-1)*(4*v.tau^2+7*v.tau+1)/(1+3*v.tau)^2 := by
    norm_num only [moment, outer, extreme, mul_pow, Nat.reduceMul, v.radius_sq]
    field_simp
    ring
  have hr : (2*v.tau+4)*(4*v.tau^2+7*v.tau+1) ≤ 5*(1+3*v.tau)^2 := by
    linarith only [mul_le_mul_of_nonneg_right (v.tau_cap hq) (sq_nonneg v.tau),
      sq_nonneg v.tau]
  have hs : v.tau-1 ≤ (2*v.tau+4)*v.b/5 := by linarith [v.low_chord hq]
  rw [he, div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hs
    (by positivity : 0 ≤ 4*v.tau^2+7*v.tau+1), mul_le_mul_of_nonneg_right hr v.pos.le]

private theorem fourth_formula :
    v.moment 2 = (v.tau-1)^2 * (((2*v.tau+1)^4+3*v.tau)/(1+3*v.tau)^3) := by
  have := v.tau_pos
  norm_num only [moment, outer, extreme, mul_pow, Nat.reduceMul]
  rw [show v.radius^4 = (v.radius^2)^2 by ring, v.radius_sq]
  field_simp
  ring

theorem fourth (hq : 3 ≤ v.q) : v.moment 2 ≤ 1 := by
  have ht := v.tau_pos
  have hu := v.tau_cap hq
  have ha : ((2*v.tau+1)^4+3*v.tau)/(1+3*v.tau)^3 ≤ 16/9 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [ht, sq_nonneg v.tau, mul_le_mul_of_nonneg_right hu (sq_nonneg v.tau),
      mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ v.tau^3)]
  have hs : (v.tau-1)^2 ≤ (3/4:ℝ)^2 :=
    pow_le_pow_left₀ (sub_pos.mpr v.tau_gt).le (by linarith) _
  rw [fourth_formula]
  exact (mul_le_mul_of_nonneg_left ha (sq_nonneg _)).trans (by linarith)

theorem fourth_small (hq : 4 ≤ v.q) : v.moment 2 ≤ 3*v.b^2 := by
  have ht := v.tau_pos
  have hh := v.middle_chord hq
  have hu : v.tau ≤ 3/2 := by linarith [v.b_upper (k := 3) (by linarith)]
  have ha : ((2*v.tau+1)^4+3*v.tau)/(1+3*v.tau)^3 ≤ 27/16 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [ht, sq_nonneg v.tau, mul_le_mul_of_nonneg_right hu (sq_nonneg v.tau),
      mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ v.tau^3)]
  have hs := pow_le_pow_left₀ (sub_pos.mpr v.tau_gt).le hh 2
  rw [fourth_formula]
  exact (mul_le_mul_of_nonneg_left ha (sq_nonneg _)).trans (by linarith)

private theorem extreme_sq (hq : 4 ≤ v.q) : v.extreme^2 ≤ 4*v.b := by
  have ht := v.tau_pos
  have hh := v.middle_chord hq
  have hu : v.tau ≤ 3/2 := by linarith [v.b_upper (k := 3) (by linarith)]
  have ha : (2*v.tau+1)^2 ≤ 3*(1+3*v.tau) := by nlinarith
  rw [extreme, mul_pow, v.radius_sq, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg (2*v.tau+1)),
    mul_le_mul_of_nonneg_right ha v.pos.le]

theorem sign_bounds (hq : 8 ≤ v.q) :
    v.extreme^2 ≤ 3*v.b ∧ v.radius^2 ≤ v.b/3 := by
  have ht := v.tau_gt
  have hh := v.small_chord hq
  have hu : v.tau ≤ 41/35 := by linarith [v.b_upper (k := 7) (by linarith)]
  have ha : (2*v.tau+1)^2 ≤ 5/2*(1+3*v.tau) := by nlinarith
  rw [extreme, mul_pow, v.radius_sq, ← mul_div_assoc, div_le_iff₀ (by linarith),
    div_le_iff₀ (by linarith)]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg (2*v.tau+1)),
      mul_le_mul_of_nonneg_right ha v.pos.le]
  nlinarith [v.pos]

private theorem step (hq : 4 ≤ v.q) (k : ℕ) :
    v.moment (k+1) ≤ v.moment k * (4*v.b) := by
  have ha : 0 ≤ 1-v.outer := by linarith [v.outer_le]
  have := v.outer_pos
  have := v.radius_pos
  have he := v.radius_pos.trans_le v.radius_le
  have h := v.extreme_sq hq
  have h' := (pow_le_pow_left₀ v.radius_pos.le v.radius_le 2).trans h
  simp only [moment, Nat.mul_add, Nat.mul_one, pow_add, add_mul, ← mul_assoc _ (_ ^ (2*k)) _]
  exact add_le_add (mul_le_mul_of_nonneg_left h (by positivity))
    (mul_le_mul_of_nonneg_left h' (by positivity))

theorem sixth (hq : 4 ≤ v.q) : v.moment 3 ≤ 12*v.b^3 := by
  exact (v.step hq 2).trans (by
    linarith only [mul_le_mul_of_nonneg_right (v.fourth_small hq) v.pos.le])

theorem eighth (hq : 4 ≤ v.q) : v.moment 4 ≤ 48*v.b^4 := by
  exact (v.step hq 3).trans (by
    linarith only [mul_le_mul_of_nonneg_right (v.sixth hq) v.pos.le])

end Index

end TruthMines.Results.AdderCube
