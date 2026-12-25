module

public import TruthMines.Results.HighGirthDegeneracy.Fair

/-!
# Explicit rational parameters for the independent set rounds
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.HighGirthDegeneracy

variable {V : Type*}

variable {d m t k b s n : ℕ} {a : ℚ}

private theorem half_power {x : ℚ} (lo : 0 ≤ x) (hi : x ≤ 1) (r : ℕ) :
    (1+x)^r * (1-x)^r ≤ 1 := by
  rw [← mul_pow]
  exact pow_le_one₀ (mul_nonneg (by linarith) (by linarith)) (by nlinarith [sq_nonneg x])

/-- Choose a = 1/(8m). It is convenient to work with the multiplicative identity. -/
structure Parameters (a : ℚ) (m : ℕ) : Prop where
  pos : 0 < a
  small : a ≤ 1/4
  scale : 8 * m * a = 1

theorem parameters (hm : 0 < m) : Parameters (1/(8*m)) m := by
  have h : (1 : ℚ) ≤ m := by exact_mod_cast hm
  constructor
  · positivity
  · rw [div_le_iff₀ (by positivity)]
    linarith
  · exact mul_div_cancel₀ _ (by positivity)

theorem Parameters.budget (p : Parameters a m) (large : 4 * 2^t ≤ m)
    (bound : d ≤ m*t) : 16*a^2*(1+4*a)^d ≤ a/2 := by
  have pos := p.pos
  have small := p.small
  have scale := p.scale
  have low : (1 : ℚ)/2 ≤ (1-4*a)^m := by
    rw [sub_eq_add_neg]
    refine le_trans ?_ (one_add_mul_le_pow (by linarith) m)
    linarith
  have block : (1+4*a)^m ≤ 2 := by
    have hh := half_power (by linarith : 0 ≤ 4*a) (by linarith) m
    nlinarith only [hh, mul_le_mul_of_nonneg_left low (show 0 ≤ (1+4*a)^m by positivity)]
  have many : (1+4*a)^d ≤ 2^t := by
    refine (pow_le_pow_right₀ (by linarith : 1 ≤ 1+4*a) bound).trans ?_
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) block t
  refine (mul_le_mul_of_nonneg_left many (by positivity : 0 ≤ 16*a^2)).trans ?_
  have h : (4 : ℚ)*2^t ≤ m := by exact_mod_cast large
  have h' : 32*a*2^t ≤ 1 := by nlinarith only [scale, mul_le_mul_of_nonneg_left h pos.le]
  nlinarith only [mul_le_mul_of_nonneg_left h' pos.le]

theorem Parameters.decay (p : Parameters a m) : (1-a/2)^(16*m) ≤ 1/2 := by
  have pos := p.pos
  have small := p.small
  have hh := half_power (by linarith : 0 ≤ a/2) (by linarith) (16*m)
  have low : 2 ≤ (1+a/2)^(16*m) := by
    refine le_trans ?_ (one_add_mul_le_pow (by linarith) (16*m))
    push_cast
    linarith [p.scale]
  have nn := pow_nonneg (by linarith : 0 ≤ 1-a/2) (16*m)
  nlinarith only [hh, mul_le_mul_of_nonneg_right low nn]

theorem Parameters.enough (p : Parameters a m) (hd : 0 < d) (size : n ≤ 2^(d^k))
    (stride : d ≤ b*s) :
    (n : ℚ) * 2^(d^k) * ((1-a/2)^(s^k))^(48*m*b^k) < 1 := by
  have pos := p.pos
  have small := p.small
  have cnt : (n : ℚ)*2^(d^k) ≤ 2^(2*d^k) := by
    rw [two_mul, pow_add]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast size) (by positivity)
  have decay : ((1-a/2)^(s^k))^(48*m*b^k) ≤ (1/2)^(3*d^k) := by
    rw [← pow_mul]
    have it : 16*m*(3*d^k) ≤ s^k*(48*m*b^k) := by
      have hh := Nat.mul_le_mul_left (48*m) (Nat.pow_le_pow_left stride k)
      rw [mul_pow] at hh
      nlinarith only [hh]
    have nn : 0 ≤ 1-a/2 := by linarith
    refine (pow_le_pow_of_le_one nn (by linarith) it).trans ?_
    rw [pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg nn _) p.decay _
  refine lt_of_le_of_lt (mul_le_mul cnt decay
    (pow_nonneg (pow_nonneg (by linarith) _) _) (by positivity)) ?_
  rw [div_pow, one_pow, ← mul_div_assoc, mul_one, div_lt_iff₀ (by positivity), one_mul]
  exact pow_lt_pow_right₀ (by norm_num) (by have := Nat.pow_pos hd (n := k); omega)

end TruthMines.Results.HighGirthDegeneracy
