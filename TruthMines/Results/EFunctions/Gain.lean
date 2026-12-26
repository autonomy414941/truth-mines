module

public import TruthMines.Results.EFunctions.Observations
import Mathlib.Tactic.GCongr

/-! # The strict exponent gap absorbs every exponential factor -/

@[expose] public section
noncomputable section

namespace TruthMines.EFunctions

open Filter
open scoped Nat

lemma gain {D J R B M : ℕ} (h : D + (M+2)*J < R*B)
    (e U : ℕ) {F L G H : ℝ} (hF : 0 ≤ F) (hL : 1 ≤ L) (hG : 1 ≤ G) (hH : 1 ≤ H) :
    ∀ᶠ t : ℕ in atTop, ∀ k : ℕ, k ≤ J*t →
      ‖((D*t)! : ℚ) * ↑(e^k : ℕ)‖ *
        (F * (t : ℝ)^(U+k) * G *
          ((H * (↑((D+1)*t : ℕ) : ℝ)^(M+1))^k * L^t) * Real.exp (t*G)) <
        (t : ℝ)^(R*t*B) := by
  let A := H*((D:ℝ)+1)^(M+1)
  have ha : 1 ≤ A := one_le_mul_of_one_le_of_one_le hH (one_le_pow₀ (by simp))
  let C := (D : ℝ)^D * (e+1 : ℝ)^J * (F+1) * 2^U * G * A^J * L * Real.exp G
  have hc : 0 ≤ C := by unfold C; positivity
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop C)]
    with t ht ht'
  intro k hk
  have ht1 : 1 ≤ (t : ℝ) := by exact_mod_cast ht
  have hfac : ‖((D*t)! : ℚ)‖ ≤ ((D : ℝ)*t)^(D*t) := by
    rw [norm_nat]; exact_mod_cast Nat.factorial_le_pow (D*t)
  have he : ‖(↑(e^k : ℕ) : ℚ)‖ ≤ (e+1 : ℝ)^(J*t) := by
    rw [norm_nat, Nat.cast_pow]
    exact (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right zero_le_one) _).trans
      (pow_le_pow_right₀ (by simp) hk)
  have hf : F ≤ (F+1)^t := (le_add_of_nonneg_right zero_le_one).trans
    (le_self_pow₀ (by linarith) ht.ne')
  have hu : (t : ℝ)^(U+k) ≤ (2^U)^t * (t : ℝ)^(J*t) := by
    rw [pow_add, ← pow_mul, mul_comm U, pow_mul]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast t.lt_two_pow_self.le : (t : ℝ) ≤ 2^t) U)
      (pow_le_pow_right₀ ht1 hk) (by positivity) (by positivity)
  have hpow : (H * (↑((D+1)*t : ℕ) : ℝ)^(M+1))^k ≤ (A * (t : ℝ)^(M+1))^(J*t) := by
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_pow _ _ (M+1), ← mul_assoc]
    exact pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le ha (one_le_pow₀ ht1)) hk
  rw [norm_mul, Real.exp_nat_mul]
  calc
    _ ≤ (((D : ℝ)*t)^(D*t) * (e+1 : ℝ)^(J*t)) *
        ((F+1)^t * ((2^U)^t * (t : ℝ)^(J*t)) * G^t *
        ((A * (t : ℝ)^(M+1))^(J*t) * L^t) * (Real.exp G)^t) := by
          have hg := le_self_pow₀ hG ht.ne'
          gcongr
    _ = C^t * (t : ℝ)^((D+(M+2)*J)*t) := by
      simp only [C, mul_pow, ← pow_mul, add_mul, pow_add]
      ring
    _ < (t : ℝ)^t * (t : ℝ)^((D+(M+2)*J)*t) :=
      mul_lt_mul_of_pos_right (pow_lt_pow_left₀ ht' hc ht.ne') (by positivity)
    _ ≤ _ := by
      rw [← pow_add, ← one_add_mul, mul_right_comm R t B]
      exact pow_le_pow_right₀ ht1 (Nat.mul_le_mul_right _ (by omega))

end TruthMines.EFunctions
