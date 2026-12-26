module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Primes at the cube-root scale

Only elementary Chebyshev bounds are needed.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.TorusShaping

open Finset Real Filter Chebyshev

def primes (q : ℕ) : Finset ℕ := (16 * q).primesLE \ q.primesLE

lemma mem_primes {q p : ℕ} : p ∈ primes q ↔ q < p ∧ p ≤ 16*q ∧ p.Prime := by
  unfold primes
  rw [Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨h, hp⟩,hne⟩
    exact ⟨lt_of_not_ge fun he => hne ⟨he,hp⟩,h,hp⟩
  · rintro ⟨h,hp,hq⟩
    exact ⟨⟨hp,hq⟩, fun e => h.not_ge e.1⟩

private lemma theta_lower_eventually :
    ∀ᶠ m : ℕ in atTop, 2 * (m : ℝ) / 5 ≤ theta m := by
  have hs : ∀ᶠ m : ℕ in atTop, log (m : ℝ) ≤ (1/16 : ℝ) * √(m : ℝ) := by
    have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).bound
        (by norm_num : (0:ℝ) < 1/16))
    filter_upwards [ht] with m hm
    simpa only [← Real.sqrt_eq_rpow, Real.norm_eq_abs, abs_of_nonneg (log_natCast_nonneg _),
      abs_of_nonneg (sqrt_nonneg _)] using hm
  filter_upwards [hs, eventually_ge_atTop 2] with m hm hm2
  have hmr : (2:ℝ) ≤ m := by exact_mod_cast hm2
  have hmx : (0:ℝ) < m := by linarith
  have hsqrt : √(m : ℝ) ≤ m := by
    apply (sqrt_le_iff).mpr
    exact ⟨hmx.le, by nlinarith⟩
  have hlog : log ((m : ℝ)+1) ≤ 2 * log m := by
    have h := log_le_log (by positivity : (0:ℝ) < m+1) (by nlinarith : (m:ℝ)+1 ≤ m^2)
    rw [Real.log_pow] at h
    norm_num at h
    exact h
  have hprod : √(m : ℝ) * log m ≤ m / 16 := by
    nlinarith only [mul_le_mul_of_nonneg_left hm (sqrt_nonneg (m : ℝ)), Real.sq_sqrt hmx.le]
  have h2 : (m : ℝ) * 0.69 ≤ m * log 2 := by
    exact mul_le_mul_of_nonneg_left (by linarith [Real.log_two_gt_d9]) hmx.le
  linarith [theta_ge m]

/-- Number of primes in (q,16q] suffices both for a dense marked grid
and for a polynomial total loss over all q³ coordinates. -/
theorem primes_large : ∀ᶠ q : ℕ in atTop,
    16 ≤ q ∧ 132 ≤ (primes q).card ∧ (q : ℝ) ≤ (primes q).card * Real.log q := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 theta_lower_eventually
  have hs : ∀ᶠ q : ℕ in atTop, log (q : ℝ) ≤ (1/132 : ℝ) * q := by
    have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (Real.isLittleO_log_id_atTop.bound (by norm_num : (0:ℝ) < 1/132))
    filter_upwards [ht] with q hq
    simpa only [id_eq, Real.norm_eq_abs, abs_of_nonneg (log_natCast_nonneg _),
      Nat.abs_cast] using hq
  filter_upwards [eventually_ge_atTop M, eventually_ge_atTop 16, hs] with q hqm hq hs'
  have hqr : (16:ℝ) ≤ q := by exact_mod_cast hq
  have hpos : 0 < (q : ℝ) := by linarith
  have ht := hM (16*q) (by omega)
  push_cast at ht
  have hh := theta_le_log4_mul_x hpos.le
  have h4 : Real.log 4 ≤ 2 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  have hlow : 2 * (q : ℝ) ≤ ∑ p ∈ primes q, Real.log p := by
    unfold primes
    rw [sum_sdiff_eq_sub (Nat.primesLE_mono (by omega : q ≤ 16*q)),
      ← theta_eq_sum_primesLE_log, ← theta_eq_sum_primesLE_log]
    push_cast
    linarith [mul_le_mul_of_nonneg_right h4 hpos.le]
  have hhigh : (∑ p ∈ primes q, Real.log p) ≤ (primes q).card * (2 * Real.log q) := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro p hp
    obtain ⟨hlt,hle,_⟩ := mem_primes.mp hp
    have hpr : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
    have hu : (p : ℝ) ≤ 16 * q := by exact_mod_cast hle
    have h := Real.log_le_log hpr (hu.trans (by nlinarith : (16:ℝ)*q ≤ (q:ℝ)^2))
    rw [Real.log_pow] at h
    norm_num at h
    exact h
  have hv : (q : ℝ) ≤ (primes q).card * Real.log q := by linarith
  refine ⟨hq,?_, hv⟩
  have ha := hv.trans (mul_le_mul_of_nonneg_left hs' (Nat.cast_nonneg _))
  have hb : (132 : ℝ) ≤ (primes q).card := by
    apply le_of_mul_le_mul_right _ hpos
    linarith
  exact_mod_cast hb

end TruthMines.Results.TorusShaping

end
