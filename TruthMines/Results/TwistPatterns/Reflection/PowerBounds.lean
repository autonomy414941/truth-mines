-- SPDX-License-Identifier: Apache-2.0
-- Adapted for Truth Mines from Gu–Iskander, selberg-class-counterexamples (bee3461a),
-- Reflection/UBound.lean. Changed imports, module boundaries and namespace.
module

public import TruthMines.Results.TwistPatterns.Reflection.Summability

@[expose] public section
noncomputable section

open Complex MeasureTheory Filter Set Topology Metric
open scoped ComplexConjugate

namespace TruthMines.Results.TwistPatterns.Reflection
namespace Data

variable {ι : Type*} [DecidableEq ι] (A : Data ι)

lemma τ_le (p : Nat.Primes) : A.τ p ≤ Real.log p * (p : ℝ) ^ (-A.a) := by
  unfold τ
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by linarith [prime_two_le p]) A.θ_sub_le)
    (Real.log_nonneg (by linarith [prime_two_le p]))

lemma norm_cpow_le (p : Nat.Primes) (k : ℕ) {z : ℂ} (hz : A.lo ≤ z.re) :
    ‖(p : ℂ) ^ (-(((k : ℂ) + 2) * (1 / 2 + z)))‖ ≤ (p : ℝ) ^ (-(((k : ℝ) + 2) * A.a)) := by
  rw [norm_prime_cpow]
  apply Real.rpow_le_rpow_of_exponent_le (by linarith [prime_two_le p])
  have hre : (-(((k : ℂ) + 2) * (1 / 2 + z))).re = -(((k : ℝ) + 2) * (1 / 2 + z.re)) := by
    simp
  rw [hre]
  have : A.a ≤ 1 / 2 + z.re := by unfold lo at hz; unfold a; linarith
  have hk : (0 : ℝ) ≤ (k : ℝ) + 2 := by positivity
  nlinarith

lemma prime_rpow_le_two (p : Nat.Primes) {x : ℝ} (hx : 0 ≤ x) :
    (p : ℝ) ^ (-x) ≤ (2 : ℝ) ^ (-x) :=
  Real.rpow_le_rpow_of_nonpos two_pos (prime_two_le p) (by linarith)

lemma Uterm_norm_eq (T : Nat.Primes → ℝ) (i : ι) (z : ℂ) (p : Nat.Primes) (k : ℕ) :
    ‖A.Uterm T i z p k‖ ≤ |A.S.s p (k + 2) (T p)| *
      ‖(p : ℂ) ^ (-(((k : ℂ) + 2) * (1 / 2 + z)))‖ / ((k : ℝ) + 2) := by
  unfold Uterm
  rw [norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  have hk : ‖((k : ℂ) + 2)‖ = (k : ℝ) + 2 := by
    rw [show ((k : ℂ) + 2) = (((k : ℝ) + 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  rw [hk]
  have hv : ‖A.X.val i p‖ ^ (k + 2) ≤ 1 := pow_le_one₀ (norm_nonneg _) (A.X.val_norm i p)
  have hd : 0 < (k : ℝ) + 2 := by positivity
  gcongr
  calc |A.S.s p (k + 2) (T p)| * ‖A.X.val i p‖ ^ (k + 2) ≤ |A.S.s p (k + 2) (T p)| * 1 := by
        gcongr
    _ = _ := mul_one _

lemma rpow_neg_a_le_one (p : Nat.Primes) : (p : ℝ) ^ (-A.a) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by linarith [prime_two_le p]) (by linarith [A.a_gt])

lemma rpow_k_eq (p : Nat.Primes) (k : ℕ) :
    (p : ℝ) ^ (-(((k : ℝ) + 2) * A.a)) = ((p : ℝ) ^ (-A.a)) ^ (k + 2) := by
  rw [← Real.rpow_natCast ((p : ℝ) ^ (-A.a)) (k + 2), ← Real.rpow_mul (prime_pos p).le]
  push_cast; ring_nf

lemma rpow_four_eq (p : Nat.Primes) :
    ((p : ℝ) ^ (-A.a)) ^ 4 = (p : ℝ) ^ (-(4 * A.a)) := by
  rw [← Real.rpow_natCast ((p : ℝ) ^ (-A.a)) 4, ← Real.rpow_mul (prime_pos p).le]
  push_cast; ring_nf

lemma rpow_k_le (p : Nat.Primes) {k : ℕ} (hk : 2 ≤ k) :
    (p : ℝ) ^ (-(((k : ℝ) + 2) * A.a)) ≤ (p : ℝ) ^ (-(4 * A.a)) * A.ρ ^ (k - 2) := by
  have hp0 := prime_pos p
  have e : (p : ℝ) ^ (-(((k : ℝ) + 2) * A.a)) =
      (p : ℝ) ^ (-(4 * A.a)) * (p : ℝ) ^ (-(((k - 2 : ℕ) : ℝ) * A.a)) := by
    rw [← Real.rpow_add hp0]; congr 1; push_cast [Nat.cast_sub hk]; ring
  rw [e]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hp0.le _)
  unfold ρ
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  calc (p : ℝ) ^ (-(((k - 2 : ℕ) : ℝ) * A.a)) ≤ (2 : ℝ) ^ (-(((k - 2 : ℕ) : ℝ) * A.a)) :=
        prime_rpow_le_two p (by have := A.a_gt; positivity)
    _ = _ := by ring_nf

lemma ρ_sub_two_le {k : ℕ} (hk : 2 ≤ k) : A.ρ ^ (k - 2) ≤ 4 * A.ρ ^ k := by
  have e : A.ρ ^ k = A.ρ ^ (k - 2) * A.ρ ^ 2 := by rw [← pow_add]; congr 1; omega
  rw [e]
  have h := A.half_le_ρ
  have h0 : 0 ≤ A.ρ ^ (k - 2) := pow_nonneg A.ρ_pos.le _
  have h2 : 1 / 4 ≤ A.ρ ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h2 h0]

lemma one_le_four_ρ {k : ℕ} (hk : k < 2) : 1 ≤ 4 * A.ρ ^ k := by
  have := A.half_le_ρ
  interval_cases k
  · norm_num
  · simp; linarith

lemma w_ge (p : Nat.Primes) : (p : ℝ) ^ (-(4 * A.a)) ≤ A.w p := by
  have hlog : 0 ≤ Real.log p := Real.log_nonneg (by linarith [prime_two_le p])
  unfold w
  have h1 : 1 ≤ (1 + Real.log p) ^ 3 := one_le_pow₀ (by linarith)
  have h0 : 0 ≤ (p : ℝ) ^ (-(4 * A.a)) := Real.rpow_nonneg (prime_pos p).le _
  nlinarith

lemma Uterm_bound {T : Nat.Primes → ℝ} (hT : A.Admissible T) (i : ι) {z : ℂ} (hz : A.lo ≤ z.re)
    (p : Nat.Primes) (k : ℕ) :
    ‖A.Uterm T i z p k‖ ≤ 4 * (1 + A.P.CL) * A.w p * A.v k := by
  have hp2 := prime_two_le p
  have hp0 : (0 : ℝ) < p := by linarith
  have hlog : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
  have hc := A.norm_cpow_le p k hz
  have hb := A.Uterm_norm_eq T i z p k
  have hτ := A.τ_le p
  have hT1 := (hT p).1
  have hT2 := (hT p).2
  have hw0 := A.w_nonneg p
  have hvk := A.ρpow_le_v k
  have hCL := A.P.CL_ge
  have hpa : 0 ≤ (p : ℝ) ^ (-A.a) := Real.rpow_nonneg hp0.le _
  have hpa1 := A.rpow_neg_a_le_one p
  have hk2 : 0 < (k : ℝ) + 2 := by positivity
  have hn0 : 0 ≤ ‖(p : ℂ) ^ (-(((k : ℂ) + 2) * (1 / 2 + z)))‖ := norm_nonneg _
  rcases Nat.lt_or_ge k 2 with hk | hk
  · have hs : |A.S.s p (k + 2) (T p)| ≤ (Real.log p * (p : ℝ) ^ (-A.a)) ^ (k + 2) := by
      rw [A.S.s_low p (k + 2) (T p) (by omega) (by omega) hT2, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hT1.trans hτ) _
    have hmain : |A.S.s p (k + 2) (T p)| * ‖(p : ℂ) ^ (-(((k : ℂ) + 2) * (1 / 2 + z)))‖ ≤
        (1 + Real.log p) ^ 3 * (p : ℝ) ^ (-(4 * A.a)) := by
      calc _ ≤ (Real.log p * (p : ℝ) ^ (-A.a)) ^ (k + 2) * ((p : ℝ) ^ (-A.a)) ^ (k + 2) := by
            rw [← A.rpow_k_eq]; exact mul_le_mul hs hc hn0 (by positivity)
        _ = (Real.log p) ^ (k + 2) * ((p : ℝ) ^ (-A.a)) ^ (2 * (k + 2)) := by ring
        _ ≤ (1 + Real.log p) ^ 3 * ((p : ℝ) ^ (-A.a)) ^ 4 := by
            apply mul_le_mul _ (pow_le_pow_of_le_one hpa hpa1 (by omega)) (by positivity)
              (by positivity)
            calc (Real.log p) ^ (k + 2) ≤ (1 + Real.log p) ^ (k + 2) := by
                  gcongr; linarith
              _ ≤ (1 + Real.log p) ^ 3 := pow_le_pow_right₀ (by linarith) (by omega)
        _ = (1 + Real.log p) ^ 3 * (p : ℝ) ^ (-(4 * A.a)) := by rw [A.rpow_four_eq]
    have h4v : 1 ≤ 4 * A.v k := le_trans (A.one_le_four_ρ hk) (by linarith)
    calc ‖A.Uterm T i z p k‖ ≤ (1 + Real.log p) ^ 3 * (p : ℝ) ^ (-(4 * A.a)) / ((k : ℝ) + 2) :=
          hb.trans (div_le_div_of_nonneg_right hmain hk2.le)
      _ ≤ A.w p := div_le_self (by unfold w at hw0; exact hw0) (by linarith)
      _ = A.w p * 1 * 1 := by ring
      _ ≤ A.w p * (4 * A.v k) * (1 + A.P.CL) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left h4v hw0) (by linarith) zero_le_one
          positivity
      _ = 4 * (1 + A.P.CL) * A.w p * A.v k := by ring
  · have hs : |A.S.s p (k + 2) (T p)| ≤ A.P.CL := A.S.s_bound p (k + 2) (T p) (by omega) hT2
    have hpk := A.rpow_k_le p hk
    have hρk2 := A.ρ_sub_two_le hk
    have hw1 := A.w_ge p
    have hP4 : 0 ≤ (p : ℝ) ^ (-(4 * A.a)) := Real.rpow_nonneg hp0.le _
    calc ‖A.Uterm T i z p k‖ ≤ A.P.CL * ‖(p : ℂ) ^ (-(((k : ℂ) + 2) * (1 / 2 + z)))‖ / ((k : ℝ) + 2) :=
          hb.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hs hn0) hk2.le)
      _ ≤ A.P.CL * ‖(p : ℂ) ^ (-(((k : ℂ) + 2) * (1 / 2 + z)))‖ :=
          div_le_self (by positivity) (by linarith)
      _ ≤ A.P.CL * ((p : ℝ) ^ (-(4 * A.a)) * (4 * A.ρ ^ k)) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          exact hc.trans (hpk.trans (mul_le_mul_of_nonneg_left hρk2 hP4))
      _ = 4 * A.P.CL * (p : ℝ) ^ (-(4 * A.a)) * A.ρ ^ k := by ring
      _ ≤ 4 * (1 + A.P.CL) * A.w p * A.v k := by
          gcongr
          · exact pow_nonneg A.ρ_pos.le k
          · linarith


end Data
end TruthMines.Results.TwistPatterns.Reflection
