-- SPDX-License-Identifier: Apache-2.0
-- Adapted for Truth Mines from Gu–Iskander, selberg-class-counterexamples (bee3461a),
-- Reflection/UBound.lean. Changed imports, module boundaries and namespace.
module

public import TruthMines.Results.TwistPatterns.Reflection.PowerBounds

@[expose] public section
noncomputable section

open Complex MeasureTheory Filter Set Topology Metric
open scoped ComplexConjugate

namespace TruthMines.Results.TwistPatterns.Reflection
namespace Data

variable {ι : Type*} [DecidableEq ι] (A : Data ι)

lemma Uterm_sub_norm_eq (T T' : Nat.Primes → ℝ) (i : ι) (z : ℂ) (p : Nat.Primes) (k : ℕ) :
    ‖A.Uterm T i z p k - A.Uterm T' i z p k‖ ≤ |A.S.s p (k + 2) (T p) - A.S.s p (k + 2) (T' p)| *
      ‖(p : ℂ) ^ (-(((k : ℂ) + 2) * (1 / 2 + z)))‖ / ((k : ℝ) + 2) := by
  have e : A.Uterm T i z p k - A.Uterm T' i z p k =
      ((A.S.s p (k + 2) (T p) - A.S.s p (k + 2) (T' p) : ℝ) : ℂ) * A.X.val i p ^ (k + 2) *
        (p : ℂ) ^ (-(((k : ℂ) + 2) * (1 / 2 + z))) / ((k : ℂ) + 2) := by
    unfold Uterm; push_cast; ring
  rw [e, norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  have hk : ‖((k : ℂ) + 2)‖ = (k : ℝ) + 2 := by
    rw [show ((k : ℂ) + 2) = (((k : ℝ) + 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  rw [hk]
  have hv : ‖A.X.val i p‖ ^ (k + 2) ≤ 1 := pow_le_one₀ (norm_nonneg _) (A.X.val_norm i p)
  have hd : 0 < (k : ℝ) + 2 := by positivity
  gcongr
  calc _ * ‖A.X.val i p‖ ^ (k + 2) ≤ |A.S.s p (k + 2) (T p) - A.S.s p (k + 2) (T' p)| * 1 := by
        gcongr
    _ = _ := mul_one _

lemma Uterm_sub_bound {T T' : Nat.Primes → ℝ} (hT : A.Admissible T) (hT' : A.Admissible T') {lam : ℝ}
    (hl : ∀ p, |T p - T' p| ≤ lam * A.τ p) (i : ι) {z : ℂ} (hz : A.lo ≤ z.re)
    (p : Nat.Primes) (k : ℕ) :
    ‖A.Uterm T i z p k - A.Uterm T' i z p k‖ ≤ lam * (4 * (1 + A.P.CL) * A.w p * A.v k) := by
  have hp2 := prime_two_le p
  have hp0 : (0 : ℝ) < p := by linarith
  have hlog : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
  have hc := A.norm_cpow_le p k hz
  have hb := A.Uterm_sub_norm_eq T T' i z p k
  have hτ := A.τ_le p
  have hτ0 := A.τ_nonneg p
  have hT1 := (hT p).1
  have hT2 := (hT p).2
  have hT1' := (hT' p).1
  have hT2' := (hT' p).2
  have hlp := hl p
  have hlam : 0 ≤ lam := by
    have := (abs_nonneg (T p - T' p)).trans hlp
    exact nonneg_of_mul_nonneg_left this (A.τ_pos p)
  have hw0 := A.w_nonneg p
  have hvk := A.ρpow_le_v k
  have hCL := A.P.CL_ge
  have hpa : 0 ≤ (p : ℝ) ^ (-A.a) := Real.rpow_nonneg hp0.le _
  have hpa1 := A.rpow_neg_a_le_one p
  have hk2 : 0 < (k : ℝ) + 2 := by positivity
  have hn0 : 0 ≤ ‖(p : ℂ) ^ (-(((k : ℂ) + 2) * (1 / 2 + z)))‖ := norm_nonneg _
  have hτL : A.τ p ≤ Real.log p * (p : ℝ) ^ (-A.a) := hτ
  rcases Nat.lt_or_ge k 2 with hk | hk
  · have hs : |A.S.s p (k + 2) (T p) - A.S.s p (k + 2) (T' p)| ≤
        lam * (k + 2) * (Real.log p * (p : ℝ) ^ (-A.a)) ^ (k + 2) := by
      rw [A.S.s_low p (k + 2) (T p) (by omega) (by omega) hT2,
        A.S.s_low p (k + 2) (T' p) (by omega) (by omega) hT2']
      have hL : 0 ≤ Real.log p * (p : ℝ) ^ (-A.a) := mul_nonneg hlog hpa
      have ha1 : |T p| ≤ Real.log p * (p : ℝ) ^ (-A.a) := hT1.trans hτL
      have ha2 : |T' p| ≤ Real.log p * (p : ℝ) ^ (-A.a) := hT1'.trans hτL
      have hd : |T p - T' p| ≤ lam * (Real.log p * (p : ℝ) ^ (-A.a)) :=
        hlp.trans (mul_le_mul_of_nonneg_left hτL hlam)
      interval_cases k
      · have e : T p ^ (0 + 2) - T' p ^ (0 + 2) = (T p - T' p) * (T p + T' p) := by ring
        rw [e, abs_mul]
        calc |T p - T' p| * |T p + T' p| ≤ (lam * (Real.log p * (p : ℝ) ^ (-A.a))) *
              (2 * (Real.log p * (p : ℝ) ^ (-A.a))) := by
              apply mul_le_mul hd _ (abs_nonneg _) (by positivity)
              calc |T p + T' p| ≤ |T p| + |T' p| := abs_add_le _ _
                _ ≤ _ := by linarith
          _ = _ := by push_cast; ring
      · have e : T p ^ (1 + 2) - T' p ^ (1 + 2) =
            (T p - T' p) * (T p ^ 2 + T p * T' p + T' p ^ 2) := by ring
        rw [e, abs_mul]
        calc |T p - T' p| * |T p ^ 2 + T p * T' p + T' p ^ 2| ≤
              (lam * (Real.log p * (p : ℝ) ^ (-A.a))) * (3 * (Real.log p * (p : ℝ) ^ (-A.a)) ^ 2) := by
              apply mul_le_mul hd _ (abs_nonneg _) (by positivity)
              have hq : 0 ≤ T p ^ 2 + T p * T' p + T' p ^ 2 := by
                nlinarith [sq_nonneg (T p + T' p), sq_nonneg (T p), sq_nonneg (T' p)]
              rw [abs_of_nonneg hq]
              have hm : T p * T' p ≤ |T p| * |T' p| := by rw [← abs_mul]; exact le_abs_self _
              have hm2 : |T p| * |T' p| ≤ (Real.log p * (p : ℝ) ^ (-A.a)) ^ 2 := by
                rw [sq]; exact mul_le_mul ha1 ha2 (abs_nonneg _) hL
              have h1 : T p ^ 2 ≤ (Real.log p * (p : ℝ) ^ (-A.a)) ^ 2 := by
                rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha1 2
              have h2 : T' p ^ 2 ≤ (Real.log p * (p : ℝ) ^ (-A.a)) ^ 2 := by
                rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha2 2
              linarith
          _ = _ := by push_cast; ring
    have hmain : |A.S.s p (k + 2) (T p) - A.S.s p (k + 2) (T' p)| *
        ‖(p : ℂ) ^ (-(((k : ℂ) + 2) * (1 / 2 + z)))‖ / ((k : ℝ) + 2) ≤
        lam * ((1 + Real.log p) ^ 3 * (p : ℝ) ^ (-(4 * A.a))) := by
      rw [div_le_iff₀ hk2]
      calc _ ≤ lam * (k + 2) * (Real.log p * (p : ℝ) ^ (-A.a)) ^ (k + 2) *
            ((p : ℝ) ^ (-A.a)) ^ (k + 2) := by
            rw [← A.rpow_k_eq]; exact mul_le_mul hs hc hn0 (by positivity)
        _ = lam * (k + 2) * ((Real.log p) ^ (k + 2) * ((p : ℝ) ^ (-A.a)) ^ (2 * (k + 2))) := by ring
        _ ≤ lam * (k + 2) * ((1 + Real.log p) ^ 3 * ((p : ℝ) ^ (-A.a)) ^ 4) := by
            apply mul_le_mul_of_nonneg_left _ (mul_nonneg hlam hk2.le)
            apply mul_le_mul _ (pow_le_pow_of_le_one hpa hpa1 (by omega)) (by positivity)
              (by positivity)
            calc (Real.log p) ^ (k + 2) ≤ (1 + Real.log p) ^ (k + 2) := by
                  gcongr; linarith
              _ ≤ (1 + Real.log p) ^ 3 := pow_le_pow_right₀ (by linarith) (by omega)
        _ = _ := by rw [A.rpow_four_eq]; ring
    have h4v : 1 ≤ 4 * A.v k := le_trans (A.one_le_four_ρ hk) (by linarith)
    calc ‖A.Uterm T i z p k - A.Uterm T' i z p k‖ ≤ lam * A.w p := hb.trans hmain
      _ = lam * (A.w p * 1 * 1) := by ring
      _ ≤ lam * (A.w p * (4 * A.v k) * (1 + A.P.CL)) := by
          apply mul_le_mul_of_nonneg_left _ hlam
          exact mul_le_mul (mul_le_mul_of_nonneg_left h4v hw0) (by linarith) zero_le_one
            (mul_nonneg hw0 (by linarith))
      _ = lam * (4 * (1 + A.P.CL) * A.w p * A.v k) := by ring
  · have hs : |A.S.s p (k + 2) (T p) - A.S.s p (k + 2) (T' p)| ≤
        A.P.CL * ((k : ℝ) + 3) ^ A.P.CL * (lam * (Real.log p * (p : ℝ) ^ (-A.a))) := by
      have := A.S.s_lip p (k + 2) (T p) (T' p) (by omega) hT2 hT2'
      push_cast at this
      rw [show (k : ℝ) + 2 + 1 = (k : ℝ) + 3 by ring] at this
      refine this.trans (mul_le_mul_of_nonneg_left ?_ ?_)
      · exact hlp.trans (mul_le_mul_of_nonneg_left hτL hlam)
      · have := A.one_le_kpow k; nlinarith
    have hpk := A.rpow_k_le p hk
    have hρk2 := A.ρ_sub_two_le hk
    have hw1 := A.w_ge p
    have hP4 : 0 ≤ (p : ℝ) ^ (-(4 * A.a)) := Real.rpow_nonneg hp0.le _
    have hlogw : Real.log p * (p : ℝ) ^ (-A.a) * (p : ℝ) ^ (-(4 * A.a)) ≤ A.w p := by
      unfold w
      apply mul_le_mul_of_nonneg_right _ hP4
      calc Real.log p * (p : ℝ) ^ (-A.a) ≤ Real.log p * 1 := by gcongr
        _ ≤ (1 + Real.log p) ^ 3 := by
            nlinarith [one_le_pow₀ (by linarith : (1 : ℝ) ≤ 1 + Real.log p) (n := 2)]
    have hkp := A.one_le_kpow k
    calc ‖A.Uterm T i z p k - A.Uterm T' i z p k‖ ≤ A.P.CL * ((k : ℝ) + 3) ^ A.P.CL *
          (lam * (Real.log p * (p : ℝ) ^ (-A.a))) *
            ‖(p : ℂ) ^ (-(((k : ℂ) + 2) * (1 / 2 + z)))‖ / ((k : ℝ) + 2) :=
          hb.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hs hn0) hk2.le)
      _ ≤ A.P.CL * ((k : ℝ) + 3) ^ A.P.CL * (lam * (Real.log p * (p : ℝ) ^ (-A.a))) *
            ‖(p : ℂ) ^ (-(((k : ℂ) + 2) * (1 / 2 + z)))‖ :=
          div_le_self (by positivity) (by linarith)
      _ ≤ A.P.CL * ((k : ℝ) + 3) ^ A.P.CL * (lam * (Real.log p * (p : ℝ) ^ (-A.a))) *
            ((p : ℝ) ^ (-(4 * A.a)) * (4 * A.ρ ^ k)) := by
          gcongr
          exact hc.trans (hpk.trans (mul_le_mul_of_nonneg_left hρk2 hP4))
      _ = lam * (4 * A.P.CL) * (Real.log p * (p : ℝ) ^ (-A.a) * (p : ℝ) ^ (-(4 * A.a))) *
            (((k : ℝ) + 3) ^ A.P.CL * A.ρ ^ k) := by ring
      _ ≤ lam * (4 * (1 + A.P.CL)) * A.w p * A.v k := by
          have hX : 0 ≤ Real.log p * (p : ℝ) ^ (-A.a) * (p : ℝ) ^ (-(4 * A.a)) := by positivity
          have h1 : lam * (4 * A.P.CL) ≤ lam * (4 * (1 + A.P.CL)) :=
            mul_le_mul_of_nonneg_left (by linarith) hlam
          have h2 : 0 ≤ lam * (4 * (1 + A.P.CL)) := mul_nonneg hlam (by linarith)
          exact mul_le_mul (mul_le_mul h1 hlogw hX h2) (le_of_eq rfl)
            (by have := pow_nonneg A.ρ_pos.le k; positivity) (mul_nonneg h2 hw0)
      _ = lam * (4 * (1 + A.P.CL) * A.w p * A.v k) := by ring


end Data
end TruthMines.Results.TwistPatterns.Reflection
