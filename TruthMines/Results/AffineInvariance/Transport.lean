module

public import TruthMines.Results.AffineInvariance.Interval

/-! # Concentrating Fourier mass on integer multiples

Control the entire translation interval before transporting the mass.
This avoids accumulating separate truncation errors at each dilation.
-/

@[expose] public section

namespace TruthMines.Results.AffineInvariance

open Finset ZMod
open scoped Classical

variable {p K q B : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} {D : ℝ}

lemma interval_bound (hB : 0 < B) (h : ∀ j < 2 * B, changes A 1 j ≤ D) :
    ∑ r : ZMod p, (if p ≤ 2 * B * size r then mass A r else 0) ≤ (p : ℝ) * D := by
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < ((2 * B : ℕ) : ℝ) by positivity)
  rw [mul_sum]
  calc
    _ ≤ ∑ r, ∑ j ∈ range (2 * B), mass A r *
          ‖stdAddChar (-(j : ZMod p) * r) - 1‖ ^ 2 := by
      refine sum_le_sum fun r _ => ?_
      split_ifs with hr
      · rw [← mul_sum, mul_comm]
        exact mul_le_mul_of_nonneg_left (phase_sum r hr) (mass_nonneg A r)
      · rw [mul_zero]
        exact sum_nonneg fun _ _ => mul_nonneg (mass_nonneg A _) (sq_nonneg _)
    _ ≤ ∑ _j ∈ range (2 * B), (p : ℝ) * D := by
      rw [sum_comm]
      refine sum_le_sum fun j hj => ?_
      rw [translate_identity, neg_neg]
      exact mul_le_mul_of_nonneg_left (h _ (mem_range.mp hj)) (Nat.cast_nonneg _)
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

lemma size_mul (r : ZMod p) (hr : 2 * B * size r < p) :
    size ((B : ZMod p) * r) = B * size r := by
  have he : ((B : ZMod p) * r).valMinAbs = (B : ℤ) * r.valMinAbs := by
    refine (valMinAbs_spec _ _).mpr ⟨by simp, ?_⟩
    have hab : |(B : ℤ) * r.valMinAbs * 2| < p := by
      rw [abs_mul, abs_mul, Int.abs_natCast, abs_of_pos (by decide : (0 : ℤ) < 2),
        ← Int.natCast_natAbs]
      unfold size at hr
      exact_mod_cast (by nlinarith : B * r.valMinAbs.natAbs * 2 < p)
    exact ⟨(abs_lt.mp hab).1, (abs_lt.mp hab).2.le⟩
  simp [size, he, Int.natAbs_mul]

lemma mass_triangle (A : Finset (ZMod p)) (x y : ZMod p) :
    mass A x ≤ 2 * ‖coeff (ind A) x - coeff (ind A) y‖ ^ 2 + 2 * mass A y := by
  have he := norm_sub_le (coeff (ind A) x - coeff (ind A) y) (-coeff (ind A) y)
  rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at he
  unfold mass
  nlinarith [sq_le_sq' (show -(‖coeff (ind A) x - coeff (ind A) y‖ +
      ‖coeff (ind A) y‖) ≤ ‖coeff (ind A) x‖ by
      exact (neg_nonpos.mpr (by positivity)).trans (norm_nonneg _)) he,
    sq_nonneg (‖coeff (ind A) x - coeff (ind A) y‖ - ‖coeff (ind A) y‖)]

/-- Nonmultiples receive mass only from a change of coefficients or a wrap
past the centered interval. -/
lemma transport (hn : (B : ZMod p) ≠ 0) :
    ∑ r : ZMod p, (if B ∣ size r then 0 else mass A r) ≤
      2 * ((p : ℝ) * changes A B 0) +
      2 * ∑ r : ZMod p, (if p ≤ 2 * B * size r then mass A r else 0) := by
  rw [← Equiv.sum_comp (Equiv.mulLeft₀ (B : ZMod p) hn)
    (fun r => if B ∣ size r then 0 else mass A r),
    ← dilate_identity A B hn, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun r _ => ?_
  change (if B ∣ size ((B : ZMod p) * r) then 0 else mass A ((B : ZMod p) * r)) ≤ _
  by_cases hr : p ≤ 2 * B * size r
  · rw [ite_eq_left hr]
    exact le_trans (by split_ifs <;> first | exact mass_nonneg A _ | exact le_rfl)
      (mass_triangle A ((B : ZMod p) * r) r)
  · rw [ite_eq_right hr, ite_eq_left (show B ∣ size ((B : ZMod p) * r) by rw [size_mul r (lt_of_not_ge hr)]; simp)]
    positivity

lemma bounded.nonmultiples (h : bounded A K D) (hq : q ≤ K) (h2 : 2 ≤ q)
    (hn : (q : ZMod p) ≠ 0) {t : ℕ} (ht : 0 < t) :
    ∑ r, (if q ^ t ∣ size r then 0 else mass A r) ≤ 10 * t * p * D := by
  have hD := (changes_nonneg A _ _).trans (h q 0 ⟨hn, small_nat hq, small_zero⟩)
  have he : ∀ j < 2 * q ^ t, changes A 1 j ≤ 2 * ((t + 1 : ℕ) : ℝ) * D := by
    refine fun j hj => h.digits hq hn (t + 1) j ?_
    rw [pow_succ']
    exact hj.trans_le (Nat.mul_le_mul_right _ h2)
  have hp := h.powers hq hn t
  rw [← Nat.cast_pow] at hp
  have hqn : ((q ^ t : ℕ) : ZMod p) ≠ 0 := by rw [Nat.cast_pow]; exact pow_ne_zero t hn
  refine (transport hqn).trans ?_
  have hi := interval_bound (pow_pos (by omega : 0 < q) t) he
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  rw [Nat.cast_succ] at hi
  nlinarith [mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α := ℝ) p),
    mul_le_mul_of_nonneg_right ht' (mul_nonneg (Nat.cast_nonneg (α := ℝ) p) hD)]

end TruthMines.Results.AffineInvariance
