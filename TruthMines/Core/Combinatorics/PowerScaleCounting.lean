module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Find
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Finite counting at prescribed powers and scales

The shared finite power comparison, eventual absorption of a fixed additive
overhead, factorial-normalized label selection, and bracketing by arithmetic
progressions of powers used in the cyclic basis results. The estimates use
Mathlib's Bernoulli inequality, descending factorial and least-witness API.
-/

@[expose] public section

namespace TruthMines.Core.Combinatorics.PowerScaleCounting

lemma power_fraction {n : ℕ} {a b ε : ℝ} (hb : 0 < b) (ha : 0 ≤ a)
    (hε : n * (b - a) ≤ ε * b) :
    (1 - ε) * b ^ n ≤ a ^ n := by
  let d := a / b - 1
  have hd : -2 ≤ d := by
    have := div_nonneg ha hb.le
    unfold d
    linarith
  have h : 1 - ε ≤ 1 + n * d := by
    apply le_of_mul_le_mul_right _ hb
    dsimp [d]
    field_simp
    linarith
  have hh := h.trans (one_add_mul_le_pow hd n)
  rw [show 1 + d = a / b by unfold d; ring, div_pow, le_div_iff₀ (by positivity)] at hh
  exact hh

lemma absorb (d k : ℕ) {u v : ℝ} (hu : 0 < u) (hv : u < v) :
    ∃ n : ℕ, ∀ L : ℕ, n < L → u * ((L : ℝ) + k) ^ d ≤ v * (L : ℝ) ^ d := by
  have v0 := hu.trans hv
  let δ := 1 - u / v
  have hd : 0 < δ := sub_pos.mpr ((div_lt_one v0).mpr hv)
  obtain ⟨n, hn⟩ := exists_nat_gt ((d : ℝ) * k / δ)
  refine ⟨n, fun L hL => ?_⟩
  have h : (0 : ℝ) < L := by exact_mod_cast (Nat.zero_le n).trans_lt hL
  have hx : (d : ℝ) * ((L : ℝ) + k - L) ≤ δ * (L + k) := by
    rw [add_sub_cancel_left, mul_comm δ]
    rw [div_lt_iff₀ hd] at hn
    have := (Nat.cast_lt (α := ℝ)).mpr hL
    exact hn.le.trans (mul_le_mul_of_nonneg_right (by linarith) hd.le)
  have he := power_fraction (by positivity) h.le hx
  rw [show 1 - δ = u / v by unfold δ; ring, div_mul_eq_mul_div, div_le_iff₀ v0,
    mul_comm _ v] at he
  exact he

theorem choose_labels (h : ℕ) {u : ℝ} (hu : (h.factorial : ℝ) < u) :
    ∃ t : ℕ, h ≤ t ∧ (t + 1 : ℝ) ^ h ≤ u * t.choose h := by
  have hf : (0 : ℝ) < h.factorial := by exact_mod_cast Nat.factorial_pos h
  obtain ⟨n, hn⟩ := absorb h (h+1) hf hu
  let m := n + 1
  let t := m + h
  have hx : m ^ h ≤ h.factorial * t.choose h := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact (Nat.pow_le_pow_left (by unfold t; omega) _).trans (Nat.pow_sub_le_descFactorial t h)
  have hm : (m : ℝ) ^ h ≤ (h.factorial : ℝ) * t.choose h := by exact_mod_cast hx
  have ht : (t : ℝ) + 1 = (m : ℝ) + ((h+1 : ℕ) : ℝ) := by unfold t; push_cast; ring
  refine ⟨t, by unfold t; omega, ?_⟩
  rw [ht]
  apply le_of_mul_le_mul_left _ hf
  exact (hn m (Nat.lt_succ_self _)).trans
    ((mul_le_mul_of_nonneg_left hm (hf.trans hu).le).trans (by ring_nf; exact le_rfl))

/-- Fit a budget between consecutive shifted powers on a positive arithmetic
progression of scales. Both zero offset and unit offset are used in the
existing fixed-order basis constructions. -/
theorem power_progression {C p k : ℕ} (hC : 0 < C) (hp : 0 < p) (hk : 0 < k)
    (M offset : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ L ≥ M, p ∣ L ∧ C * (L + offset) ^ k ≤ n ∧
      n < C * (L + p + offset) ^ k := by
  refine ⟨C * (p * M + offset)^k, fun n hn => ?_⟩
  have H : ∃ r : ℕ, n < C * (p * r + offset)^k := by
    refine ⟨n+1, ?_⟩
    have h : n+1 ≤ p*(n+1)+offset :=
      (Nat.le_mul_of_pos_left _ hp).trans (Nat.le_add_right _ _)
    exact (Nat.lt_succ_self n).trans_le
      (h.trans ((Nat.le_self_pow hk.ne' _).trans (Nat.le_mul_of_pos_left _ hC)))
  let r := Nat.find H
  have hr : n < C * (p * r + offset)^k := Nat.find_spec H
  have hM : M < r := by
    by_contra! h
    apply hr.not_ge
    exact (show C * (p * r + offset)^k ≤ C * (p * M + offset)^k by gcongr).trans hn
  refine ⟨p * (r-1), (show M ≤ r-1 by omega).trans (Nat.le_mul_of_pos_left _ hp),
    dvd_mul_right _ _, ?_, ?_⟩
  · exact le_of_not_gt (Nat.find_min H (m := r-1) (by change r-1 < r; omega))
  · rw [← Nat.mul_succ, show (r-1).succ = r by omega]
    exact hr

/-- Fit the power budget between consecutive upper bounds in an arithmetic
progression of scales. -/
theorem sandwich {C p k h : ℕ} (hh : h ≠ 0) (hC : 0 < C) (hp : 0 < p) (hk : 0 < k) (M : ℕ) :
    ∃ N : ℕ, ∀ d ≥ N, ∃ L ≥ M, p ∣ L ∧ C * (L + 1) ^ k ≤ d ^ h ∧
      d ^ h < C * (L + p + 1) ^ k := by
  obtain ⟨N,hN⟩ := power_progression hC hp hk M 1
  exact ⟨N, fun d hd => hN (d ^ h) (hd.trans (Nat.le_self_pow hh d))⟩

end TruthMines.Core.Combinatorics.PowerScaleCounting
