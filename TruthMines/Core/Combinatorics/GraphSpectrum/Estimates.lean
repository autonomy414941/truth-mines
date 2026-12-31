module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Elementary estimates for the finite cover

A block of `⌈a/b⌉` trials misses any given set of size at least `b`
among `a` colours with probability at most half. No limit theorem is
needed to remove the polynomial loss in the number of blocks.
-/

@[expose] public noncomputable section

namespace TruthMines.Core.Combinatorics.GraphSpectrum

private theorem half {a b s : ℕ} (p : 0 < b) (h : b ≤ a) (hs : (a : ℝ) / b ≤ s) :
    2 * (a-b)^s ≤ a^s := by
  have ha : (0 : ℝ) < a := Nat.cast_pos.mpr (p.trans_le h)
  have hb : (0 : ℝ) < b := Nat.cast_pos.mpr p
  let u := (b : ℝ) / a
  have hu : 0 ≤ u := div_nonneg hb.le ha.le
  have hv : u ≤ 1 := (div_le_one ha).mpr (Nat.cast_le.mpr h)
  have hs' : 1 ≤ s * u := by
    unfold u
    rw [← mul_div_assoc, le_div_iff₀ ha, one_mul]
    exact (div_le_iff₀ hb).mp hs
  have grow : 2 ≤ (1+u)^s :=
    le_trans (by linarith : 2 ≤ 1 + (s : ℝ) * u)
      (one_add_mul_le_pow (by linarith : -2 ≤ u) s)
  have upper : 2 * (1-u)^s ≤ 1 := calc
    _ ≤ (1+u)^s * (1-u)^s :=
      mul_le_mul_of_nonneg_right grow (pow_nonneg (sub_nonneg.mpr hv) _)
    _ = ((1+u)*(1-u))^s := (mul_pow _ _ _).symm
    _ ≤ 1^s := pow_le_pow_left₀ (mul_nonneg (by linarith) (sub_nonneg.mpr hv))
      (by nlinarith [sq_nonneg u]) _
    _ = _ := one_pow _
  have sub : 1-u = ((a-b : ℕ) : ℝ) / a := by
    rw [Nat.cast_sub h, sub_div, div_self ha.ne']
  rw [sub, div_pow, ← mul_div_assoc, div_le_iff₀ (pow_pos ha _), one_mul] at upper
  exact_mod_cast upper

/-- Enough lists to cover `m^n` vertices, at most twice the fractional
cost per block. -/
theorem trials (m n : ℕ) {a b : ℕ} (p : 0 < b) (h : b ≤ a) :
    ∃ t : ℕ, m^n * (a-b)^t < a^t ∧
      (t : ℝ) ≤ 2 * (m*n + 1) * (a / (b : ℝ)) := by
  let s := ⌈(a : ℝ) / b⌉₊
  let k := m*n + 1
  have hs : (a : ℝ) / b ≤ s := Nat.le_ceil _
  have l : 1 ≤ (a : ℝ) / b := (one_le_div (Nat.cast_pos.mpr p)).mpr (Nat.cast_le.mpr h)
  have round : (s : ℝ) ≤ 2 * (a / (b : ℝ)) := by
    have := Nat.ceil_lt_add_one ((zero_le_one' ℝ).trans l)
    unfold s
    linarith
  refine ⟨s*k, ?_, ?_⟩
  · have size : m^n < 2^k := calc
      _ ≤ (2^m)^n := Nat.pow_le_pow_left m.lt_two_pow_self.le _
      _ = 2^(m*n) := (pow_mul _ _ _).symm
      _ < 2^k := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
    have hpow : 2^k * (a-b)^(s*k) ≤ a^(s*k) := by
      simpa only [mul_pow, pow_mul] using Nat.pow_le_pow_left (half p h hs) k
    rcases (Nat.eq_zero_or_pos ((a-b)^(s*k))) with e | e
    · rw [e, mul_zero]
      exact Nat.pow_pos (p.trans_le h)
    · exact (Nat.mul_lt_mul_of_pos_right size e).trans_le hpow
  · rw [Nat.cast_mul]
    apply (mul_le_mul_of_nonneg_right round (Nat.cast_nonneg k)).trans_eq
    unfold k
    push_cast
    ring

/-- A fixed linear overhead cannot permit an exponential gain. -/
theorem strip_linear {x y : ℝ} (m : ℕ) (hy : 0 < y)
    (h : ∀ n : ℕ, x ^ n ≤ 2 * (m*n + 1) * y ^ n) : x ≤ y := by
  by_contra! hxy
  let u := x/y-1
  have hu : 0 < u := sub_pos.mpr ((one_lt_div hy).mpr hxy)
  obtain ⟨r, hr⟩ := exists_nat_gt ((4*m + 2 : ℝ) / u^2)
  have hr' := (div_lt_iff₀ (pow_pos hu 2)).mp hr
  have rp : 1 ≤ (r : ℝ) := by
    have : 0 < r := Nat.cast_pos.mp (lt_of_le_of_lt (by positivity) hr)
    exact_mod_cast this
  have up : (x/y)^(2*r) ≤ 2 * (m*(2*r : ℝ) + 1) := by
    rw [div_pow, div_le_iff₀ (pow_pos hy _)]
    simpa using h (2*r)
  rw [mul_comm 2 r, pow_mul] at up
  have low : (r : ℝ)*u ≤ (x/y)^r := calc
    _ ≤ 1 + r*u := by linarith
    _ ≤ (1+u)^r := one_add_mul_le_pow (by linarith : -2 ≤ u) _
    _ = _ := by rw [show 1+u=x/y by unfold u; ring]
  have low' := pow_le_pow_left₀ (by positivity) low 2
  have big := mul_lt_mul_of_pos_left hr' (by linarith : 0 < (r : ℝ))
  nlinarith

end TruthMines.Core.Combinatorics.GraphSpectrum
