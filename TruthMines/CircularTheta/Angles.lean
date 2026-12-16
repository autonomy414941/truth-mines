module

public import TruthMines.CircularTheta.Grid
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section

open Finset Real
open scoped Classical
namespace TruthMines.CircularTheta

/-! Elementary identities on the grid of angles with spacing π/q. -/

variable {q : ℕ}

def S (q : ℕ) (n : ℤ) := sin ((n : ℝ) * (π / q))
def C (q : ℕ) (n : ℤ) := cos ((n : ℝ) * (π / q))
def W (q : ℕ) (n : ℤ) := C q (2 * n)

@[simp] theorem S_zero : S q 0 = 0 := by simp [S]
@[simp] theorem C_zero : C q 0 = 1 := by simp [C]
@[simp] theorem W_zero : W q 0 = 1 := by simp [W]
@[simp] theorem S_neg (n : ℤ) : S q (-n) = -S q n := by simp [S]
@[simp] theorem C_neg (n : ℤ) : C q (-n) = C q n := by simp [C]
@[simp] theorem W_neg (n : ℤ) : W q (-n) = W q n := by simp [W]

theorem W_le_one (q : ℕ) (n : ℤ) : W q n ≤ 1 := cos_le_one _

theorem W_alt (q : ℕ) (n : ℤ) : W q n = cos (2 * π * n / q) := by
  unfold W C; congr 1; push_cast; ring

theorem one_sub_W (q : ℕ) (k : ℤ) : 1 - W q k = 2 * S q k ^ 2 := by
  unfold W C S
  push_cast
  rw [mul_assoc, cos_two_mul_eq_one_sub]
  ring

theorem W_congr (hq : 0 < q) {i j : ℤ} (h : i ≡ j [ZMOD q]) :
    W q i = W q j := by
  obtain ⟨t, rfl⟩ := Int.modEq_iff_add_fac.mp h
  have ht : (q : ℝ) ≠ 0 := by positivity
  rw [W_alt, W_alt, ← cos_add_int_mul_two_pi (2 * π * i / q) t]
  congr 1; push_cast; field_simp

theorem S_translate (hq : 0 < q) (i t : ℤ) :
    S q (i + (q : ℤ) * t) = (-1 : ℝ) ^ t * S q i := by
  have ht : (q : ℝ) ≠ 0 := by positivity
  unfold S
  rw [← sin_add_int_mul_pi]
  congr 1; push_cast; field_simp

theorem S_pair (hq : 0 < q) (i j t : ℤ) :
    S q (i + (q : ℤ)*t) * S q (j + (q : ℤ)*t) = S q i * S q j := by
  rw [S_translate hq, S_translate hq]
  have h : (-1 : ℝ)^t * (-1 : ℝ)^t = 1 := by rw [← mul_zpow, neg_mul_neg, one_mul, one_zpow]
  rw [mul_mul_mul_comm, h, one_mul]

theorem S_pos {i : ℤ} (hi : 0 < i) (hi' : i < q) : 0 < S q i := by
  have hq : 0 < q := by omega
  apply sin_pos_of_pos_of_lt_pi (by positivity)
  have hi'' : (i : ℝ) < q := by exact_mod_cast hi'
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), mul_comm]
  exact mul_lt_mul_of_pos_left hi'' pi_pos

theorem S_mod_zero (hq : 0 < q) {i : ℤ} (h : i ≡ 0 [ZMOD q]) : S q i = 0 := by
  obtain ⟨t, rfl⟩ := Int.modEq_iff_add_fac.mp h.symm
  rw [S_translate hq]; simp

theorem S_ne_zero (hq : 0 < q) {i : ℤ} (h : i % q ≠ 0) : S q i ≠ 0 := by
  have hq' : 0 < (q : ℤ) := by omega
  have hm := Int.emod_nonneg i hq'.ne'
  have hn := Int.emod_lt_of_pos i hq'
  have hp := S_pos (by omega : 0 < i % q) hn
  obtain ⟨t,he⟩ := Int.modEq_iff_add_fac.mp (Int.mod_modEq i q)
  conv_lhs => rw [he, S_translate hq]
  exact mul_ne_zero (zpow_ne_zero _ (by norm_num)) hp.ne'

theorem S_reflect (hq : 0 < q) (i : ℤ) : S q ((q : ℤ) - i) = S q i := by
  rw [show (q : ℤ) - i = -i + q * (1 : ℤ) by ring, S_translate hq]
  simp

theorem S_sq_congr (hq : 0 < q) {i j : ℤ} (h : i ≡ j [ZMOD q]) :
    S q i ^ 2 = S q j ^ 2 := by
  linarith only [one_sub_W q i, one_sub_W q j, W_congr hq h]

theorem S_S (q : ℕ) (a b : ℤ) : 2 * S q a * S q b = C q (a-b) - C q (a+b) := by
  unfold S C; push_cast; rw [two_mul_sin_mul_sin, sub_mul, add_mul]

theorem S_C (q : ℕ) (a b : ℤ) : 2 * S q a * C q b = S q (a-b) + S q (a+b) := by
  unfold S C; push_cast; rw [two_mul_sin_mul_cos, sub_mul, add_mul]

theorem W_W (q : ℕ) (a b : ℤ) : 2 * W q a * W q b = W q (a+b) + W q (a-b) := by
  unfold W C; push_cast; rw [cos_add_cos]
  ring_nf

theorem S_add_sub (q : ℕ) (a b : ℤ) :
    S q (a+b) - S q (a-b) = 2 * C q a * S q b := by
  unfold S C; push_cast; rw [add_mul, sub_mul, sin_add, sin_sub]; ring

/-- Finite orthogonality with arbitrary phase, proved by telescoping. -/
theorem wave_sum (hq : 0 < q) (x : ℝ) (i : ℤ) :
    ∑ k ∈ range q, cos (x + (2 * π * i / q) * k) =
        if i % q = 0 then (q : ℝ) * cos x else 0 := by
  split_ifs with h
  · have hh : i ≡ 0 [ZMOD q] := by simp [Int.ModEq, h]
    obtain ⟨t, ht⟩ := Int.modEq_zero_iff_dvd.mp hh
    subst i
    have hz (k : ℕ) : cos (x + 2 * π * ((↑((q : ℤ) * t)) : ℝ) / q * k) = cos x := by
      rw [← cos_add_int_mul_two_pi x (t * k)]
      congr 1; push_cast; field_simp
    simp only [hz, sum_const, card_range, nsmul_eq_mul]
  let a := (i : ℝ) * (π / q)
  have ha : sin a ≠ 0 := S_ne_zero hq h
  let f (k : ℕ) := sin (x + 2*a*k - a)
  have hf (k : ℕ) :
      2 * sin a * cos (x + 2 * π * i / q * k) = f (k+1) - f k := by
    unfold f
    rw [two_mul_sin_mul_cos, ← neg_sub (x + 2 * π * i / q * k), sin_neg]
    dsimp [a]; push_cast
    ring_nf
  have he : f q = f 0 := by
    dsimp [f, a]
    rw [← sin_add_int_mul_two_pi (x + 2 * ((i : ℝ) * (π / q)) * (↑(0 : ℕ) : ℝ) -
        (i : ℝ) * (π / q)) i]
    congr 1; push_cast; field_simp; ring
  apply (mul_left_cancel₀ (show 2 * sin a ≠ 0 by positivity))
  rw [mul_zero, mul_sum]
  simp_rw [hf]
  rw [sum_range_sub, he, sub_self]

theorem sum_W (hq : 0 < q) (i : ℤ) :
    ∑ k ∈ range q, W q (i*k) = if i % q = 0 then (q : ℝ) else 0 := by
  have h := wave_sum hq 0 i
  simp only [zero_add, cos_zero, mul_one] at h
  rw [← h]
  apply sum_congr rfl
  intro k _
  rw [W_alt]
  congr 1; push_cast; ring

end TruthMines.CircularTheta
