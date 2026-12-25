module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FunProp

@[expose] public section

/-!
# Parameters for the depolarizing witness bound

For a block of at most `2^m` qubits use a contour at height `10s`,
where `ms = 10⁻⁸`. We state the elementary estimates with `s` as a variable
to avoid repeatedly expanding a quotient inside polynomial inequalities.
-/
noncomputable section

namespace TruthMines.Results.Depolarizing

open Set MeasureTheory
open scoped ComplexConjugate BigOperators

/-- Parameters of the averaging polynomial. -/
structure Scale (m : ℕ) (s : ℝ) : Prop where
  large : 100 ≤ m
  size : (m : ℝ) * s = 1 / 100000000

variable {m : ℕ} {s : ℝ}

theorem Scale.pos (h : Scale m s) : 0 < s := by
  by_contra! h'
  linarith [h.size, mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) m) h']

theorem Scale.small (h : Scale m s) : s ≤ 1 / 10000000000 := by
  have hm : (100 : ℝ) ≤ m := by exact_mod_cast h.large
  nlinarith [h.pos, h.size]

theorem Scale.big (h : Scale m s) : 1000000 ≤ ((2 ^ m : ℕ) : ℝ) * s := by
  have aux (k : ℕ) (hk : 100 ≤ k) : 100000000000000 * (k : ℝ) ≤ 2 ^ k := by
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have : (100 : ℝ) ≤ k := by exact_mod_cast hk
      rw [pow_succ, Nat.cast_succ]
      linarith
  push_cast
  linarith [mul_le_mul_of_nonneg_right (aux m h.large) h.pos.le, h.size]

theorem Scale.tiny (h : Scale m s) : (1 / 2 : ℝ) ^ m ≤ s / 1000000 := by
  have hb := h.big
  push_cast at hb
  rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

theorem Scale.pos_m (h : Scale m s) : 0 < m := by have := h.large; omega

theorem pow_low {a : ℝ} (ha : a ≤ 2) (n : ℕ) :
    1 - n * a ≤ (1 - a) ^ n := by
  simpa [sub_eq_add_neg] using one_add_mul_le_pow (a := -a) (by linarith) n

theorem pow_small {a : ℝ} (h : 0 ≤ a) (n : ℕ) (hn : (n : ℝ) * a ≤ 1/2) :
    (1 + a) ^ n ≤ 1 + 2 * n * a := by
  have h1 : (1 + a) ^ n * (1 - n * a) ≤ 1 := by
    calc
      _ ≤ (1 + a) ^ n * (1 - a) ^ n := by
        by_cases k : n = 0
        · simp [k]
        have hh : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr k
        exact mul_le_mul_of_nonneg_left (pow_low (by nlinarith) n) (by positivity)
      _ ≤ 1 := by
        by_cases k : n = 0
        · simp [k]
        have hh : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr k
        rw [← mul_pow]
        exact pow_le_one₀ (by nlinarith) (by nlinarith)
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 1 - n * a by linarith)
  refine h1.trans ?_
  nlinarith [mul_nonneg (show 0 ≤ (n:ℝ) * a by positivity) (show 0 ≤ 1 - 2 * n * a by linarith)]

theorem pow_gap {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) (n : ℕ) :
    (1 + n * (y - x)) * x ^ n ≤ y ^ n := by
  have h : (1 + (y - x)) * x ≤ y := by nlinarith
  calc
    _ ≤ (1 + (y - x)) ^ n * x ^ n :=
      mul_le_mul_of_nonneg_right (one_add_mul_le_pow (by linarith) n) (by positivity)
    _ ≤ _ := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg (by linarith) hx) h n

/-- Uniform probability density up to the factor that tapers at the ends. -/
def weight (m : ℕ) (x : ℝ) : ℝ := (1 - x ^ (2*m)) ^ (2^m : ℕ)

/-- Holomorphic extension of the weight. -/
def taper (m : ℕ) (z : ℂ) : ℂ := (1 - z ^ (2*m)) ^ (2^m : ℕ)

theorem weight_nn {x : ℝ} (hx : |x| ≤ 1) : 0 ≤ weight m x := by
  have h : x ^ (2*m) ≤ 1 := by
    rw [← Even.pow_abs (even_two_mul m)]
    exact pow_le_one₀ (abs_nonneg _) hx
  exact pow_nonneg (sub_nonneg.mpr h) _

theorem weight_large (h : Scale m s) {x : ℝ} (hx : |x| ≤ 1/2) :
    1 - s / 1000000 ≤ weight m x := by
  have hp : x ^ (2*m) ≤ (1/2 : ℝ)^(2*m) := by
    rw [← Even.pow_abs (even_two_mul m)]
    exact pow_le_pow_left₀ (abs_nonneg _) hx _
  apply le_trans _ (pow_low (a := x^(2*m)) (hp.trans (by
    exact (pow_le_one₀ (by norm_num) (by norm_num)).trans (by norm_num))) (2^m))
  apply sub_le_sub_left
  push_cast
  calc
    _ ≤ (2:ℝ)^m * (1/2 : ℝ)^(2*m) := by gcongr
    _ = (1/2 : ℝ)^m := by rw [pow_mul, ← mul_pow]; norm_num
    _ ≤ _ := h.tiny

end TruthMines.Results.Depolarizing
