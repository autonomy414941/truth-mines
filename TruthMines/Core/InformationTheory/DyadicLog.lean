module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Integer-grid logarithm and exponential bounds via dyadic squaring

Starting from `1 ± x / 2^k` at fixed-point unit `u = s * 2^k` and squaring `k` times with
integer floor division `y ↦ y^2 / u` certifies one-sided bounds on `Real.exp` and `Real.log`
by pure natural-number arithmetic (`decide +kernel`).

- `DyadicLog` provides the scale- and depth-parameterized repeated-squaring engine (`steps`,
  `steps_div_le_exp`, `steps_unit_le_exp`, `steps_add_le_exp`).
- `Grid` instantiates `DyadicLog` at decimal scale `10^9` and `40` squarings (`log_upper`,
  `log_lower`).
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.InformationTheory

open Real

namespace DyadicLog

/-- Repeated integer squaring rounded down at fixed-point unit `u`. -/
def steps (u x : ℕ) : ℕ → ℕ
  | 0 => x
  | n + 1 => (steps u x n) ^ 2 / u

private theorem rescale (x d n : ℕ) :
    (x : ℝ) / ((d * 2 ^ n : ℕ) : ℝ) = (x : ℝ) / (d : ℝ) / (2 : ℝ) ^ n := by
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, div_div]

/-- Monotone floor-squaring upper bound `(steps u x n : ℝ) / u ≤ exp (2^n * z)` whenever
`x / u ≤ z + 1`. -/
theorem steps_div_le_exp {u : ℕ} (hu : 0 < (u : ℝ)) (x : ℕ) (z : ℝ)
    (h : (x : ℝ) / u ≤ z + 1) (n : ℕ) :
    (steps u x n : ℝ) / u ≤ exp (2 ^ n * z) := by
  induction n with
  | zero =>
    rw [steps, pow_zero, one_mul]
    exact h.trans (add_one_le_exp _)
  | succ n ih =>
    rw [steps, pow_succ (2 : ℝ), mul_comm _ (2 : ℝ), mul_assoc, two_mul, exp_add, ← sq]
    refine (div_le_div_of_nonneg_right Nat.cast_div_le hu.le).trans ?_
    rw [Nat.cast_pow, div_div, ← sq, ← div_pow]
    exact pow_le_pow_left₀ (by positivity) ih _

/-- After `k` floor-squarings at unit `u = s * 2^k`, `(steps u x k : ℝ) / u ≤ exp z` whenever
`x / u ≤ z / 2^k + 1`. -/
theorem steps_unit_le_exp {s k : ℕ} (hs : 0 < s) (x : ℕ) (z : ℝ)
    (h : (x : ℝ) / ((s * 2 ^ k : ℕ) : ℝ) ≤ z / 2 ^ k + 1) :
    (steps (s * 2 ^ k) x k : ℝ) / ((s * 2 ^ k : ℕ) : ℝ) ≤ exp z := by
  have hu : 0 < ((s * 2 ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hs (by positivity)
  simpa only [mul_div_cancel₀ _ (show (2 : ℝ) ^ k ≠ 0 by positivity)] using
    steps_div_le_exp hu x (z / 2 ^ k) h k

/-- Certified exponential lower bound `(steps u (u + x) k : ℝ) / u ≤ exp (x / s)` at
`u = s * 2^k`. -/
theorem steps_add_le_exp {s k : ℕ} (hs : 0 < s) (x : ℕ) :
    (steps (s * 2 ^ k) (s * 2 ^ k + x) k : ℝ) / ((s * 2 ^ k : ℕ) : ℝ) ≤
      exp ((x : ℝ) / s) := by
  apply steps_unit_le_exp hs
  have hu : 0 < ((s * 2 ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hs (by positivity)
  rw [Nat.cast_add, add_div, div_self hu.ne', add_comm]
  exact (congrArg (· + 1) (rescale x s k)).le

end DyadicLog

namespace Grid

def scale : ℕ := 1000000000

def val (x : ℕ) : ℝ := x / (scale : ℝ)

theorem scale_pos : 0 < (scale : ℝ) := by norm_num [scale]

theorem val_nonneg (x : ℕ) : 0 ≤ val x := by unfold val; positivity

def unit : ℕ := scale * 2 ^ 40

def steps (x : ℕ) : ℕ → ℕ := DyadicLog.steps unit x

private theorem unit_pos : 0 < (unit : ℝ) := Nat.cast_pos.mpr (by decide)

def upper (n d x : ℕ) : Bool :=
  (1 : ℕ).ble n && (1 : ℕ).ble d && (n * unit).ble (d * steps (unit + x) 40)

def lower (n d x : ℕ) : Bool :=
  (1 : ℕ).ble n && (1 : ℕ).ble d && x.ble unit && (d * unit).ble (n * steps (unit - x) 40)

theorem log_upper {n d x : ℕ} (h : upper n d x = true) :
    log (n / (d : ℝ)) ≤ val x := by
  simp only [upper, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨hn, hd⟩, hh⟩ := h
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  refine (log_le_iff_le_exp (by positivity)).mpr
    (le_trans ?_ (DyadicLog.steps_add_le_exp (s := scale) (k := 40) (by decide) x))
  change (n : ℝ) / d ≤ (steps (unit + x) 40 : ℝ) / unit
  rw [div_le_div_iff₀ hd' unit_pos, mul_comm _ (d : ℝ)]
  exact_mod_cast hh

theorem log_lower {n d x : ℕ} (h : lower n d x = true) :
    val x ≤ log (n / (d : ℝ)) := by
  simp only [lower, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨hn, hd⟩, hx⟩, hh⟩ := h
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [← neg_le_neg_iff, ← log_inv, inv_div]
  refine (log_le_iff_le_exp (by positivity)).mpr
    (le_trans ?_ (DyadicLog.steps_unit_le_exp (s := scale) (k := 40) (by decide) (unit - x) (-val x) ?_))
  · change (d : ℝ) / n ≤ (steps (unit - x) 40 : ℝ) / unit
    rw [div_le_div_iff₀ hn' unit_pos, mul_comm _ (n : ℝ)]
    exact_mod_cast hh
  · change ((unit - x : ℕ) : ℝ) / (unit : ℝ) ≤ -val x / 2 ^ 40 + 1
    rw [Nat.cast_sub hx, sub_div, div_self unit_pos.ne', neg_div, sub_eq_neg_add]
    unfold val unit
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, div_div]

end Grid

end TruthMines.Core.InformationTheory
