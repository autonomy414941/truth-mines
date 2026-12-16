module

public import TruthMines.Sandglass.Law

/-!
# Integer bounds on logarithms

To check a one-sided bound on log(n/d), start with 1 + x/2^40 and
square 40 times, rounding down to a fixed grid. The same lower bound
on the exponential works for both signs of x by interchanging n and d.
All numeric tests are natural number inequalities.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Sandglass

open Finset Filter Real
open scoped Classical

namespace Grid

def scale : ℕ := 1000000000

def val (x : ℕ) : ℝ := x / (scale : ℝ)

theorem scale_pos : 0 < (scale : ℝ) := by norm_num [scale]

theorem val_nonneg (x : ℕ) : 0 ≤ val x := by unfold val; positivity

def unit : ℕ := scale * 2^40

def steps (x : ℕ) : ℕ → ℕ
  | 0 => x
  | n+1 => (steps x n)^2 / unit

private theorem unit_pos : 0 < (unit : ℝ) := Nat.cast_pos.mpr (by decide)

private theorem steps_le (x : ℕ) (u : ℝ) (h : x / (unit : ℝ) ≤ u + 1) (n : ℕ) :
    (steps x n : ℝ) / unit ≤ exp (2^n * u) := by
  induction n with
  | zero =>
    rw [steps,pow_zero,one_mul]
    exact h.trans (add_one_le_exp _)
  | succ n ih =>
    rw [steps,pow_succ (2 : ℝ),mul_comm _ (2 : ℝ),mul_assoc,two_mul,exp_add,← sq]
    refine (div_le_div_of_nonneg_right Nat.cast_div_le unit_pos.le).trans ?_
    rw [Nat.cast_pow,div_div,← sq,← div_pow]
    exact pow_le_pow_left₀ (by positivity) ih _

private theorem start (x : ℕ) (u : ℝ) (h : x / (unit : ℝ) ≤ u / 2^40 + 1) :
    (steps x 40 : ℝ) / unit ≤ exp u := by
  simpa only [mul_div_cancel₀ _ (show (2 : ℝ)^40 ≠ 0 by positivity)] using
    steps_le x (u / 2^40) h 40

def upper (n d x : ℕ) : Bool :=
  (1 : ℕ).ble n && (1 : ℕ).ble d && (n*unit).ble (d * steps (unit+x) 40)

def lower (n d x : ℕ) : Bool :=
  (1 : ℕ).ble n && (1 : ℕ).ble d && x.ble unit && (d*unit).ble (n * steps (unit-x) 40)

private theorem rescale (x d n : ℕ) :
    x / ((d * 2^n : ℕ) : ℝ) = x / (d : ℝ) / (2 : ℝ)^n := by
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,div_div]

theorem log_upper {n d x : ℕ} (h : upper n d x = true) :
    log (n / (d : ℝ)) ≤ val x := by
  simp only [upper,Bool.and_eq_true,Nat.ble_eq] at h
  obtain ⟨⟨hn,hd⟩,hh⟩ := h
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  refine (log_le_iff_le_exp (by positivity)).mpr (le_trans ?_ (start (unit+x) _ ?_))
  · rw [div_le_div_iff₀ hd' unit_pos,mul_comm _ (d : ℝ)]
    exact_mod_cast hh
  · rw [Nat.cast_add,add_div,div_self unit_pos.ne',add_comm]
    exact (congrArg (· + 1) (rescale x scale 40)).le

theorem log_lower {n d x : ℕ} (h : lower n d x = true) :
    val x ≤ log (n / (d : ℝ)) := by
  simp only [lower,Bool.and_eq_true,Nat.ble_eq] at h
  obtain ⟨⟨⟨hn,hd⟩,hx⟩,hh⟩ := h
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [← neg_le_neg_iff,← log_inv, inv_div]
  refine (log_le_iff_le_exp (by positivity)).mpr (le_trans ?_ (start (unit-x) _ ?_))
  · rw [div_le_div_iff₀ hn' unit_pos,mul_comm _ (n : ℝ)]
    exact_mod_cast hh
  · rw [Nat.cast_sub hx,sub_div,div_self unit_pos.ne',neg_div,sub_eq_neg_add]
    exact (congrArg (fun t ↦ -t + 1) (rescale x scale 40)).le

end Grid

end TruthMines.Sandglass
