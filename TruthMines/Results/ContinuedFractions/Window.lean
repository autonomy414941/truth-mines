module

public import TruthMines.Results.ContinuedFractions.Centered
public import TruthMines.Results.ContinuedFractions.Contraction
public import TruthMines.Core.NumberTheory.Transcendence.ExponentialApproximation
public import TruthMines.Core.NumberTheory.Arith.AlgHeight.LinearHeight
import Mathlib.Tactic.Linarith

/-!
# Matching the word length to the exponential scale

Use L = 4^n and p = 8(n+1). Every p-letter continuant is at least
L². Products of any bounded multiple of p letters have height at
most exponential in n, uniformly in the starting point.
-/

@[expose] public section
noncomputable section

open TruthMines.Core.NumberTheory.Transcendence.ExponentialApproximation

open TruthMines.Core.NumberTheory.Arith

namespace TruthMines.ContinuedFractions
open TruthMines.Core.NumberTheory.ContinuedFractions

open Filter
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions

def window (n : ℕ) := 8*(n+1)

def two : Radix := ⟨2, by decide⟩

def zoom (n : ℕ) : ℚ := two.step n

theorem zoom_ge (n : ℕ) : 1 ≤ zoom n := by
  unfold zoom
  exact_mod_cast two.step_pos n

theorem zoom_controlled : LinearHeight zoom := by
  unfold zoom
  simpa only [Radix.clock, inv_inv] using two.controlled.inv

variable {b H : ℕ} {d : ℕ → ℤ}

namespace Alphabet

variable (hd : Alphabet d b)
include hd

theorem zoom_sq (i n : ℕ) : (zoom n)^2 ≤ q d i (window n) := by
  rw [q, product, liftMat_apply, zoom, Radix.step, two]
  simp only [Nat.cast_pow, ← pow_mul]
  have h : (2 : ℤ)^(2*n*2) ≤ (2 : ℤ)^(window n/2) :=
    pow_le_pow_right₀ (by decide) (by unfold window; omega)
  exact_mod_cast h.trans (hd.lower ..)

omit hd in
def cost (b H : ℕ) : ℝ := (16*H : ℕ) * Real.log (b+1 : ℝ)

omit hd in
theorem cost_nonneg (b H : ℕ) : 0 ≤ cost b H :=
  mul_nonneg (by positivity) (Real.log_nonneg (by simp))

theorem size (i n k : ℕ) (hn : 1 ≤ n) (hk : k ≤ H*window n) :
    (word d i k 0 0 : ℝ) ≤ scale (cost b H) n := by
  have he : scale (cost b H) n = (b+1 : ℝ) ^ (16*H*n) := by
    rw [scale, cost, mul_right_comm, ← Nat.cast_mul, Real.exp_nat_mul, Real.exp_log (by positivity)]
  have hw : window n ≤ 16*n := by unfold window; omega
  rw [he]
  refine le_trans (b := (b+1 : ℝ)^k) (by exact_mod_cast hd.upper i k) ?_
  apply pow_le_pow_right₀ (by simp)
  exact hk.trans ((Nat.mul_le_mul_left H hw).trans_eq (by ring))

theorem product_controlled (i k : ℕ → ℕ) (hk : ∀ n, k n ≤ H*window n) (r s : Fin 2) :
    LinearHeight fun n => product d (i n) (k n) r s := by
  apply LinearHeight.of_int (p := fun n => word d (i n) (k n) r s) (cost_nonneg b H)
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Int.norm_eq_abs, abs_of_nonneg (by exact_mod_cast hd.nonneg ..)]
  exact le_trans (by exact_mod_cast hd.entry_le (i n) (k n) r s) ((TruthMines.ContinuedFractions.Alphabet.size hd) _ _ _ hn (hk n))

theorem normalized_controlled (i k : ℕ → ℕ) (hk : ∀ n, k n ≤ H*window n) (r s : Fin 2) :
    LinearHeight fun n => normalized d (i n) (k n) r s := by
  simp only [norm_entry]
  exact ((TruthMines.ContinuedFractions.Alphabet.product_controlled hd) i k hk r s).div ((TruthMines.ContinuedFractions.Alphabet.product_controlled hd) i k hk 0 0)

theorem center_controlled (i : ℕ → ℕ) :
    LinearHeight fun n => center d (i n) (window n) :=
  TruthMines.ContinuedFractions.Alphabet.normalized_controlled (H := 1) hd i window (by simp) 1 0

end Alphabet

abbrev Series (d : ℕ → ℤ) (H : ℕ) := ∀ n, Jump d (window n) H

namespace Series

variable (hd : Alphabet d b) (J : Series d H)

def traces : TraceScale where
  period n := (J n).run.period
  cost := TruthMines.ContinuedFractions.Alphabet.cost b 4 + 1
  nonneg := add_nonneg (TruthMines.ContinuedFractions.Alphabet.cost_nonneg ..) zero_le_one
  upper := by
    filter_upwards [eventually_ge_atTop 1, absorb (lt_add_one (TruthMines.ContinuedFractions.Alphabet.cost b 4)) 2] with n hn he
    rw [Int.norm_eq_abs, abs_of_pos (by exact_mod_cast (J n).run.period.den_pos),
      TracePeriod.den, TracePeriod.tr, (J n).run.full]
    refine le_trans ?_ he
    refine le_trans (b := (2 : ℝ)*word d (J n).start (J n).run.length 0 0)
      (by exact_mod_cast hd.trace_le ..) ?_
    exact mul_le_mul_of_nonneg_left ((TruthMines.ContinuedFractions.Alphabet.size hd) _ _ _ hn (J n).run.upper) (by norm_num)
  lower := by
    apply Eventually.of_forall
    intro n
    have hu := (le_self_pow₀ (zoom_ge n) (by decide : 2 ≠ 0)).trans
      ((TruthMines.ContinuedFractions.Alphabet.zoom_sq hd) (J n).start n)
    have hv : q d (J n).start (window n) ≤ q d (J n).start (J n).run.length := by
      unfold q product
      simp only [liftMat_apply]
      exact_mod_cast hd.mono _ (J n).run.lower
    apply (two.step_ge n).trans
    unfold zoom at hu
    exact_mod_cast hu.trans (hv.trans ((J n).den_ge hd))

end Series
end TruthMines.ContinuedFractions
