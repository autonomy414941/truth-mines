module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Prod
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From a family of finite constructions to a solution-free exponent

We need the bound at every sufficiently large integer, including the gaps
between consecutive sizes produced by a digit construction.
-/

open Filter Finset

@[expose] public section

namespace TruthMines.RuzsaTypical

/-- Only constant quadruples can solve the equation, including when some of
the entries repeat. -/
def BeatsTwoThirds (s a c : ℕ) : Prop :=
  ∃ δ : ℝ, 2 / 3 < δ ∧ ∀ᶠ N : ℕ in atTop,
    ∃ A : Finset ℕ, A ⊆ Icc 1 N ∧ (N : ℝ) ^ δ ≤ A.card ∧
      ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, ∀ w ∈ A,
        a * x + (s - a) * y = c * z + (s - c) * w → x = y ∧ y = z ∧ z = w

/-- Allow a fixed overhead `C` in the interval length. Increasing the number
of layers amortizes this overhead. -/
theorem beats_of_layers {s a c C R B : ℕ} {δ : ℝ} (hC : 0 < C) (hR : 1 < R)
    (hδ : 2 / 3 < δ) (hg : (R : ℝ) ^ δ < B)
    (build : ∀ k : ℕ, ∃ A : Finset ℕ, A ⊆ Icc 1 (R ^ k * C) ∧ A.card = B ^ k ∧
      ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, ∀ w ∈ A,
        a * x + (s - a) * y = c * z + (s - c) * w → x = y ∧ y = z ∧ z = w) :
    BeatsTwoThirds s a c := by
  have hRp : 0 < R := by omega
  have hRδ : 0 < (R : ℝ) ^ δ := by positivity
  have hratio : 1 < (B : ℝ) / (R : ℝ) ^ δ := (one_lt_div hRδ).mpr hg
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1
    ((tendsto_pow_atTop_atTop_of_one_lt hratio).eventually
      (eventually_ge_atTop (((R : ℝ) * C) ^ δ)))
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [eventually_ge_atTop (R ^ k₀ * C)] with N hN
  let k := Nat.log R (N / C)
  have hlo : R ^ k₀ ≤ N / C := (Nat.le_div_iff_mul_le hC).mpr hN
  have hk : k₀ ≤ k := Nat.le_log_of_pow_le hR hlo
  have hkn : R ^ k * C ≤ N := (Nat.le_div_iff_mul_le hC).mp
    (Nat.pow_log_le_self R (ne_of_gt (lt_of_lt_of_le (by positivity) hlo)))
  obtain ⟨A, hA, hcard, hsol⟩ := build k
  refine ⟨A, hA.trans (Icc_subset_Icc_right hkn), ?_, hsol⟩
  have hu : N < R ^ (k + 1) * C :=
    (Nat.div_lt_iff_lt_mul hC).mp (Nat.lt_pow_succ_log_self hR _)
  have hbound := hk₀ k hk
  rw [div_pow, le_div_iff₀ (by positivity)] at hbound
  rw [hcard, Nat.cast_pow]
  calc
    (N : ℝ) ^ δ ≤ ((R : ℝ) ^ (k + 1) * C) ^ δ :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hu.le) (by linarith)
    _ = ((R : ℝ) * C) ^ δ * ((R : ℝ) ^ δ) ^ k := by
      rw [show (R : ℝ) ^ (k + 1) * C = ((R : ℝ) * C) * (R : ℝ) ^ k by ring,
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast_mul (by positivity),
        mul_comm (k : ℝ), Real.rpow_mul_natCast (by positivity)]
    _ ≤ _ := hbound

end TruthMines.RuzsaTypical
