module

public import TruthMines.Core.NumberTheory.ContinuedFractions.Basic
public import TruthMines.Core.LinearAlgebra.Matrix.TraceTwo
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Products of normalized traces

For a fixed unimodular matrix B write τ(k) for the trace of B^k.
Use τ(m) as a common denominator for all exponents in [0,m].
The trace relation reduces products to exponents in the same interval.
Only one further inverse of τ(m) is needed in the reduction.
-/

@[expose] public section
noncomputable section

namespace TruthMines.ContinuedFractions
open TruthMines.Core.NumberTheory.ContinuedFractions

open Matrix Core.LinearAlgebra

/-- Traces over a single period of exponents. -/
structure TracePeriod where
  B : Mat ℤ
  m : ℕ
  pos : 0 < m
  unit_det : B.det = 1 ∨ B.det = -1
  bound : ∀ k ≤ m, |(B^k).trace| ≤ (B^m).trace

namespace TracePeriod

variable (P : TracePeriod)

def tr (k : ℕ) : ℤ := (P.B ^ k).trace

def den : ℤ := P.tr P.m

def invDen : ℚ := (P.den : ℚ)⁻¹

def ratio (k : ℕ) : ℚ := (P.tr k : ℚ) / P.den

def sign (k : ℕ) : ℚ := (P.B.det : ℚ)^k

theorem den_ge : 2 ≤ P.den := by
  have h := P.bound 0 (Nat.zero_le _)
  simpa [pow_zero, trace_fin_two, den, tr] using h

theorem den_pos : 0 < P.den := lt_of_lt_of_le (by decide) P.den_ge

@[simp] theorem ratio_self : P.ratio P.m = 1 :=
  div_self (by exact_mod_cast P.den_pos.ne' : (P.den : ℚ) ≠ 0)

theorem sign_cases (k : ℕ) : P.sign k = 1 ∨ P.sign k = -1 := by
  unfold sign
  rcases P.unit_det with h|h
  · simp [h]
  · rw [h, Int.cast_neg, Int.cast_one]
    exact neg_one_pow_eq_or ℚ k

private theorem product_aux (s t : ℕ) :
    (P.tr s : ℚ) * P.tr t =
      P.tr (s+t) + P.sign (min s t) * (P.tr ((s-t)+(t-s)) : ℚ) := by
  rcases le_total t s with h|h
  · rw [min_eq_right h, Nat.sub_eq_zero_of_le h, add_zero]
    unfold tr sign
    exact_mod_cast TraceTwo.pow_skein P.B h
  · rw [min_eq_left h, Nat.sub_eq_zero_of_le h, zero_add, Nat.add_comm s t, mul_comm]
    unfold tr sign
    exact_mod_cast TraceTwo.pow_skein P.B h

theorem product_short {s t : ℕ} :
    P.ratio s * P.ratio t = P.invDen * P.ratio (s+t) +
      P.sign (min s t) * (P.invDen * P.ratio ((s-t)+(t-s))) := by
  unfold ratio invDen
  rw [div_mul_div_comm, product_aux]
  simp only [div_eq_mul_inv, _root_.mul_inv_rev]
  ring

theorem product_long {s t : ℕ} (hs : s ≤ P.m) (ht : t ≤ P.m) (h : P.m < s+t) :
    P.ratio s * P.ratio t = P.ratio (s+t-P.m) -
      P.sign (s+t-P.m) * (P.invDen * P.ratio (2*P.m-(s+t))) +
      P.sign (min s t) * (P.invDen * P.ratio ((s-t)+(t-s))) := by
  have he := P.product_aux P.m (s+t-P.m)
  rw [Nat.add_sub_of_le h.le, min_eq_right (by omega : s+t-P.m ≤ P.m),
    show P.m - (s+t-P.m) + (s+t-P.m-P.m) = 2*P.m-(s+t) by omega] at he
  have hd : (P.den : ℚ) ≠ 0 := by exact_mod_cast P.den_pos.ne'
  unfold ratio invDen
  rw [div_mul_div_comm, product_aux, eq_sub_of_add_eq he.symm]
  change ((P.den : ℚ) * _ - _ + _) / _ = _
  field_simp

end TracePeriod
end TruthMines.ContinuedFractions
