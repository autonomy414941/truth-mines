module

public import TruthMines.Results.BinarySidon.LinearProgram

/-!
# Counting the positive terms of the distance certificate
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.BinarySidon

open Finset Function Real
open scoped Classical

variable {n : ℕ} {X : Cube n} {ρ : ℝ} {C : Finset (Word n)}

def nearBound (n : ℕ) : ℝ := exp (0.14944698 * n * log 2)

theorem two_pow (n : ℕ) : (2:ℝ)^n = exp (n * log 2) := by
  rw [exp_nat_mul, exp_log (by norm_num : (0:ℝ) < 2)]

theorem pair_short (hc : IsSidon C) {z : Word n} (hz : z ≠ origin n) (hs : 0 ≤ slope z) :
    ((pairsAt C z).card : ℝ) ≤ nearBound n := by
  have he : ((pairsAt C z).card : ℝ) ≤ (2:ℝ)^wt z := by exact_mod_cast pairs_bound hc hz
  rw [two_pow] at he
  apply he.trans
  apply exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_right _ (log_nonneg (by norm_num))
  unfold slope at hs
  linarith

theorem pair_weight (hc : IsSidon C) (X : Cube n) (z : Word n) :
    (pairsAt C z).card * (slope z * kernel X z) ≤
      (n:ℝ) * ((if z = origin n then C.card * kernel X z else 0) + nearBound n * kernel X z) := by
  have hk := kernel_nonneg X z
  have hn := Nat.cast_nonneg (α := ℝ) n
  have hb : 0 ≤ nearBound n := (exp_pos _).le
  have hs : slope z ≤ (n:ℝ) := by
    unfold slope
    linarith [Nat.cast_nonneg (α := ℝ) (wt z)]
  rw [← mul_assoc, mul_comm ((pairsAt C z).card : ℝ)]
  by_cases hz : z = origin n
  · subst z
    rw [ite_eq_left rfl, mul_add, ← mul_assoc]
    have h := mul_le_mul hs (Nat.cast_le.mpr (pairs_origin C)) (Nat.cast_nonneg _) hn
    exact (mul_le_mul_of_nonneg_right h hk).trans (le_add_of_nonneg_right (by positivity))
  · rw [ite_eq_right hz, zero_add, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hk
    rcases le_total (slope z) 0 with h|h
    · exact (mul_nonpos_of_nonpos_of_nonneg h (Nat.cast_nonneg _)).trans (mul_nonneg hn hb)
    · exact mul_le_mul hs (pair_short hc hz h) (Nat.cast_nonneg _) hn

theorem Witness.upper (hw : Witness X ρ) (hc : IsSidon C) :
    ∑ z, (pairsAt C z).card * (slope z * kernel X z) ≤
      (n:ℝ) * (C.card * diagBound n + nearBound n) := by
  refine (sum_le_sum fun z _ ↦ pair_weight hc X z).trans ?_
  rw [← mul_sum, sum_add_distrib, sum_ite_eq', ite_eq_left (mem_univ _),
    ← mul_sum, hw.kernel_sum, mul_one]
  exact mul_le_mul_of_nonneg_left (add_le_add_left
    (mul_le_mul_of_nonneg_left hw.kernel_bound (Nat.cast_nonneg _)) _) (Nat.cast_nonneg _)

theorem Witness.packing (hw : Witness X ρ) (hn : 0 < n) (hc : IsSidon C) :
    0.00000002 * (C.card : ℝ)^2 ≤
      (2:ℝ)^n * (C.card * diagBound n + nearBound n) := by
  have h := (hw.lower C).trans
    (mul_le_mul_of_nonneg_left (hw.upper hc) (by positivity : 0 ≤ (2:ℝ)^n))
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hn : (0:ℝ) < n)
  convert h using 1 <;> ring

end TruthMines.Results.BinarySidon
