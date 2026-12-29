/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.ClassicalLengths.Gap

/-!
# Charging the coefficients reaching back before a block

The window contains L−1 capped values of the residual mass.
Its one-step drop pays for coefficients reaching back before L,
when the residual mass L steps ago was below the cap.
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.ClassicalLengths

open Finset SecondOrder
noncomputable section

variable {k n i j r m : ℕ} {d t : ℝ}
variable {A B W : ℕ → ℝ} {M : ℝ} {h : ℕ}

variable {L : ℕ} {H U : ℝ}

/-- Window of the preceding L−1 capped residual masses. -/
def window (A : ℕ → ℝ) (H : ℝ) (L j : ℕ) :=
  ∑ i ∈ Icc 1 (L-1), min (rest A (j-i)) H

lemma window_bound (hh : 0 ≤ H) (ha : ∀ i, 0 ≤ A i)
    (hu : 0 ≤ rest A h) (hj : j ≤ h) :
    0 ≤ window A H L j ∧ window A H L j ≤ L*H := by
  constructor
  · exact sum_nonneg fun i _ =>
      le_min (hu.trans (rest_anti ha (by omega))) hh
  calc
    _ ≤ ∑ _i ∈ Icc 1 (L-1), H := sum_le_sum fun _ _ => min_le_right _ _
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Icc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show L-1+1-1 ≤ L by omega)) hh

lemma window_anti (ha : ∀ i, 0 ≤ A i) (hij : i ≤ j) :
    window A H L j ≤ window A H L i :=
  sum_le_sum fun u _ => min_le_min (rest_anti ha (by omega)) le_rfl

lemma window_drop (A : ℕ → ℝ) (hL : 1 ≤ L) (j : ℕ) (H : ℝ) :
    window A H L (j-1) - window A H L j =
      min (rest A (j-L)) H - min (rest A (j-1)) H := by
  induction L,hL using Nat.le_induction with
  | base => simp [window]
  | succ L hL ih =>
    unfold window at *
    rw [Nat.add_sub_cancel,← Nat.sub_add_cancel hL,sum_Icc_succ_top (by omega),
      sum_Icc_succ_top (by omega),Nat.sub_add_cancel hL]
    rw [show j-1-L = j-(L+1) by omega]
    linarith only [ih]

/-- At a positive distance all contributions from the preceding
block are available, except for a window of older coefficients. -/
lemma using_block (ha : ∀ i, 0 ≤ A i) (hL : 1 ≤ L) (hj : L ≤ j)
    (ih : ∀ i, 1 ≤ i → i < j → W i ≤ M)
    (ht : ∀ i, L ≤ i → i < j → U ≤ M-W i) :
    (1-rest A (j-L))*U ≤ credit A W M j := by
  rw [rest,sub_sub_cancel,sum_mul]
  refine le_trans (sum_le_sum ?_) (credit_part ha ih (by omega))
  intro i hi
  have := mem_Icc.mp hi
  exact mul_le_mul_of_nonneg_left (ht _ (by omega) (by omega)) (ha _)

lemma paying_window {P : ℝ} (ha : ∀ i, 0 ≤ A i) (hL : 1 ≤ L) (hj : L ≤ j)
    (ih : ∀ i, 1 ≤ i → i < j → W i ≤ M)
    (ht : ∀ i, L ≤ i → i < j → U ≤ M-W i)
    (hp : U ≤ P) (hs : rest A (j-L) ≤ H) :
    U - A j + (M-U)*rest A (j-1) - P*(window A H L (j-1) - window A H L j) ≤
      M * rest A (j-1) - A j + credit A W M j := by
  have hy : rest A (j-1) ≤ rest A (j-L) := rest_anti ha (by omega)
  rw [window_drop _ hL,min_eq_left hs,min_eq_left (hy.trans hs)]
  linarith only [using_block ha hL hj ih ht,
    mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr hy)]

end

end TruthMines.NonOverlappingCodes.ClassicalLengths
