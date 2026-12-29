module

public import TruthMines.Results.BinarySidon.Typical
import TruthMines.Core.Analysis.PolynomialExponentialDecay

/-!
# Restricting to large Hamming levels at negligible cost
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.BinarySidon

open Finset Function Real
open scoped Classical

open Filter Matrix

variable {p : ℝ} {n : ℕ}

abbrev Pattern (n : ℕ) := Bool → Fin (n+1)

def level (u : Pattern n) : Finset (Word n) := univ.filter (fun x ↦ hist x = u)

def minSize (p : ℝ) (n : ℕ) : ℝ := exp (n * (binEntropy p - 2*tol))

def retained (p : ℝ) {n : ℕ} (x : Word n) : Prop :=
  typical p x ∧ minSize p n ≤ ((level (hist x)).card : ℝ)

theorem retained_shuffle (p : ℝ) (σ : Reorder n) (x : Word n) :
    retained p (shuffle σ x) ↔ retained p x := by
  have he : hist (shuffle σ x) = hist x := hist_reindex x σ
  simp [retained, typical_shuffle, he]

def levelLoss (p : ℝ) {n : ℕ} (x : Word n) : ℝ :=
  if typical p x ∧ ¬retained p x then prob p x else 0

theorem levelLoss_bound (hp : p ∈ Set.Ioo (0:ℝ) 1) (u : Pattern n) :
    ∑ x ∈ level u, levelLoss p x ≤ exp (-(n:ℝ)*tol) := by
  by_cases hu : minSize p n ≤ ((level u).card : ℝ)
  · have he (x : Word n) (hx : x ∈ level u) : levelLoss p x = 0 := by
      have hh : hist x = u := (mem_filter.mp hx).2
      simp [levelLoss, retained, hh, hu]
    rw [sum_eq_zero he]
    exact (exp_pos _).le
  calc
    _ ≤ ∑ _x ∈ level u, exp (-(n:ℝ)*(binEntropy p - tol)) := by
      apply sum_le_sum
      intro x _
      unfold levelLoss
      split
      · rename_i h
        exact (typical_bounds hp h.1).2
      · exact (exp_pos _).le
    _ = ((level u).card : ℝ) * exp (-(n:ℝ)*(binEntropy p - tol)) := by simp
    _ ≤ minSize p n * exp (-(n:ℝ)*(binEntropy p - tol)) :=
      mul_le_mul_of_nonneg_right (lt_of_not_ge hu).le (exp_pos _).le
    _ = _ := by rw [minSize, ← exp_add]; congr 1; ring

theorem retained_loss (hp : p ∈ Set.Ioo (0:ℝ) 1) (n : ℕ) :
    loss p (retained p : Word n → Prop) ≤ loss p (typical p : Word n → Prop) +
      ((n:ℝ)+1)^2 * exp (-(n:ℝ)*tol) := by
  calc
    _ = loss p (typical p : Word n → Prop) + ∑ x : Word n, levelLoss p x := by
      rw [loss, loss, ← sum_add_distrib]
      apply sum_congr rfl
      intro x _
      by_cases h : typical p x <;> simp [h, retained, levelLoss]
      split <;> rename_i hh
      · rw [ite_eq_right (not_lt.mpr hh)]
      · rw [ite_eq_left (lt_of_not_ge hh)]
    _ ≤ _ := by
      apply add_le_add_right
      rw [← sum_fiberwise univ (hist (n := n) (α := Bool)) (levelLoss p)]
      exact (sum_le_sum fun u _ ↦ levelLoss_bound hp u).trans_eq (by simp)

theorem retained_small (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    ∀ᶠ n : ℕ in atTop, loss p (retained p : Word n → Prop) ≤ 0.00000000000000000001 := by
  filter_upwards [loss_small hp (by norm_num : (0:ℝ) < 0.000000000000000000005),
    Core.Analysis.eventually_pow_add_one_mul_exp_neg_le 2 tol_pos (by norm_num : (0:ℝ) < 0.000000000000000000005)] with n h1 h2
  exact (retained_loss hp n).trans (by linarith)

theorem level_entry {X : Cube n} (hi : Fixed X) (hx : X.PosSemidef)
    (hs : diagonal (mask (retained p)) * X = X) (x : Word n) :
    minSize p n * X x x ≤ X.trace := by
  by_cases hr : retained p x
  · have he (y : Word n) (hy : y ∈ level (hist x)) : X x x = X y y :=
      hi.level (mem_filter.mp hy).2.symm
    calc
      _ ≤ ((level (hist x)).card : ℝ) * X x x := mul_le_mul_of_nonneg_right hr.2 hx.diag_nonneg
      _ = ∑ _y ∈ level (hist x), X x x := by simp
      _ = ∑ y ∈ level (hist x), X y y := sum_congr rfl he
      _ ≤ ∑ y, X y y := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun _ _ _ ↦ hx.diag_nonneg)
      _ = _ := rfl
  · have he := congrFun (congrFun hs x) x
    simp [diagonal_mul, mask, hr] at he
    rw [← he, mul_zero]
    exact hx.trace_nonneg

theorem diagonal_mass {X : Cube n} (hi : Fixed X) (hx : X.PosSemidef)
    (hs : diagonal (mask (retained p)) * X = X) :
    minSize p n * (∑ x, X x x ^ 2) ≤ X.trace ^ 2 := by
  calc
    _ = ∑ x, minSize p n * X x x * X x x := by simp only [mul_sum, sq, mul_assoc]
    _ ≤ ∑ x, X.trace * X x x := sum_le_sum fun x _ ↦
      mul_le_mul_of_nonneg_right (level_entry hi hx hs x) hx.diag_nonneg
    _ = _ := by rw [← mul_sum, sq]; rfl

end TruthMines.Results.BinarySidon
