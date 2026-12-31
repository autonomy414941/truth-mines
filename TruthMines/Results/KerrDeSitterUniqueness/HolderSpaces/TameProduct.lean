/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces.Product
public import TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces.AffinePullback
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! # The tame coefficient estimate in the ordinary Hölder norm -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set
open scoped NNReal Topology ContDiff BigOperators

namespace TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces.BoundedHolder

open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Analysis.HolderSpaces.BoundedHolder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {m : ℕ} {α : ℝ≥0}

private theorem jet_norm (u : BoundedHolder E ℝ m α) {n : ℕ} (hn : n ≤ m) (x : E) :
    ‖iteratedFDeriv ℝ n (u : E → ℝ) x‖ ≤ ‖u‖ :=
  ((u.norm_le_iff ‖u‖₊).1 le_rfl).1 n hn x

private theorem jet_sub (hα : α ≤ 1) (u : BoundedHolder E ℝ m α) {n : ℕ} (hn : n ≤ m)
    (x y : E) : ‖iteratedFDeriv ℝ n (u : E → ℝ) x - iteratedFDeriv ℝ n (u : E → ℝ) y‖ ≤
      2*‖u‖*dist x y^(α:ℝ) := by
  have h := (iteratedFDeriv_holderWith_lower u hn hα).dist_le x y
  rw [dist_eq_norm] at h
  simpa only [NNReal.coe_mul, NNReal.coe_ofNat, coe_nnnorm] using h

/-- Highest-order derivatives of the second factor are multiplied only
by the zeroth-order Hölder norm of the coefficient. All terms containing
derivatives of that coefficient lose one derivative on the second factor. -/
theorem norm_mulHolder_tame (hα : α ≤ 1) (hm : 0 < m) (a u : BoundedHolder E ℝ m α) :
    ‖mulHolder hα a u‖ ≤ 4*2^m *
      (‖lowerHolder a (Nat.zero_le m) hα‖ * ‖u‖ +
        ‖a‖ * ‖lowerHolder u (Nat.sub_le m 1) hα‖) := by
  let a₀ := lowerHolder a (Nat.zero_le m) hα
  let u₁ := lowerHolder u (Nat.sub_le m 1) hα
  let C := ‖a₀‖*‖u‖ + ‖a‖*‖u₁‖
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have h₀ : (a₀ : E → ℝ) = a := coe_lowerHolder _ _ _
  have h₁ : (u₁ : E → ℝ) = u := coe_lowerHolder _ _ _
  have hterm {n i : ℕ} (hn : n ≤ m) (hi : i ≤ n) (x : E) :
      ‖iteratedFDeriv ℝ i (a : E → ℝ) x‖ * ‖iteratedFDeriv ℝ (n-i) (u : E → ℝ) x‖ ≤ C := by
    by_cases hz : i = 0
    · subst i
      rw [← h₀]
      exact (mul_le_mul (jet_norm a₀ le_rfl x) (jet_norm u (by omega) x) (norm_nonneg _) (norm_nonneg _)).trans
        (le_add_of_nonneg_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    · rw [← h₁]
      exact (mul_le_mul (jet_norm a (hi.trans hn) x) (jet_norm u₁ (by omega) x) (norm_nonneg _) (norm_nonneg _)).trans
        (le_add_of_nonneg_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  have hdiffTerm {n i : ℕ} (hn : n ≤ m) (hi : i ≤ n) (x y : E) :
      ‖iteratedFDeriv ℝ i (a : E → ℝ) x - iteratedFDeriv ℝ i (a : E → ℝ) y‖ *
          ‖iteratedFDeriv ℝ (n-i) (u : E → ℝ) x‖ +
        ‖iteratedFDeriv ℝ i (a : E → ℝ) y‖ *
          ‖iteratedFDeriv ℝ (n-i) (u : E → ℝ) x - iteratedFDeriv ℝ (n-i) (u : E → ℝ) y‖ ≤
        4*C*dist x y^(α:ℝ) := by
    let r := dist x y^(α:ℝ)
    have hr : 0 ≤ r := Real.rpow_nonneg dist_nonneg _
    by_cases hz : i = 0
    · subst i
      rw [← h₀]
      calc
        _ ≤ (2*‖a₀‖*r)*‖u‖ + ‖a₀‖*(2*‖u‖*r) := add_le_add
          (mul_le_mul (jet_sub hα a₀ le_rfl x y) (jet_norm u (by omega) x) (norm_nonneg _) (by positivity))
          (mul_le_mul (jet_norm a₀ le_rfl y) (jet_sub hα u (by omega) x y) (norm_nonneg _) (norm_nonneg _))
        _ = 4*(‖a₀‖*‖u‖)*r := by ring
        _ ≤ _ := by
          dsimp [C]
          gcongr
          exact le_add_of_nonneg_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    · rw [← h₁]
      calc
        _ ≤ (2*‖a‖*r)*‖u₁‖ + ‖a‖*(2*‖u₁‖*r) := add_le_add
          (mul_le_mul (jet_sub hα a (hi.trans hn) x y) (jet_norm u₁ (by omega) x) (norm_nonneg _) (by positivity))
          (mul_le_mul (jet_norm a (hi.trans hn) y) (jet_sub hα u₁ (by omega) x y) (norm_nonneg _) (norm_nonneg _))
        _ = 4*(‖a‖*‖u₁‖)*r := by ring
        _ ≤ _ := by
          dsimp [C]
          gcongr
          exact le_add_of_nonneg_left (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hfun : (mulHolder hα a u : E → ℝ) = fun x => a x*u x :=
    funext (mulHolder_apply hα a u)
  have hbound : HolderJetBoundsOn m α (4*2^m*C) (mulHolder hα a u) univ := by
    rw [hfun]
    refine ⟨fun x _ => (a.contDiff.mul u.contDiff).contDiffAt, ?_, ?_⟩
    · intro n hn x _
      refine (norm_iteratedFDeriv_mul_le a.contDiff u.contDiff x (by exact_mod_cast hn)).trans ?_
      calc
        _ ≤ ∑ i ∈ Finset.range (n+1), (n.choose i:ℝ)*C := by
          apply Finset.sum_le_sum
          intro i hi
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (hterm hn (by simpa using hi) x) (Nat.cast_nonneg _)
        _ = (2:ℝ)^n*C := by rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow]; norm_num
        _ ≤ 2^m*C := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) hC
        _ ≤ _ := by
          have hh : 0 ≤ (2:ℝ)^m*C := by positivity
          rw [mul_assoc]
          linarith
    · intro n hn x _ y _
      have ha : ContDiff ℝ n (a : E → ℝ) := a.contDiff.of_le (by exact_mod_cast hn)
      have hu : ContDiff ℝ n (u : E → ℝ) := u.contDiff.of_le (by exact_mod_cast hn)
      refine (norm_iteratedFDeriv_mul_sub_le ha hu x y).trans ?_
      calc
        _ ≤ ∑ i ∈ Finset.range (n+1), (n.choose i:ℝ)*(4*C*dist x y^(α:ℝ)) := by
          apply Finset.sum_le_sum
          intro i hi
          exact mul_le_mul_of_nonneg_left (hdiffTerm hn (by simpa using hi) x y) (Nat.cast_nonneg _)
        _ = (2:ℝ)^n*(4*C*dist x y^(α:ℝ)) := by rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow]; norm_num
        _ ≤ 2^m*(4*C*dist x y^(α:ℝ)) := by
          exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) (by positivity)
        _ = _ := by ring
  exact HolderJetBoundsOn.norm_le_of_coe hbound (by positivity)

end TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces.BoundedHolder
end
