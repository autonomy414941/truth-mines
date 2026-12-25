module

public import TruthMines.Results.RandomTranslateCoverage.Penalty
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Changing the shift set on a single block
-/

@[expose] public section

open Finset
open scoped Pointwise

namespace TruthMines.Results.RandomTranslateCoverage

variable {N : ℕ} [NeZero N]
variable (W : ZMod N → ℝ) (P Q B R : Finset (ZMod N))

/-- Weighted hits with multiplicities. -/
noncomputable def hitMean (W : ZMod N → ℝ) (Q B : Finset (ZMod N)) : ℝ :=
  (∑ x, W x * hits Q B x) / N

/-- Mean number of hits in excess of the first. -/
noncomputable def excess (Q B : Finset (ZMod N)) : ℝ :=
  (∑ x : ZMod N, ((hits Q B x : ℝ) - if x ∈ Q + B then 1 else 0)) / N

lemma loss_union : loss W (P ∪ Q) B = loss (residual W P B) Q B := by
  unfold loss
  congr 1
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ Q + B <;> simp [residual, union_add, hx]

lemma loss_swap : loss (residual W P B) Q R = loss (residual W Q R) P B := by
  unfold loss
  congr 1
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ Q + R <;> simp [residual, hx]

lemma hitMean_eq_sum :
    hitMean W Q B = (∑ a ∈ Q, ∑ b ∈ B, W (a + b)) / N := by
  have he (x : ZMod N) : W x * hits Q B x = ∑ a ∈ Q, if x - a ∈ B then W x else 0 := by
    rw [hits, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  unfold hitMean
  simp_rw [he]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  rw [← Equiv.sum_comp (Equiv.addLeft a)]
  simp [sum_ite_mem]

lemma hitMean_bounds (hW : ∀ x, W x ∈ Set.Icc (0 : ℝ) 1) :
    (∑ x, W x) / N - loss W Q B ≤ hitMean W Q B ∧
    hitMean W Q B ≤ (∑ x, W x) / N - loss W Q B + excess Q B := by
  have point (x : ZMod N) :
      W x - residual W Q B x ≤ W x * hits Q B x ∧
      W x * hits Q B x ≤ W x - residual W Q B x +
        ((hits Q B x : ℝ) - if x ∈ Q + B then 1 else 0) := by
    by_cases h : x ∈ Q + B
    · have hp : (1 : ℝ) ≤ hits Q B x := by exact_mod_cast (hits_pos_iff Q B x).mpr h
      rw [residual, ite_eq_left h, ite_eq_left h]
      constructor
      · nlinarith [(hW x).1]
      · nlinarith [(hW x).2]
    · have hz := Nat.eq_zero_of_not_pos (mt (hits_pos_iff Q B x).mp h)
      simp [hz, residual, h]
  unfold hitMean loss excess
  rw [← sub_div, ← add_div, ← sum_sub_distrib, ← sum_add_distrib]
  exact ⟨div_le_div_of_nonneg_right (sum_le_sum fun x _ => (point x).1) (by positivity),
    div_le_div_of_nonneg_right (sum_le_sum fun x _ => (point x).2) (by positivity)⟩

/-- The two estimates (5) and (6) suffice to substitute R for B on block Q.
There is no bound required on the number of repeated hits of the adaptive B. -/
theorem replace_block (hW : ∀ x, W x ∈ Set.Icc (0 : ℝ) 1)
    {ξ χ : ℝ}
    (hm : hitMean (residual W P B) Q B ≤ hitMean (residual W P B) Q R + ξ)
    (hx : excess Q R ≤ χ) :
    loss (residual W Q R) P B ≤ loss W (P ∪ Q) B + (ξ + χ) := by
  have hF := residual_bound W P B hW
  have h₁ := (hitMean_bounds _ Q B hF).1
  have h₂ := (hitMean_bounds _ Q R hF).2
  rw [loss_union, ← loss_swap]
  linarith

end TruthMines.Results.RandomTranslateCoverage
