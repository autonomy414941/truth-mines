module

public import TruthMines.OddSums.Rate
public import TruthMines.Core.InformationTheory.DyadicLog

/-!
# A certified numerical rate for three defective items
-/

@[expose] public section

noncomputable section

namespace TruthMines.OddSums

open Finset Function Real
open scoped Classical

open EvenSums TruthMines.Core.InformationTheory.SubsetSum

open TruthMines.Core.InformationTheory TruthMines.Core.InformationTheory.Grid

private theorem prefix_estimate : log (base 2) ≤ 0.980829254 := by
  have he := log_upper (n := 8) (d := 3) (x := 980829254) (by decide +kernel)
  have hc : base 2 = 8/3 := by norm_num [base, Nat.choose]
  rw [hc]
  norm_num [Grid.val, Grid.scale] at he ⊢
  exact he

theorem three_budget : budget 2 (log 3/2) = base 2 * exp (log 3/4) := by
  unfold budget
  change (∑ i : Fin 4, edge (s := 2) (log 3/2) i) = _
  have hb : base 2 = 8/3 := by norm_num [base, Nat.choose]
  rw [hb]
  have h : exp (-(log 3*3/4)) = exp (log 3/4) / 3 := by
    rw [show -(log 3 * 3 / 4) = log 3 / 4 - log 3 by ring, exp_sub,
      exp_log (by norm_num : (0:ℝ) < 3)]
  norm_num [Fin.sum_univ_succ, edge, meanCost, square, centered]
  ring_nf at h ⊢
  rw [h]
  ring

theorem three_comparison : oddBound 2 (log 3/2) < 0.50877991 * log 2 := by
  have hl := log_lower (n := 2) (d := 1) (x := 693147180) (by decide +kernel)
  have hu := log_upper (n := 3) (d := 1) (x := 1098612290) (by decide +kernel)
  norm_num [Grid.val, Grid.scale] at hl hu
  let X := log (base 2)
  let Y := log (budget 2 (log 3/2))
  have hx : 0 < X := log_pos (base_gt (by norm_num))
  have hy : 0 ≤ Y := log_nonneg (budget_ge (by norm_num) (by positivity))
  have hp : 0.719104483 * X < 2 * (0.50877991 * log 2) := by
    unfold X
    linarith [prefix_estimate]
  have hq : (1 - 0.719104483) * Y < 0.50877991 * log 2 := by
    unfold Y
    rw [three_budget, log_mul (base_pos _).ne' (exp_pos _).ne', log_exp]
    linarith [prefix_estimate]
  unfold oddBound
  norm_num only [Nat.cast_ofNat, show (2:ℝ)-1 = 1 by norm_num, one_mul]
  apply (div_lt_iff₀ (show 0 < 2*Y+X by positivity)).mpr
  change X*Y < _
  linarith [mul_le_mul_of_nonneg_right hp.le hy, mul_lt_mul_of_pos_right hq hx]

/-- Every length-n binary counting design identifying all three-element
subsets has at most 2^(0.50877991 n) items for all sufficiently large n. -/
theorem three_design_rate :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (A : Type) [Fintype A] (f : A → Word n),
      Tests 3 f → (Fintype.card A : ℝ) ≤ exp (n * (0.50877991 * log 2)) :=
  odd_design_rate (by decide) (by positivity) three_comparison

end TruthMines.OddSums
