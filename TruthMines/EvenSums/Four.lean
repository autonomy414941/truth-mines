module

public import TruthMines.EvenSums.Rate
public import TruthMines.Core.InformationTheory.DyadicLog

/-!
# An explicit bound for four distinct summands
-/

@[expose] public section

noncomputable section

namespace TruthMines.EvenSums

open Finset Function Real
open scoped Classical
open TruthMines.Core.InformationTheory.SubsetSum

open TruthMines.Core.InformationTheory TruthMines.Core.InformationTheory.Grid

private theorem prefix_log : log (base 2) ≤ 0.980829254 := by
  have he := log_upper (n := 8) (d := 3) (x := 980829254) (by decide +kernel)
  have hc : base 2 = 8/3 := by norm_num [base, Nat.choose]
  rw [hc]
  norm_num [Grid.val, Grid.scale] at he ⊢
  exact he

private theorem mass_four :
    mass 2 (log 1.565) = 25063643761 / 6132859400 := by
  have hm : exp (log 1.565 * (-3)) = ((1.565:ℝ)^3)⁻¹ := by
    rw [mul_neg, exp_neg, mul_comm, ← Nat.cast_ofNat (n := 3), exp_nat_mul,
      exp_log (by norm_num : (0:ℝ) < 1.565)]
  unfold mass
  change (∑ i : Fin 5, weight (s := 2) (log 1.565) i) = _
  norm_num [Fin.sum_univ_succ, weight] at hm ⊢
  rw [hm, exp_log (by norm_num : (0:ℝ) < 313/200)]
  norm_num

private theorem suffix_log : log (mass 2 (log 1.565)) ≤ 1.407757240 := by
  have he := log_upper (n := 25063643761) (d := 6132859400) (x := 1407757240)
    (by decide +kernel)
  rw [mass_four]
  norm_num [Grid.val, Grid.scale] at he ⊢
  exact he

theorem four_comparison : bound 2 (log 1.565) < 0.41698915 * log 2 := by
  have hl := log_lower (n := 2) (d := 1) (x := 693147180) (by decide +kernel)
  norm_num [Grid.val, Grid.scale] at hl
  let X := log (base 2)
  let Y := log (mass 2 (log 1.565))
  have hx : 0 < X := log_pos (base_gt (by norm_num))
  have hy : 0 ≤ Y := log_nonneg (mass_ge _ (log_nonneg (by norm_num)))
  have hp : 0.589368333 * X < 2 * (0.41698915 * log 2) := by
    unfold X
    linarith [prefix_log, hl]
  have hq : (1 - 0.589368333) * Y < 2 * (0.41698915 * log 2) := by
    unfold Y
    linarith [suffix_log, hl]
  unfold bound
  push_cast
  apply (div_lt_iff₀ (show 0 < (X+Y)*2 by positivity)).mpr
  change X*Y < _
  linarith [mul_le_mul_of_nonneg_right hp.le hy, mul_lt_mul_of_pos_right hq hx]

/-- Every sufficiently long binary code with distinct four-element subset
sums has at most 2^(0.41698915 n) messages. -/
theorem four_design_rate :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (A : Type) [Fintype A] (f : A → Word n),
      Design 2 f → (Fintype.card A : ℝ) ≤ exp (n * (0.41698915 * log 2)) :=
  even_design_rate (by decide) (log_nonneg (by norm_num)) four_comparison

end TruthMines.EvenSums
