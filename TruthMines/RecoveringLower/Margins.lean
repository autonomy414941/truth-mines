module

public import TruthMines.RecoveringLower.Costs

/-!
# Rational logarithm certificates for all three margins
-/

@[expose] public section

noncomputable section

namespace TruthMines.RecoveringLower

open Finset Real
open scoped Classical BigOperators

open TruthMines.Sandglass.Grid

theorem two_lower : 69314717/100000000 ≤ log 2 := by
  have h := log_lower (n := 2) (d := 1) (x := 693147170) (by decide +kernel)
  norm_num [Sandglass.Grid.val,scale] at h ⊢
  exact h

private theorem z_lower : -(93013615/100000000) ≤ log z := by
  have h := log_upper (n := 2000) (d := 789) (x := 930136150) (by decide +kernel)
  rw [← neg_le_neg_iff,neg_neg,← log_inv]
  norm_num [Sandglass.Grid.val,scale,z] at h ⊢
  exact h

private theorem pair_upper : log (2*(1+z)) ≤ 102568312/100000000 := by
  have h := log_upper (n := 2789) (d := 1000) (x := 1025683120) (by decide +kernel)
  norm_num [Sandglass.Grid.val,scale,z] at h ⊢
  exact h

private theorem w_lower : 26466928/100000000 ≤ log w := by
  have h := log_lower (n := 1303) (d := 1000) (x := 264669280) (by decide +kernel)
  norm_num [Sandglass.Grid.val,scale,w] at h ⊢
  exact h

private theorem v_lower : -(83421264/100000000) ≤ log v := by
  have h := log_upper (n := 2303) (d := 1000) (x := 834212640) (by decide +kernel)
  rw [← neg_le_neg_iff,neg_neg,← log_inv]
  norm_num [Sandglass.Grid.val,scale,v] at h ⊢
  exact h

private theorem u_lower : -(33313981/100000000) ≤ log u := by
  have h := log_upper (n := 100000) (d := 71667) (x := 333139810) (by decide +kernel)
  rw [← neg_le_neg_iff,neg_neg,← log_inv]
  norm_num [Sandglass.Grid.val,scale,u] at h ⊢
  exact h

private theorem six_upper : log 6 ≤ 179175949/100000000 := by
  have h := log_upper (n := 6) (d := 1) (x := 1791759490) (by decide +kernel)
  norm_num [Sandglass.Grid.val,scale] at h ⊢
  exact h

private theorem quad_upper : log (1+(2*u+u^2)^2) ≤ 156666345/100000000 := by
  have h := log_upper (n := 479063723332238914321) (d := 100000000000000000000)
    (x := 1566663450) (by decide +kernel)
  norm_num [Sandglass.Grid.val,scale,u] at h ⊢
  exact h

private theorem four : log 4 = 2*log 2 := by
  rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
  norm_num

theorem pair_margin :
    31040*log 2 + 137920*log (2*(1+z)) - 2*118529*log 2 -
      2829/10000*137920*log z ≤ 50430*log 2 := by
  linarith only [two_lower,z_lower,pair_upper]

theorem triple_margin :
    31040*log 4 + 137920*log 4 - 3*118529*log 2 -
      (137920/2*log v + 2829/10000*137920*log w) ≤ 50430*log 2 := by
  linarith only [four,two_lower,v_lower,w_lower]

theorem quad_margin :
    31040*log 6 + 137920*log (1+(2*u+u^2)^2) - 4*118529*log 2 -
      2*137920*log u ≤ 50430*log 2 := by
  linarith only [two_lower,six_upper,quad_upper,u_lower]

end TruthMines.RecoveringLower
