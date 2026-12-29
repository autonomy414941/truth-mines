module

import TruthMines.Core.Analysis.PolynomialExponentialDecay
public import TruthMines.Results.EvenSums.Statement
import TruthMines.Results.EvenSums.Scale
import TruthMines.Core.InformationTheory.DyadicLog

/-!
# Proofs for upper rates of even-order binary subset-sum designs
-/

noncomputable section

namespace TruthMines.Results.EvenSums

open Finset Function Real Filter
open scoped Classical
open TruthMines.Core.InformationTheory.SubsetSum
open TruthMines.Core.InformationTheory TruthMines.Core.InformationTheory.Grid

section
variable {s : ℕ} {t R p r : ℝ}

private theorem eventual (hs : 2 ≤ s) (ht : 0 ≤ t) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (h1 : p * log (base s) ≤ s * R) (h2 : (1-p)*log (mass s t) ≤ s * R)
    (hr : R < r) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (A : Type) [Fintype A] (f : A → Word n),
      Design s f → (Fintype.card A : ℝ) ≤ exp (n*r) := by
  have hc := constant_pos s ht
  have hsp : 0 < (s:ℝ) := by exact_mod_cast (show 0 < s by omega)
  apply eventually_atTop.1
  filter_upwards [TruthMines.Core.Analysis.eventually_pow_add_one_mul_exp_neg_le s (mul_pos hsp (sub_pos.mpr hr))
    (inv_pos.mpr hc)] with n hn
  intro A _ f hf
  have he := scale hs ht hp hp' h1 h2 hf
  have hh : constant s t * ((n:ℝ)+1)^s ≤ exp (n * (s * (r-R))) := by
    rw [neg_mul, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _),
      inv_mul_eq_div, le_div_iff₀ hc, mul_comm] at hn
    exact hn
  apply le_of_pow_le_pow_left₀ (show s ≠ 0 by omega) (by positivity)
  refine he.trans ((mul_le_mul_of_nonneg_right hh (exp_pos _).le).trans_eq ?_)
  rw [← exp_add, ← exp_nat_mul]
  congr 1
  ring

end

/-- For every fixed even subset size 2s ≥ 4, every rate strictly above
the stated bound is eventually impossible. Each column represents one
item. Observations count the selected items in each binary test. -/
public theorem even_design_rate : Claim.even_design_rate := by
  intro s t r hs ht hr
  let X := log (base s)
  let Y := log (mass s t)
  have hx : 0 < X := log_pos (base_gt hs)
  have hy : 0 ≤ Y := log_nonneg (mass_ge s ht)
  have hz : 0 < X+Y := by positivity
  have hsp : 0 < (s:ℝ) := by exact_mod_cast (show 0 < s by omega)
  have he : (s:ℝ)*bound s t = X * Y / (X+Y) := by
    change (s:ℝ) * (X*Y / ((X+Y)*s)) = _
    field_simp
  refine eventual hs ht (div_nonneg hy hz.le) ((div_le_one hz).mpr (by linarith)) ?_ ?_ hr
  · rw [he]
    change Y/(X+Y) * X ≤ _
    exact le_of_eq (by ring)
  · rw [he]
    change (1-Y/(X+Y)) * Y ≤ _
    exact le_of_eq (by field_simp; ring)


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

private theorem four_comparison : bound 2 (log 1.565) < 0.41698915 * log 2 := by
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
public theorem four_design_rate : Claim.four_design_rate :=
  even_design_rate (by decide) (log_nonneg (by norm_num)) four_comparison

end TruthMines.Results.EvenSums
