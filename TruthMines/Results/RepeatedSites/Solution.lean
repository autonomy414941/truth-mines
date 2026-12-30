module

public import TruthMines.Results.RepeatedSites.Statement
public import TruthMines.Results.RepeatedSites.Adaptive
public import TruthMines.Results.RepeatedSites.Halves
public import TruthMines.Results.RepeatedSites.Supplier
public import TruthMines.Results.RepeatedSites.Packing
public import TruthMines.Results.RepeatedSites.Palette
public import TruthMines.Results.RepeatedSites.Regrouping
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


noncomputable section

namespace TruthMines.Results.RepeatedSites

open Finset
open scoped BigOperators Classical

/-- The elementary lower tangent is enough for the exponential sum. -/
private theorem exp_bound {I : Type} [Fintype I] [Nonempty I] (S : I → ℝ)
    (w H : ℝ) (h : w * (𝔼 i, S i) ≤ H) : 1 ≤ 𝔼 i, Real.exp (H - w * S i) := by
  have ht := mean_le fun i => Real.add_one_le_exp (H - w * S i)
  rw [expect_add_distrib, expect_sub_distrib, Fintype.expect_const, Fintype.expect_const,
    ← mul_expect] at ht
  linarith

theorem obstruction_bound : Claim.obstruction := by
  intro I J T _ _ _ _ g x μ a w H b c hx hμ hm ha hw hb hc hH
  let M := min (Fintype.card I / (8 * a)) (√((Fintype.card I : ℝ) * Fintype.card J) / 2)
  have ht : 2 * M =
      min (Fintype.card I / (4 * a)) (√((Fintype.card I : ℝ) * Fintype.card J)) := by
    dsimp only [M]
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
    congr 1 <;> ring
  have hM : 0 ≤ M := le_min (by positivity) (by positivity)
  apply exp_bound (fun π : Equiv.Perm I => ∑ t, μ t * surplus g (x t ∘ π) a (b t π) (c t π)) w H
  refine le_trans ?_ hH
  refine mul_le_mul_of_nonneg_left ?_ hw
  rw [expect_sum_comm, ← ht]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hm hM)
  rw [sum_mul]
  refine sum_le_sum fun t _ => ?_
  rw [← mul_expect]
  exact mul_le_mul_of_nonneg_left (adaptive_bound I J g (x t) a (b t) (c t) (hx t) ha (hb t) (hc t))
    (hμ t)

public theorem supplier : Claim.supplier := supplier_bound

public theorem palette : Claim.palette := palette_bound

public theorem regrouping : Claim.regrouping := regrouping_bound

public theorem payload : Claim.payload := payload_bound

public theorem cutting : Claim.cutting := cutting_bound

public theorem halves : Claim.halves := halves_bound

public theorem adaptive : Claim.adaptive := adaptive_bound

public theorem obstruction : Claim.obstruction := obstruction_bound
end TruthMines.Results.RepeatedSites
