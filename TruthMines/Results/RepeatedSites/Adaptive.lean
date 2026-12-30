module

public import TruthMines.Results.RepeatedSites.Balance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

noncomputable section

namespace TruthMines.Results.RepeatedSites

open Finset
open scoped BigOperators Classical

variable {I J : Type} [Fintype I] [Fintype J]

private theorem group_sum (g : I → J) (z : I → ℝ) (B : J → ℝ) :
    (∑ j, B j * balance g z j) = ∑ i, B (g i) * z i := by
  rw [← sum_fiberwise univ g (fun i => B (g i) * z i)]
  refine sum_congr rfl fun j _ => ?_
  rw [balance, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [(mem_filter.mp hi).2]

omit [Fintype J] in
private theorem baseline (g : I → J) (μ : ℝ) (b : J → ℝ)
    (hb : ∀ j, b j ∈ Set.Icc 0 1) :
    min (∑ _ : I, μ) (Fintype.card I / 2 : ℝ) ≤
      ∑ i, (μ + b (g i) * (1 / 2 - μ)) := by
  rcases le_total μ (1 / 2) with hm | hm
  · refine (min_le_left _ _).trans (sum_le_sum fun i _ => ?_)
    exact le_add_of_nonneg_right (mul_nonneg (hb _).1 (sub_nonneg.mpr hm))
  · refine (min_le_right _ _).trans ?_
    rw [show (Fintype.card I / 2 : ℝ) = ∑ _ : I, (1 / 2 : ℝ) by
      rw [sum_const, card_univ, nsmul_eq_mul]; ring]
    refine sum_le_sum fun i _ => ?_
    nlinarith [(hb (g i)).2]

/-- Demean the loads and also subtract the centre flag. The second
subtraction is exact regardless of how the centre was chosen. -/
theorem surplus_le (g : I → J) (x z : I → ℝ) (μ a : ℝ) (b : J → ℝ) (c : ℝ)
    (hx : ∀ i, x i = μ + z i) (hz : ∑ i, z i = 0)
    (hb : ∀ j, b j ∈ Set.Icc 0 1) :
    surplus g x a b c ≤
      ∑ j, ((b j - c) * balance g z j - a / 2 * |b j - c|) := by
  rw [surplus, sum_sub_distrib, ← mul_sum, group_sum]
  have h : (∑ i, x i) = ∑ _ : I, μ := by simp_rw [hx, sum_add_distrib, hz, add_zero]
  rw [h]
  have he : (∑ i, (x i + b (g i) * (1 / 2 - x i))) + (∑ i, (b (g i) - c) * z i) =
      ∑ i, (μ + b (g i) * (1 / 2 - μ)) := by
    calc
      _ = ∑ i, ((μ + b (g i) * (1 / 2 - μ)) + (1 - c) * z i) := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun i _ => by rw [hx]; ring
      _ = _ := by rw [sum_add_distrib, ← mul_sum, hz, mul_zero, add_zero]
  linarith [baseline g μ b hb]

private theorem one_charge (a v u : ℝ) (ha : 0 < a) (hu : |u| ≤ 1) :
    u * v - a / 2 * |u| ≤ v ^ 2 * (1 / (2 * a)) ∧
    u * v - a / 2 * |u| ≤ |v| := by
  constructor
  · have h : u ^ 2 ≤ |u| := by nlinarith [sq_abs u, abs_nonneg u]
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg a), sq_nonneg (v - a * u)]
  · refine (sub_le_self _ (by positivity)).trans ((le_abs_self _).trans ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg v) hu

theorem adaptive_bound : Claim.adaptive := by
  intro I J _ _ _ g x a b c hx ha hb hc
  obtain ⟨μ, z, hμ, hz, hz2⟩ := center x hx
  have h (π : Equiv.Perm I) :
      surplus g (x ∘ π) a (b π) (c π) ≤
        (∑ j, balance g (z ∘ π) j ^ 2) * (1 / (2 * a)) ∧
      surplus g (x ∘ π) a (b π) (c π) ≤ ∑ j, |balance g (z ∘ π) j| := by
    have hp : (∑ i, (z ∘ π) i) = 0 := (Equiv.sum_comp π z).trans hz
    have hh := surplus_le g (x ∘ π) (z ∘ π) μ a (b π) (c π) (fun i => hμ (π i)) hp (hb π)
    have ht (j : J) := one_charge a (balance g (z ∘ π) j) (b π j - c π) ha (by
      rw [abs_le]; constructor <;> linarith [(hb π j).1, (hb π j).2, (hc π).1, (hc π).2])
    rw [sum_mul]
    exact ⟨hh.trans (sum_le_sum fun j _ => (ht j).1), hh.trans (sum_le_sum fun j _ => (ht j).2)⟩
  apply le_min
  · refine (mean_le fun π => (h π).1).trans ?_
    rw [← expect_mul]
    refine (mul_le_mul_of_nonneg_right ((variance g z hz).trans hz2) (by positivity :
      0 ≤ 1 / (2 * a))).trans_eq ?_
    ring
  exact (mean_le fun π => (h π).2).trans (first_moment g z hz hz2)

end TruthMines.Results.RepeatedSites
