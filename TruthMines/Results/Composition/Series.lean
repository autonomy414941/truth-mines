module

public import TruthMines.Results.Composition.Logs

/-!
# Two finite series estimates with geometric tails
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.Composition

open Finset Function Real
open scoped Classical

open EvenSums TruthMines.Core.InformationTheory.SubsetSum

theorem tail_bound (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) {k n : ℕ} (hn : k ≤ n)
    {r : ℝ} (hr : r < 1) (he : ∀ i, k ≤ i → f (i+1) ≤ r*f i) :
    ∑ i ∈ range n, f i ≤ (∑ i ∈ range k, f i) + f k / (1-r) := by
  have hp := sub_pos.mpr hr
  refine (le_add_of_nonneg_right (div_nonneg (hf n) hp.le)).trans ?_
  induction n, hn using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    rw [sum_range_succ,add_assoc]
    refine le_trans (add_le_add_right ?_ _) ih
    rw [← le_sub_iff_add_le,← sub_div,le_div_iff₀ hp]
    linarith [he m hm]

def theta (i : ℕ) := (7/9:ℝ)^(i^2)

theorem theta_bound (n : ℕ) (hn : 3 ≤ n) :
    (9/7:ℝ)^2 * (2*(∑ i ∈ range n, theta i)-1) ≤ 5851/1000 := by
  have he (i : ℕ) (hi : 3 ≤ i) : theta (i+1) ≤ (7/9:ℝ)^7 * theta i := by
    unfold theta
    rw [← pow_add]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by nlinarith)
  have hh := tail_bound theta (fun i ↦ by unfold theta; positivity) hn
    (by norm_num : (7/9:ℝ)^7 < 1) he
  norm_num [sum_range_succ,theta] at hh
  unfold theta
  linarith

def term (i : ℕ) := (5:ℝ)^i / (i.factorial:ℝ)^2

theorem term_bound (n : ℕ) (hn : 6 ≤ n) : ∑ i ∈ range n, term i ≤ 171/10 := by
  have he (i : ℕ) (hi : 6 ≤ i) : term (i+1) ≤ (5/49:ℝ)*term i := by
    have hc : (6:ℝ) ≤ i := by exact_mod_cast hi
    have hp : (0:ℝ) < i.factorial := Nat.cast_pos.mpr (Nat.factorial_pos i)
    unfold term
    rw [pow_succ,Nat.factorial_succ]
    push_cast
    field_simp
    nlinarith
  refine (tail_bound term (fun i ↦ by unfold term; positivity) hn
    (by norm_num : (5/49:ℝ)<1) he).trans ?_
  norm_num [sum_range_succ,term,Nat.factorial]

end TruthMines.Results.Composition
