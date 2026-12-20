module

public import TruthMines.FiveTermProgressions.Lift
public import TruthMines.SixTermProgressions.Asymptotic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Five-term progression-free sets

A lower bound toward [Erdős problem 142](https://www.erdosproblems.com/142).
-/

@[expose] public section

open Filter Finset

namespace TruthMines.FiveTermProgressions

open SixTermProgressions

def top : ℤ := 300000^27 * (18432000^2)^4 * 2^16
def bottom : ℤ := 199997^27 * letters^4
def loss (n : ℕ) : ℤ := 2 * fee (27*n) * cost (4*n)

private theorem loss_pos (n : ℕ) : 0 < loss n := by
  exact mul_pos (mul_pos (by decide) (fee_pos _)) (cost_pos _)

private theorem price_check : top^44 ≤ 2^2095 * bottom^44 := by decide +kernel

theorem finite_five {N : ℕ} (hN : 0 < N) (n : ℕ) (hn : (N : ℤ) ≤ 2^(864*n^3)) :
    ∃ S : Finset ℕ, S ⊆ Icc 1 N ∧
      (∀ a r : ℕ, (∀ i : ℕ, i < 5 → a + i * r ∈ S) → r = 0) ∧
      bottom^n * N ≤ top^n * loss n * #S := by
  exact finite_of_stage (m := 0) (K := 18432000) (L := letters) (by decide) (by decide)
    cost_pos quadratic_stage hN n hn

private theorem loss_bound (n : ℕ) (hn : 1 ≤ n) :
    (loss n : ℝ) ≤ (loss 1 : ℝ) * (n : ℝ)^7 := by
  have hn' : 1 ≤ (n : ℤ) := by omega
  have mono (k : ℕ) (hk : k ≤ 7) : (n : ℤ)^k ≤ (n : ℤ)^7 := pow_le_pow_right₀ hn' hk
  have h : loss n ≤ loss 1 * (n : ℤ)^7 := by
    unfold loss fee cost colors precision
    push_cast
    linarith only [mono 0 (by decide), mono 1 (by decide), mono 2 (by decide),
      mono 3 (by decide), mono 4 (by decide), mono 5 (by decide), mono 6 (by decide)]
  exact_mod_cast h

private theorem rounded : ∀ᶠ N : ℕ in atTop,
    ((2095/44 : ℝ)+1/1000)*(size N : ℝ) ≤ (9999/2000 : ℝ) * root N := by
  filter_upwards [root_limit.eventually (eventually_ge_atTop 1000000)] with N hN
  have h := Nat.floor_le (show 0 ≤ root N / (2381/250 : ℝ) by linarith)
  unfold size
  push_cast
  linarith

/-- A binary loss coefficient below five at length five. -/
theorem five_term_lower :
    ∀ᶠ N : ℕ in atTop, ∃ A : Finset ℕ, A ⊆ Icc 1 N ∧
      (∀ a r : ℕ, (∀ i : ℕ, i < 5 → a + i * r ∈ A) → r = 0) ∧
      (N : ℝ) ≤ (A.card : ℝ) *
        (2 : ℝ) ^ ((9999 / 2000 : ℝ) * (Real.logb 2 N) ^ (1 / 3 : ℝ)) := by
  have hc := cost_of_price (by decide) (by decide +kernel) (by decide +kernel)
    loss_pos loss_bound price_check
  filter_upwards [eventually_gt_atTop 0, size_limit.eventually hc, rounded] with N hN hcost hexp
  obtain ⟨A,hA,hfree,hl⟩ := finite_five hN (size N) (size_upper hN)
  refine ⟨A,hA,hfree,?_⟩
  have hd : 0 < (bottom : ℝ) := by
    exact_mod_cast (show 0 < bottom by decide +kernel)
  have he := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
  have h : (bottom : ℝ)^(size N) * N ≤
      (top : ℝ)^(size N) * (loss (size N) : ℝ) * #A := by exact_mod_cast hl
  apply le_of_mul_le_mul_left _ (show 0 < (bottom : ℝ)^(size N) by positivity)
  have hc := hcost.trans (mul_le_mul_of_nonneg_left he (by positivity))
  apply (h.trans (mul_le_mul_of_nonneg_right hc (by positivity))).trans_eq
  unfold root
  ring

end TruthMines.FiveTermProgressions
