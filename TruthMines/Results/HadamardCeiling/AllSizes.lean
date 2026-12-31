module

public import TruthMines.Results.HadamardCeiling.Windows
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace TruthMines.Results.HadamardCeiling

open Finset
open scoped BigOperators Classical

/-!
Close the induction with one absolute constant. Each length-1
diagram can be an arbitrary finite cycle. This only affects the
initial constant, not the recursive loss.
-/

namespace Length

private theorem cap_mono {i j : ℕ} (h : i ≤ j) : cap i ≤ cap j := by
  unfold cap
  exact Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) h) 64

private theorem fits_small {M : ℝ} (hM : 1 ≤ M) {i k : ℕ} (hk : 1 ≤ k)
    (hm : 2*(2:ℝ)^k ≤ M) : Fits M i k := by
  have hx : 1 ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
  have h1 := hm.trans (allowance_ge hM i)
  have h2 : 1 ≤ Real.sqrt k := Real.one_le_sqrt.mpr (by exact_mod_cast hk)
  exact ⟨1,_,Nat.one_pos, Nat.one_le_pow _ _ (by positivity), by linarith [hx], single_cycle k,
    by simpa using mul_le_mul h1 h2 (by norm_num) (by linarith)⟩

private theorem fits_all {M : ℝ} (hM : 1 ≤ M) (hb : 2*(2:ℝ)^(cap 8) ≤ M)
    (i : ℕ) : ∀ k, 1 ≤ k → k ≤ cap i → Fits M i k := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro k hk hk'
    by_cases hi : i ≤ 8
    · apply fits_small hM hk
      exact (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℝ)) (hk'.trans (cap_mono hi)))
        (by norm_num : (0:ℝ) ≤ 2)).trans hb
    by_cases h : k ≤ cap (i-1)
    · obtain ⟨s,C,hs,ht,hC,hc,he⟩ := ih (i-1) (by omega) k hk h
      refine ⟨s,C,hs,ht.trans ?_,hC,hc,he.trans ?_⟩
      · exact Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) (by omega)) 3
      exact mul_le_mul_of_nonneg_right (allowance_le hM (by omega)) (Real.sqrt_nonneg _)
    exact fits_next hM (by omega) (lt_of_not_ge h) hk' ih

/-- Uniform first-power cost over every label length. -/
theorem diagrams :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ k : ℕ, 1 ≤ k →
      ∃ s : ℕ, ∃ C : ℝ, 0 < s ∧ 1 ≤ C ∧ Diagram k s C ∧ C*s ≤ M * Real.sqrt k := by
  obtain ⟨M,hM,hb⟩ : ∃ M : ℝ, 1 ≤ M ∧ 2*(2:ℝ)^(cap 8) ≤ M :=
    ⟨max 1 _, le_max_left _ _, le_max_right _ _⟩
  refine ⟨2*M, by linarith, fun k hk => ?_⟩
  have h : k ≤ cap k := (Nat.lt_two_pow_self (n := k)).le.trans
    (by unfold cap; exact Nat.le_self_pow (by decide) _)
  obtain ⟨s,C,hs,_,hC,hc,he⟩ := fits_all hM hb k k hk h
  exact ⟨s,C,hs,hC,hc,he.trans (mul_le_mul_of_nonneg_right (allowance_hi hM k)
    (Real.sqrt_nonneg _))⟩

end Length
end TruthMines.Results.HadamardCeiling
