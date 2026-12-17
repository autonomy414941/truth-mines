module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

@[expose] public noncomputable section

namespace TruthMines.SpinResonance

open Finset

/-- Eliminate a finite interval starting at the far end. The cutoff at 1
gives a globally continuous extension. It is inactive on our barriers. -/
def shift (v : ℕ → ℝ) (E : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => (max 1 (v 0 - E - shift (fun i => v (i+1)) E n))⁻¹

/-- Through coefficient after eliminating the interval. -/
def through (v : ℕ → ℝ) (E : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => shift v E (n+1) * through (fun i => v (i+1)) E n

theorem shift_range (v : ℕ → ℝ) (E : ℝ) (n : ℕ) :
    0 ≤ shift v E n ∧ shift v E n ≤ 1 := by
  cases n with
  | zero => simp [shift]
  | succ n =>
    rw [shift]
    have h : 1 ≤ max 1 (v 0 - E - shift (fun i => v (i+1)) E n) := le_max_left _ _
    exact ⟨inv_nonneg.mpr (by linarith), inv_le_one_of_one_le₀ h⟩

theorem through_pos (v : ℕ → ℝ) (E : ℝ) (n : ℕ) : 0 < through v E n := by
  induction n generalizing v with
  | zero => simp [through]
  | succ n ih =>
    rw [through, shift]
    exact mul_pos (inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _))) (ih _)

theorem shift_continuous {Z : Type*} [TopologicalSpace Z] {v : Z → ℕ → ℝ}
    {E : Z → ℝ} (hv : ∀ i, Continuous fun z => v z i) (hE : Continuous E) (n : ℕ) :
    Continuous fun z => shift (v z) (E z) n := by
  induction n generalizing v with
  | zero => simp [shift, continuous_const]
  | succ n ih =>
    simp only [shift]
    apply Continuous.inv₀
    · exact continuous_const.max (((hv 0).sub hE).sub (ih (v := fun z i => v z (i+1))
        (fun i => hv (i+1))))
    · intro z
      exact ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))

theorem shift_small {v : ℕ → ℝ} {E : ℝ} (hE : E ≤ 2) {n : ℕ}
    (hv : ∀ i < n, 256 ≤ v i) : shift v E n ≤ 1 / 128 := by
  cases n with
  | zero => norm_num [shift]
  | succ n =>
    rw [shift, one_div]
    apply inv_anti₀ (by norm_num : (0 : ℝ) < 128)
    exact le_max_of_le_right (by linarith [(shift_range (fun i => v (i+1)) E n).2, hv 0 (Nat.succ_pos _)])

end TruthMines.SpinResonance
