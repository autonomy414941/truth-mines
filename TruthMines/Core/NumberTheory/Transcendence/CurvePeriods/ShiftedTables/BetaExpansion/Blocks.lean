module

public import Mathlib.NumberTheory.NumberField.Basic
public import TruthMines.Core.NumberTheory.Arith.AlgHeight.Operations
public import TruthMines.Core.Combinatorics.Words.RauzyMarking
public import TruthMines.Core.Combinatorics.Words.FiniteAlphabet
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Evaluating a block in an algebraic base

The integer alphabet is just used for the word combinatorics. Its
letters can be assigned arbitrary values in the number field.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.BetaExpansion

open Core.NumberTheory Arith Core.Combinatorics.Words Finset
open scoped Classical

variable {K : Type} [Field K] (α : K) (f : ℤ → K) (d : ℕ → ℤ)

/-- Value of the length-`m` block starting at `i`, with leading weight one. -/
def chunk (i m : ℕ) := ∑ k ∈ range m, α ^ k * f (d (i + k))

@[simp] theorem chunk_zero (i : ℕ) : chunk α f d i 0 = 0 := by simp [chunk]

theorem chunk_add (i s t : ℕ) :
    chunk α f d i (s+t) = chunk α f d i s + α ^ s * chunk α f d (i+s) t := by
  simp only [chunk, sum_range_add, mul_sum, pow_add, mul_assoc, add_assoc]

theorem chunk_succ (i m : ℕ) :
    chunk α f d i (m+1) = f (d i) + α * chunk α f d (i+1) m := by
  rw [add_comm m, chunk_add, pow_one]
  simp [chunk]

variable {d} {i j m : ℕ}

theorem chunk_eq (h : block d m i = block d m j) : chunk α f d i m = chunk α f d j m := by
  refine sum_congr rfl fun k hk => ?_
  have h' : d (i+k) = d (j+k) := congrFun h ⟨k, mem_range.mp hk⟩
  rw [h']

variable [NumberField K]

/-- A uniform height estimate for words with a common bound on letter heights. -/
theorem chunk_height_of_bound {B : ℝ} (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ Real.log 2 ≤ C ∧ height α ≤ C ∧
      ∀ {d : ℕ → ℤ}, (∀ i, height (f (d i)) ≤ B) →
        ∀ i m, height (chunk α f d i m) ≤ C * m := by
  have hl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have ha := height_nonneg α
  let C := Real.log 2 + B + height α
  refine ⟨C, by unfold C; positivity, by unfold C; linarith, by unfold C; linarith, ?_⟩
  intro d h i m
  induction m generalizing i with
  | zero => simp
  | succ m ih =>
    rw [chunk_succ, Nat.cast_succ, mul_add, mul_one]
    apply (height_add_le ..).trans
    have hc : C = Real.log 2 + B + height α := rfl
    linarith only [h i, hc, height_mul_le α (chunk α f d (i+1) m), ih (i+1)]

/-- A common height estimate for the blocks and the powers. -/
theorem chunk_height (hd : (Set.range d).Finite) :
    ∃ C : ℝ, 0 ≤ C ∧ Real.log 2 ≤ C ∧ height α ≤ C ∧
      ∀ i m, height (chunk α f d i m) ≤ C * m := by
  obtain ⟨B,hB,h⟩ := letter_bound hd (fun a => height (f a))
  obtain ⟨C,hC,h₂,ha,hc⟩ := chunk_height_of_bound α f hB
  exact ⟨C,hC,h₂,ha,hc h⟩

end TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.BetaExpansion
