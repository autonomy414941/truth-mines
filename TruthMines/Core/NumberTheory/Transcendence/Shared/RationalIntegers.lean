module

public import Mathlib.Analysis.Normed.Group.Rat
public import Mathlib.Analysis.Normed.Group.Int
public import Mathlib.Data.Fintype.Order
public import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Rational integer coordinates and finite denominator clearing
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.Transcendence.Shared.RationalIntegers

open Finset

/-- The subring of rational integers inside `ℚ`. -/
def integers : Subring ℚ := (Int.castRingHom ℚ).range

lemma integers_iff {a : ℚ} : a ∈ integers ↔ ∃ z : ℤ, (z : ℚ) = a := RingHom.mem_range

lemma clear_den {ι : Type} [Fintype ι] (a : ι → ℚ) :
    ∃ d : ℕ, 0 < d ∧ ∀ i, (d : ℚ) * a i ∈ integers := by
  refine ⟨∏ i, (a i).den, prod_pos (fun i _ => (a i).den_pos), fun i => ?_⟩
  obtain ⟨m, hm⟩ := dvd_prod_of_mem (fun j => (a j).den) (mem_univ i)
  rw [hm, Nat.cast_mul, mul_comm, ← mul_assoc, mul_comm (a i), Rat.den_mul_eq_num]
  exact integers.mul_mem (intCast_mem integers _) (natCast_mem integers _)

lemma integer_small {a : ℚ} (ha : a ∈ integers) (h : ‖a‖ < 1) : a = 0 := by
  obtain ⟨z, rfl⟩ := integers_iff.mp ha
  rw [Int.norm_cast_rat, Int.norm_eq_abs] at h
  have hz : z = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast h)
  simp [hz]

end TruthMines.Core.NumberTheory.Transcendence.Shared.RationalIntegers
