module
public import TruthMines.Results.JointParityBarrier.Statement
public import TruthMines.Results.JointParityBarrier.Orbit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The two tagged checks have a zero eigenvalue or an exact constant ground energy. -/

open scoped Matrix InnerProductSpace
open Finset

namespace TruthMines.Results.JointParityBarrier
noncomputable section

variable {n : ℕ}

private theorem ideal_cost {s t : Label n} (he : bit s t = 1) (r : Label n) :
    sizeSq (idealVector s t r) = 1 ∧ sourceCost s t (idealVector s t r) = 0 := by
  rw [ideal_two, two_cost, two_size, he, pairCost]
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.star_def,
    Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
  constructor <;> linarith only [root_half]

private theorem ground_lower {s t : Label n} (ho : bit s t = -1) (v : Wire n → ℂ) :
    sourceGap * sizeSq v ≤ sourceCost s t v := by
  rw [paired_size t]
  simp only [sourceCost, mul_sum]
  refine sum_le_sum fun r _ => sum_le_sum fun d _ => ?_
  rw [sign_toggle, ho, neg_one_mul]
  exact pair_lower (sign_cases s r d) _ _

private theorem ground_attained {s t : Label n} (ho : bit s t = -1) :
    ∃ v, 0 < sizeSq v ∧ sourceCost s t v = sourceGap * sizeSq v := by
  refine ⟨twoSites s t s 1 (↑(Real.sqrt 2 - 1)), ?_⟩
  rw [two_size, two_cost, ho]
  simp only [pairCost, norm_one, star_one, one_mul, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, Complex.ofReal_re, sourceGap]
  constructor
  · positivity
  · linarith only [root_sq, congrArg (fun z : ℝ => z * Real.sqrt 2) root_sq]

public theorem source_verified : Claim.source := by
  intro n s t
  refine ⟨?_, ideal_cost, fun ho => ⟨ground_lower ho, ground_attained ho⟩⟩
  intro v
  rw [paired_size t]
  constructor
  · exact sum_nonneg fun r _ => sum_nonneg fun d _ =>
      (pair_bounds (sign_cases s r d) (sign_cases s (toggle t r) d) _ _).1
  · exact sum_le_sum fun r _ => sum_le_sum fun d _ =>
      (pair_bounds (sign_cases s r d) (sign_cases s (toggle t r) d) _ _).2

end
end TruthMines.Results.JointParityBarrier
