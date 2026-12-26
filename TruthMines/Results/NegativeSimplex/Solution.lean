module

public import TruthMines.Results.NegativeSimplex.Statement
import TruthMines.Results.NegativeSimplex.Small

/-!
# Solutions for uniform relative approximation of the negative Standard Simplex Conjecture
-/

open Real

namespace TruthMines.Results.NegativeSimplex

public theorem uniform_lower.{u, v} : Claim.uniform_lower.{u, v} :=
  fun {_ _ _ _ _ _ _ _ _ _ _} h hq {_} ht hu => h.uniform_lower hq ht hu

public theorem uniform_upper.{u} : Claim.uniform_upper.{u} := by
  intro ι _ _ hq t ht hu
  rcases le_total t (radiusSq ι / (Fintype.card ι : ℝ)) with h | h
  · exact (small_upper hq ht hu h).trans (exp_le_exp.mpr (by linarith [sq_nonneg t]))
  · exact (large_upper hq ht hu h).trans (exp_le_exp.mpr (by linarith [sq_nonneg t]))

public theorem negative_simplex.{u, v} : Claim.negative_simplex.{u, v} := by
  intro ι _ _ E _ _ _ _ _ _ A h hq t ht hu
  have hq_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by positivity
  apply le_of_mul_le_mul_left _ hq_pos
  rw [mul_left_comm (Fintype.card ι : ℝ)]
  refine (uniform_upper hq ht hu).trans (le_trans (le_of_eq ?_)
    (mul_le_mul_of_nonneg_left (h.uniform_lower hq ht hu) (exp_pos _).le))
  rw [← exp_add]
  congr 1
  ring

end TruthMines.Results.NegativeSimplex
