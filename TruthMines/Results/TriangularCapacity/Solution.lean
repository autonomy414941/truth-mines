module

public import TruthMines.Results.TriangularCapacity.Statement
import TruthMines.Results.TriangularCapacity.Capacity

/-!
# Proof of the inverse-linear additive error for the Shannon capacity of triangular graphs
-/

noncomputable section

open Finset SimpleGraph
open scoped Classical
open TruthMines.Core.Combinatorics

namespace TruthMines.Results.TriangularCapacity

/-- Uniform two-sided estimate for the strong-power Shannon capacity of
the line graph of the complete graph on n vertices. -/
public theorem triangular_capacity : Claim.triangular_capacity := by
  intro n
  obtain ⟨r,h,e⟩ := rate_lower n
  refine ⟨e.trans (code_le_capacity h), ?_⟩
  unfold shannonCapacity
  refine ciSup_le ?_
  rintro ⟨k,hk⟩
  change ((strongPower (triangular n) k).indepNum : ℝ) ^ (1 / (k : ℝ)) ≤ _
  apply le_of_pow_le_pow_left₀ hk.ne' (by positivity)
  rw [one_div, Real.rpow_inv_natCast_pow (by positivity) hk.ne', div_pow,
    le_div_iff₀ (by positivity)]
  exact_mod_cast volume n k

end TruthMines.Results.TriangularCapacity
