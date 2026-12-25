module

public import TruthMines.Results.SevenQuadratics.Statement
import TruthMines.Results.SevenQuadratics.Replacement
import TruthMines.Results.SevenQuadratics.Witness

/-! The seven-variable case of Green's Problem 99(i). See README.md for the argument. -/

open Finset
open scoped Classical

namespace TruthMines.Results.SevenQuadratics

private theorem seven_variables_proof : Claim.seven_variables := by
  intro Q hQ ε hε
  obtain ⟨δ, hδ, hd⟩ := one_cancellation Q hQ (show 0 < ε / 7 by positivity)
  refine ⟨δ / 2, by positivity, ?_⟩
  intro X hx A hA hu n
  have : NeZero X := ⟨hx.ne'⟩
  have he : SingleError Q X A n (ε / 7 * (X : ℝ) ^ 5) :=
    fun _ _ _ hb hi ↦ hd hb (cancels_bal hu hb hi) n
  exact (replace_all hA he).trans (le_of_eq (by ring))

/-- Green's Problem 99(i). Progression discrepancy suffices, uniformly in the level. -/
public theorem seven_variables : Claim.seven_variables :=
  seven_variables_proof

end TruthMines.Results.SevenQuadratics
