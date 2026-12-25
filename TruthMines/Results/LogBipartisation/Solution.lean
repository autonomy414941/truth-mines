module

public import TruthMines.Results.LogBipartisation.Statement
import TruthMines.Results.LogBipartisation.Threshold
import TruthMines.Results.LogBipartisation.FourColors

/-!
# Proofs for the Logarithmic Transition from Three Colors to Four
-/

namespace TruthMines.Results.LogBipartisation

public theorem colorable_three.{u} : Claim.colorable_three.{u} :=
  fun h => colorable_three_proof h

public theorem eventually_colorable_three.{u} : Claim.eventually_colorable_three.{u} :=
  fun N h => eventually_colorable_three_proof N h

public theorem logarithmic_threshold.{u} : Claim.logarithmic_threshold.{u} :=
  fun _ =>
    ⟨fun _ => eventually_colorable_three_proof,
      Rings.exampleGraph, Rings.example_four, Rings.example_bound, Rings.example_survives⟩

end TruthMines.Results.LogBipartisation
