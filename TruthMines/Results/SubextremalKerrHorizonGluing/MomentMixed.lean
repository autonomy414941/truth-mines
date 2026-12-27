module

public import TruthMines.Results.SubextremalKerrHorizonGluing.MomentMeridian

/-!
# The mixed component of the second resonance
-/

@[expose] public section
noncomputable section
namespace TruthMines.SubextremalKerrHorizonGluing.Expansion
open Substitution Latitude


namespace Kerr
open Scalar

private def mixedDifference :=
  (2*secondScale*twiceI) * reducedP yPhi - (positive.fourth - negative.fourth)

private lemma mixedColumn0 : mixedDifference.checkUpTo 0 4 = true := by
  apply check_column_four <;> decide +kernel

private lemma mixedColumn1 : mixedDifference.checkUpTo 1 4 = true := by
  apply check_column_four <;> decide +kernel

private lemma mixedColumn2 : mixedDifference.checkUpTo 2 4 = true := by
  apply check_column_four <;> decide +kernel

lemma cross_projection :
    Same ((2*secondScale*twiceI) * reducedP yPhi) (positive.fourth - negative.fourth) := by
  apply same_of_columns 4
  · decide +kernel
  · exact mixedColumn0
  · exact mixedColumn1
  · exact mixedColumn2


end Kerr

end TruthMines.SubextremalKerrHorizonGluing.Expansion
