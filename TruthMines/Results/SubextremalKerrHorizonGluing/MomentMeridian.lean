module

public import TruthMines.Results.SubextremalKerrHorizonGluing.MomentFifth

/-!
# The meridional component of the second resonance
-/

@[expose] public section
noncomputable section
namespace TruthMines.SubextremalKerrHorizonGluing.Expansion
open Substitution Latitude


namespace Kerr
open Scalar

private def meridianDifference :=
  (4*secondScale*inv22) * reducedP yy - (positive.fourth + negative.fourth)

private lemma meridianColumn0 : meridianDifference.checkUpTo 0 4 = true := by
  apply check_column_four <;> decide +kernel

private lemma meridianColumn1 : meridianDifference.checkUpTo 1 4 = true := by
  apply check_column_four <;> decide +kernel

private lemma meridianColumn2 : meridianDifference.checkUpTo 2 4 = true := by
  apply check_column_four <;> decide +kernel

lemma yy_projection :
    Same ((4*secondScale*inv22) * reducedP yy) (positive.fourth + negative.fourth) := by
  apply same_of_columns 4
  · decide +kernel
  · exact meridianColumn0
  · exact meridianColumn1
  · exact meridianColumn2


end Kerr

end TruthMines.SubextremalKerrHorizonGluing.Expansion
