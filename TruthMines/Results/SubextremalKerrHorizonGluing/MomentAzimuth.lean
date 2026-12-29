module

public import TruthMines.Results.SubextremalKerrHorizonGluing.MomentMixed

/-!
# The azimuthal component of the second resonance
-/

@[expose] public section
noncomputable section
namespace TruthMines.SubextremalKerrHorizonGluing.Expansion
open Substitution Latitude


namespace Kerr
open Scalar

private def azimuthDifference :=
  (-4*secondScale*inv33) * reducedP phiPhi - (positive.fourth + negative.fourth)

private lemma azimuthColumn0 : azimuthDifference.checkUpTo 0 4 = true := by
  apply check_column_four <;> decide +kernel

private lemma azimuthColumn1 : azimuthDifference.checkUpTo 1 4 = true := by
  apply check_column_four <;> decide +kernel

private lemma azimuthColumn2 : azimuthDifference.checkUpTo 2 4 = true := by
  apply check_column_four <;> decide +kernel

lemma phi_projection :
    Same ((-4*secondScale*inv33) * reducedP phiPhi) (positive.fourth + negative.fourth) := by
  apply same_of_columns 4
  · decide +kernel
  · exact azimuthColumn0
  · exact azimuthColumn1
  · exact azimuthColumn2


end Kerr

end TruthMines.SubextremalKerrHorizonGluing.Expansion
