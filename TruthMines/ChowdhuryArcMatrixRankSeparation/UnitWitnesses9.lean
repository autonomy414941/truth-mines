module

public import TruthMines.ChowdhuryArcMatrixRankSeparation.Orbits9
public import TruthMines.ChowdhuryArcMatrixRankSeparation.Certificate9

/-!
# A coordinate unit in each of the two projective representatives

Each triple gives a singleton label, a three-set bit mask, and its column's
coefficient in the quadratic field. Their sum is a standard coordinate vector.
-/

@[expose] public section

open TruthMines.ArcMatrix

namespace TruthMines.ChowdhuryArcMatrixRankSeparation

private def fullTerms : List (WitnessTerm K9) := [
  (0, 38, decodeK9 1), (0, 70, decodeK9 7), (0, 134, decodeK9 5), (0, 82, decodeK9 5),
  (0, 146, decodeK9 7), (0, 98, decodeK9 7), (0, 162, decodeK9 5), (0, 44, decodeK9 2),
  (0, 76, decodeK9 5), (0, 140, decodeK9 7), (0, 52, decodeK9 2), (0, 100, decodeK9 6),
  (0, 164, decodeK9 4), (0, 88, decodeK9 7), (0, 152, decodeK9 5), (0, 104, decodeK9 5),
  (0, 168, decodeK9 7), (1, 37, decodeK9 2), (1, 52, decodeK9 1), (1, 100, decodeK9 1),
  (1, 164, decodeK9 1)]

private theorem full_checked : certifiesUnit (orbitFrame (orbitRep 0)) 45 fullTerms = true := by
  decide +kernel

private theorem full_unit : ∃ C : Row 8 4, Pi.single C 1 ∈
    Set.range (chowdhury (orbitFrame (orbitRep 0)) 1).mulVec :=
  ⟨_, certifiesUnit_sound _ 45 (by decide) fullTerms full_checked⟩

private def deficientTerms : List (WitnessTerm K9) := [
  (0, 22, decodeK9 8), (0, 38, decodeK9 4), (0, 82, decodeK9 6), (0, 146, decodeK9 3),
  (0, 98, decodeK9 3), (0, 162, decodeK9 6), (0, 28, decodeK9 4), (0, 44, decodeK9 8),
  (0, 84, decodeK9 7), (0, 148, decodeK9 1), (0, 100, decodeK9 5), (0, 164, decodeK9 2),
  (0, 88, decodeK9 3), (0, 152, decodeK9 6), (0, 104, decodeK9 6), (0, 168, decodeK9 3),
  (1, 21, decodeK9 7), (1, 37, decodeK9 4), (1, 28, decodeK9 5), (1, 44, decodeK9 8),
  (1, 52, decodeK9 2), (1, 84, decodeK9 5), (1, 148, decodeK9 5), (1, 100, decodeK9 8),
  (1, 164, decodeK9 8)]

private theorem deficient_checked : certifiesUnit (orbitFrame (orbitRep 1)) 53 deficientTerms = true := by
  decide +kernel

private theorem deficient_unit : ∃ C : Row 8 4, Pi.single C 1 ∈
    Set.range (chowdhury (orbitFrame (orbitRep 1)) 1).mulVec :=
  ⟨_, certifiesUnit_sound _ 53 (by decide) deficientTerms deficient_checked⟩

theorem orbitRep_has_unit (r : Fin 2) : ∃ C : Row 8 4,
    Pi.single C 1 ∈ Set.range (chowdhury (orbitFrame (orbitRep r)) 1).mulVec := by
  fin_cases r
  · exact full_unit
  · exact deficient_unit

end TruthMines.ChowdhuryArcMatrixRankSeparation
