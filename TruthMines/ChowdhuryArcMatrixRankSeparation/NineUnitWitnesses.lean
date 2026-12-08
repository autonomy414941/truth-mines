module

public import TruthMines.ChowdhuryArcMatrixRankSeparation.NineOrbits
public import TruthMines.ChowdhuryArcMatrixRankSeparation.NineCertificate

/-!
# A coordinate unit in each of the two projective representatives

Each triple gives a singleton label, a three-set bit mask, and its column's
coefficient in the quadratic field. Their sum is a standard coordinate vector.
-/

@[expose] public section

open TruthMines.ArcMatrix

namespace TruthMines.ChowdhuryArcMatrixRankSeparation

private def fullTerms : List (WitnessTerm K9) := [
  (0, 38, nine 1), (0, 70, nine 7), (0, 134, nine 5), (0, 82, nine 5),
  (0, 146, nine 7), (0, 98, nine 7), (0, 162, nine 5), (0, 44, nine 2),
  (0, 76, nine 5), (0, 140, nine 7), (0, 52, nine 2), (0, 100, nine 6),
  (0, 164, nine 4), (0, 88, nine 7), (0, 152, nine 5), (0, 104, nine 5),
  (0, 168, nine 7), (1, 37, nine 2), (1, 52, nine 1), (1, 100, nine 1),
  (1, 164, nine 1)]

private theorem full_checked : certifiesUnit (orbitFrame (orbitRep 0)) 45 fullTerms = true := by
  decide +kernel

private theorem full_unit : ∃ C : Row 8 4, Pi.single C 1 ∈
    Set.range (chowdhury (orbitFrame (orbitRep 0)) 1).mulVec :=
  ⟨_, certifiesUnit_sound _ 45 (by decide) fullTerms full_checked⟩

private def deficientTerms : List (WitnessTerm K9) := [
  (0, 22, nine 8), (0, 38, nine 4), (0, 82, nine 6), (0, 146, nine 3),
  (0, 98, nine 3), (0, 162, nine 6), (0, 28, nine 4), (0, 44, nine 8),
  (0, 84, nine 7), (0, 148, nine 1), (0, 100, nine 5), (0, 164, nine 2),
  (0, 88, nine 3), (0, 152, nine 6), (0, 104, nine 6), (0, 168, nine 3),
  (1, 21, nine 7), (1, 37, nine 4), (1, 28, nine 5), (1, 44, nine 8),
  (1, 52, nine 2), (1, 84, nine 5), (1, 148, nine 5), (1, 100, nine 8),
  (1, 164, nine 8)]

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
