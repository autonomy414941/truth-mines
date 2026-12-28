module

public import TruthMines.Results.EarIntersectingTriangulations.Statement
import TruthMines.Results.EarIntersectingTriangulations.Main

/-!
# Proofs for Exact Ear-Intersecting Triangulations
-/

set_option autoImplicit false

namespace TruthMines.Results.EarIntersectingTriangulations

public theorem kalaiMeagherEarIntersectingConjecture_proved :
    Claim.kalaiMeagherEarIntersectingConjecture_proved :=
  fun _ hsides _ hInter => kalai_meagher_ear_intersecting_theorem hsides hInter

end TruthMines.Results.EarIntersectingTriangulations
