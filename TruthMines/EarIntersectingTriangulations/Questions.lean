import TruthMines.Frontier
import TruthMines.EarIntersectingTriangulations.Main

/-!
# Named Questions and Frontier for Ear-Intersecting Triangulations

This module registers the complete formal proof of the **Exact Ear-Intersecting Kalai–Meagher
Conjecture** (resolving the primary open problem of Imre Leader and Ta Sheng Tan, *Some results on
intersecting families of triangulations*, `arXiv:2610.39116v1`, tightening their Theorem 3 finite
upper bound `T_{n-1} + T_{n-3}` to the exact bound `T_{n-1}` with full star uniqueness for every
convex `sides`-gon with `sides ≥ 4`).

## Settled
* `KalaiMeagherEarIntersectingConjecture` (**proved**): proved unconditionally for every
  `sides ≥ 4` by `kalaiMeagherEarIntersectingConjecture_proved`, establishing both
  `fam.card ≤ polyTriangCount (sides - 1)` and `fam.card = polyTriangCount (sides - 1) ↔
  ∃ ear ∈ allEars sides hsides, fam = earStar sides ear`.
-/

set_option autoImplicit false

namespace TruthMines.EarIntersectingTriangulations

/-- **Exact Ear-Intersecting Kalai–Meagher Conjecture** (resolving the main open problem of
Leader & Tan, `arXiv:2610.39116v1`): for every convex `sides`-gon (`sides ≥ 4`) and every
ear-intersecting family `fam` of triangulations, `fam.card ≤ polyTriangCount (sides - 1)`, with
equality if and only if `fam` is a full ear-star `earStar sides ear` for some ear chord
`ear ∈ allEars sides hsides`. -/
@[open_question, search_keys "2610.39116" "Kalai" "Meagher" "Leader" "Tan" "triangulations" "ear-intersecting" "Erdos-Ko-Rado"]
def KalaiMeagherEarIntersectingConjecture : Prop :=
  ∀ (sides : ℕ) (hsides : 4 ≤ sides) (fam : Finset (Triangulation sides)),
    IsEarIntersecting hsides fam →
      fam.card ≤ polyTriangCount (sides - 1) ∧
        (fam.card = polyTriangCount (sides - 1) ↔
          ∃ ear ∈ allEars sides hsides, fam = earStar sides ear)

/-- Unconditional formal proof of `KalaiMeagherEarIntersectingConjecture`. -/
theorem kalaiMeagherEarIntersectingConjecture_proved :
    KalaiMeagherEarIntersectingConjecture :=
  fun _ hsides _ hInter => kalai_meagher_ear_intersecting_theorem hsides hInter

end TruthMines.EarIntersectingTriangulations
