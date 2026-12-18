import TruthMines.KalaiMeagher.Main

/-!
# Named Questions and Frontier for the Full Kalai–Meagher Conjecture

This module registers the complete formal proof of the **Kalai–Meagher Conjecture**
(Kalai 2012; Meagher; Leader & Tan, *Some results on intersecting families of triangulations*,
`arXiv:2610.39116v1`) for intersecting families of triangulations of a convex `n`-gon (`n ≥ 4`),
establishing both the exact upper bound `|F| ≤ catalan (n - 3)` and full ear-star uniqueness
(`|F| = catalan (n - 3)` if and only if `F` is the full star of an ear chord).

## Settled
* `KalaiMeagherConjecture` (**proved**): proved unconditionally for every `n ≥ 4` by
  `kalaiMeagherConjecture_proved`, establishing both `F.card ≤ catalan (n - 3)` and
  `F.card = catalan (n - 3) ↔ ∃ e : Chord n, IsEar e ∧ IsEarStar e F`.
-/

set_option autoImplicit false

namespace TruthMines.KalaiMeagher

open TruthMines.EarIntersectingTriangulations

/-- **Kalai–Meagher Conjecture** (Kalai 2012; Meagher; Leader & Tan, `arXiv:2610.39116v1`):
for every convex `n`-gon (`n ≥ 4`) and every intersecting family `F` of triangulations
(any two distinct triangulations in `F` share at least one internal diagonal),
`F.card ≤ catalan (n - 3)`, with equality if and only if `F` is the full star of an ear chord. -/
def KalaiMeagherConjecture : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (F : Finset (Triangulation n)),
    Intersecting F →
      F.card ≤ catalan (n - 3) ∧
        (F.card = catalan (n - 3) ↔ ∃ e : Chord n, IsEar e ∧ IsEarStar e F)

/-- Unconditional formal proof of `KalaiMeagherConjecture`. -/
theorem kalaiMeagherConjecture_proved : KalaiMeagherConjecture :=
  fun _ hn _ hF => ⟨intersecting_card_le hn hF, intersecting_card_eq_iff hn hF⟩

end TruthMines.KalaiMeagher
