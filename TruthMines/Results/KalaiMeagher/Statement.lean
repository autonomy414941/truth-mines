module

public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import TruthMines.Results.EarIntersectingTriangulations.Statement

/-!
# Statements for the Full Kalai–Meagher Conjecture

Declares `Family`, `Intersecting`, `IsEar`, `IsEarStar`, and the settled claim
`Claim.kalaiMeagherConjecture_proved` over `TruthMines.Results.EarIntersectingTriangulations.Statement`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.KalaiMeagher

open TruthMines.Results.EarIntersectingTriangulations

abbrev Family (n : ℕ) := Finset (Triangulation n)

/-- The usual distinct-pair condition, including for the final theorem. -/
def Intersecting {n : ℕ} (F : Family n) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ≠ B → ∃ d : Chord n, d ∈ A.val ∧ d ∈ B.val

/-- A chord of a convex `sides`-gon is an *ear* (cuts off a single apex vertex) if its endpoints
lie at cyclic distance `2`: either `chord.hi = chord.lo + 2` or `chord.lo + sides = chord.hi + 2`. -/
def IsEar {sides : ℕ} (chord : Chord sides) : Prop :=
  chord.hi.val = chord.lo.val + 2 ∨ chord.lo.val + sides = chord.hi.val + 2

/-- A family `fam` of triangulations of a convex `sides`-gon is the *full ear-star* of a chord
`ear` if `fam` consists of exactly every triangulation containing `ear`. -/
def IsEarStar {sides : ℕ} (ear : Chord sides) (fam : Finset (Triangulation sides)) : Prop :=
  ∀ tri : Triangulation sides, tri ∈ fam ↔ ear ∈ tri.val

/-- **Kalai–Meagher Conjecture** (Kalai 2012; Meagher; Leader & Tan, *Some results on
intersecting families of triangulations*, `arXiv:2610.39116v1`): for every convex `n`-gon
(`n ≥ 4`) and every intersecting family `F` of triangulations (any two distinct triangulations
in `F` share at least one internal diagonal), `F.card ≤ catalan (n - 3)`, with equality if and
only if `F` is the full star of an ear chord. -/
def KalaiMeagherConjecture : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (F : Finset (Triangulation n)),
    Intersecting F →
      F.card ≤ catalan (n - 3) ∧
        (F.card = catalan (n - 3) ↔ ∃ e : Chord n, IsEar e ∧ IsEarStar e F)

/-- Claim asserting `KalaiMeagherConjecture`. -/
def Claim.kalaiMeagherConjecture_proved : Prop :=
  KalaiMeagherConjecture

end TruthMines.Results.KalaiMeagher
