module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Statement: Kuperberg's 1983 Quadrilateral Conjecture (`141 / 100` Upper Bound)

Chakerian and Lange (1971) proved that every planar convex body is contained in a quadrilateral of
area at most `√2` times its area. W. Kuperberg (1983) proved strict inequality below `√2` without
an explicit constant and conjectured the sharp constant `3 / √5 ≈ 1.34164`, attained by regular
pentagons. Fodor and Grundbacher (*Discrete Mathematics* 349(7), 115087, 2026; `arXiv:2506.05185`)
proved the first explicit bound below `√2`, `(1 - 2.6 × 10⁻⁷) √2 ≈ 1.41421319`.

This module states the proved explicit upper bound `141 / 100 = 1.41`, the strict improvement
over Fodor and Grundbacher's constant, and Kuperberg's open `3 / √5` conjecture.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.KuperbergQuadrilateral

open MeasureTheory

/-- Every planar convex body `K ⊆ ℝ²` admits a circumscribed quadrilateral of area at most
`c · volume K`. -/
def CircumscribedQuadRatio (c : ℝ) : Prop :=
  ∀ K : Set (EuclideanSpace ℝ (Fin 2)),
    Convex ℝ K → IsCompact K → (interior K).Nonempty →
    ∃ v₁ v₂ v₃ v₄ : EuclideanSpace ℝ (Fin 2),
      K ⊆ convexHull ℝ ({v₁, v₂, v₃, v₄} : Set (EuclideanSpace ℝ (Fin 2))) ∧
      volume (convexHull ℝ ({v₁, v₂, v₃, v₄} : Set (EuclideanSpace ℝ (Fin 2)))) ≤
        ENNReal.ofReal c * volume K

/-- **Explicit `141 / 100` Upper Bound on Kuperberg's Quadrilateral Problem (`1.41`)**:
Every planar convex body `K ⊆ EuclideanSpace ℝ (Fin 2)` is contained in a quadrilateral of area at
most `141 / 100` times `volume K`. -/
def KuperbergQuadrilateral141Div100 : Prop :=
  CircumscribedQuadRatio (141 / 100)

/-- **Strict Improvement on Fodor–Grundbacher (2026)**:
Does there exist an explicit constant `c < (1 - 2.6 × 10⁻⁷) √2` such that every planar convex body
admits a circumscribed quadrilateral of area at most `c · volume K`? -/
def KuperbergQuadrilateralBeatsFodorGrundbacher : Prop :=
  ∃ c : ℝ, c < (1 - 26 / 10 ^ 8) * Real.sqrt 2 ∧ CircumscribedQuadRatio c

/-- **Kuperberg's 1983 Quadrilateral Conjecture (`3 / √5 ≈ 1.34164`)**:
Does every planar convex body `K ⊆ ℝ²` admit a circumscribed quadrilateral of area at most
`(3 / √5) · volume K` (attained by regular pentagons)? -/
def KuperbergQuadrilateralConjecture : Prop :=
  CircumscribedQuadRatio (3 / Real.sqrt 5)

end TruthMines.KuperbergQuadrilateral

namespace TruthMines.Results.KuperbergQuadrilateral.Claim

open MeasureTheory

/-- Every planar convex body `K ⊆ EuclideanSpace ℝ (Fin 2)` is contained in a circumscribed
quadrilateral of area at most `(141 / 100) * volume K`. -/
def kuperberg_quadrilateral_bound : Prop :=
  ∀ (K : Set (EuclideanSpace ℝ (Fin 2)))
    (_hconv : Convex ℝ K) (_hcomp : IsCompact K) (_hint : (interior K).Nonempty),
    ∃ v₁ v₂ v₃ v₄ : EuclideanSpace ℝ (Fin 2),
      K ⊆ convexHull ℝ ({v₁, v₂, v₃, v₄} : Set (EuclideanSpace ℝ (Fin 2))) ∧
      volume (convexHull ℝ ({v₁, v₂, v₃, v₄} : Set (EuclideanSpace ℝ (Fin 2)))) ≤
        ENNReal.ofReal (141 / 100) * volume K

/-- Existential strict improvement over Fodor and Grundbacher's 2026 explicit upper bound
`(1 - 2.6 × 10⁻⁷) √2`. -/
def kuperberg_quadrilateral_beats_fodor_grundbacher : Prop :=
  ∃ c : ℝ, c < (1 - 26 / 10 ^ 8) * Real.sqrt 2 ∧
    ∀ K : Set (EuclideanSpace ℝ (Fin 2)),
      Convex ℝ K → IsCompact K → (interior K).Nonempty →
      ∃ v₁ v₂ v₃ v₄ : EuclideanSpace ℝ (Fin 2),
        K ⊆ convexHull ℝ ({v₁, v₂, v₃, v₄} : Set (EuclideanSpace ℝ (Fin 2))) ∧
        volume (convexHull ℝ ({v₁, v₂, v₃, v₄} : Set (EuclideanSpace ℝ (Fin 2)))) ≤
          ENNReal.ofReal c * volume K

end TruthMines.Results.KuperbergQuadrilateral.Claim
