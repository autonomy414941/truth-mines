/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Effective pentagonal projection-area obstruction

June Huh's *Volume polynomials* (arXiv:2601.13249v4, §1.2, Conjecture 1.7)
asks whether the four-coordinate spectral conditions suffice for realization of the
ten two-coordinate projection areas in five dimensions. The qualitative negative
answer is known by Folkerts, *Projection area matrices of rank at most three*,
Corollary 5.3. The quantitative assertion here gives the explicit universal
upper bound 13/5 for the smallest cyclic ratio, strictly below the golden ratio
squared. Its proof uses actual nonempty compact convex sets and Lebesgue area.
-/

namespace TruthMines.Results.HuhProjectionAreaPentagon

@[expose] public section

/-- A convex body in `ℝ⁵`, formalized as a nonempty compact convex subset of `Fin 5 → ℝ`
(R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, §1.1; `arXiv:2505.08881v2`). -/
def IsConvexBody5 (A : Set (Fin 5 → ℝ)) : Prop :=
  A.Nonempty ∧ IsCompact A ∧ Convex ℝ A

/-- The 2-dimensional coordinate projection `φ_{ij} : ℝ⁵ → ℝ²`, `x ↦ (xᵢ, xⱼ)`. -/
def coordProj2 (i j : Fin 5) (x : Fin 5 → ℝ) : ℝ × ℝ :=
  (x i, x j)

/-- The 2-dimensional Lebesgue area `area(φ_{ij}(A))` of the projection of `A ⊆ ℝ⁵` onto
coordinates `(i, j)`. -/
noncomputable def projArea2 (A : Set (Fin 5 → ℝ)) (i j : Fin 5) : ℝ :=
  (MeasureTheory.volume (coordProj2 i j '' A)).toReal

/-- Universal pentagonal projection-area obstruction in `ℝ⁵`: for every convex body `A ⊆ ℝ⁵`
with strictly positive 2D coordinate projection areas, at least one cyclic pentagonal
cross-ratio is bounded above by `13 / 5 < (3 + √5) / 2`. -/
def Claim.pentagonal_projection_area_ratio_bound : Prop :=
  ∀ A : Set (Fin 5 → ℝ), IsConvexBody5 A →
    (∀ i j : Fin 5, i ≠ j → 0 < projArea2 A i j) →
    ∃ i : Fin 5,
      projArea2 A i (i + 1) * projArea2 A (i + 2) (i + 4) ≤
        (13 / 5 : ℝ) * (projArea2 A i (i + 2) * projArea2 A (i + 1) (i + 4))


end

end TruthMines.Results.HuhProjectionAreaPentagon
