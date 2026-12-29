/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Constructions.SumProd

/-
# Rational Polytope Projection Areas in Dimension Four

In *Realizations of homology classes and projection areas* (`arXiv:2505.08881v2`, June 14, 2025,
Section 1, p. 4; see also J. Huh, *Volume polynomials*, `arXiv:2601.13249v4`, Example 1.2, p. 2),
Daoji Huang, June Huh, Mateusz Michałek, Botong Wang, and Shouda Wang proved that the set of
mixed coordinate-projection area vectors `A ∧ B` of pairs of rational polytopes `A, B ⊆ ℝ⁴`
equals `Δ(𝕋₂) ∩ Λ² ℚ⁴` (Theorem 1.5), and conjectured that `Δ(𝕋₂) ∩ Λ² ℚ⁴` is in fact the set of
self-projection area vectors `A ∧ A` of single rational polytopes `A ⊆ ℝ⁴`.

Following `arXiv:2505.08881v2`, Section 1, pp. 2-5:
* A rational polytope in `ℝ⁴` is the convex hull of a nonempty finite set of points in `ℚ⁴`.
* For `1 ≤ i < j ≤ 4`, `π_{ij} : ℝ⁴ → ℝ²` projects onto the coordinate plane orthogonal to `eᵢ`
  and `eⱼ`, ordered as `(p₁₂, p₁₃, p₁₄, p₂₃, p₂₄, p₃₄) ∈ ℝ⁶` corresponding respectively to kept
  coordinate pairs `(2, 3)`, `(1, 3)`, `(1, 2)`, `(0, 3)`, `(0, 2)`, `(0, 1)` in `Fin 4`.
* Area in `ℝ²` is normalized so that the unit square `[0, 1]²` has area `2` (twice Lebesgue
  measure; since `2 ∈ ℚ_{>0}`, rational realizability is invariant under this normalization).
* `Δ(𝕋₂)` consists of entrywise nonnegative sextuples `p` for which `√(p₁₂ p₃₄)`, `√(p₁₃ p₂₄)`,
  and `√(p₁₄ p₂₃)` satisfy the triangle inequalities, and `Δ(𝕋₂)°` consists of strictly positive
  sextuples satisfying the strict triangle inequalities.

This module specifies `Claim.hhmww_rational_polytope_projection_areas`, resolving the conjecture
unconditionally across the entire nondegenerate interior `Δ(𝕋₂)° ∩ Λ² ℚ⁴`, all zero-entry
boundary faces of `Δ(𝕋₂) ∩ Λ² ℚ⁴`, and all isosceles positive-entry boundary rays of
`Δ(𝕋₂) ∩ Λ² ℚ⁴`, and establishing that the topological closure of rational-polytope projection
area vectors contains the full tropical Grassmannian cone `Δ(𝕋₂)`.
-/

namespace TruthMines.Results.RationalPolytopeProjectionAreas

@[expose] public section

/-- Embed a rational point `q ∈ ℚ⁴` into `ℝ⁴`. -/
def ratPoint4 (q : Fin 4 → ℚ) : Fin 4 → ℝ :=
  fun i => (q i : ℝ)

/-- Embed a rational sextuple `p ∈ ℚ⁶` into `ℝ⁶`. -/
def ratVec6 (p : Fin 6 → ℚ) : Fin 6 → ℝ :=
  fun k => (p k : ℝ)

/-- A rational convex polytope in `ℝ⁴`: the real convex hull of a nonempty finite set of
rational points `V ⊆ ℚ⁴` (`arXiv:2505.08881v2`, Section 1, p. 5). -/
def IsRationalPolytope4 (A : Set (Fin 4 → ℝ)) : Prop :=
  ∃ V : Finset (Fin 4 → ℚ), V.Nonempty ∧
    A = convexHull ℝ (ratPoint4 '' (V : Set (Fin 4 → ℚ)))

/-- Coordinate-plane projection `(Fin 4 → ℝ) → ℝ × ℝ` keeping coordinates `(a, b)`. -/
def coordPlaneProj (a b : Fin 4) (x : Fin 4 → ℝ) : ℝ × ℝ :=
  (x a, x b)

/-- Normalized 2-dimensional area (`2` times 2D Lebesgue measure, so `[0, 1]²` has area `2`) of
the coordinate projection keeping `(a, b)` (`arXiv:2505.08881v2`, Section 1, p. 3). -/
noncomputable def normPlaneProjArea (A : Set (Fin 4 → ℝ)) (a b : Fin 4) : ℝ :=
  (2 : ℝ) * (MeasureTheory.volume (coordPlaneProj a b '' A)).toReal

/-- The sextuple `A ∧ A = (p₁₂, p₁₃, p₁₄, p₂₃, p₂₄, p₃₄)` of normalized areas of the six
coordinate projections `π_{ij}(A)` orthogonal to `eᵢ, eⱼ` (`arXiv:2505.08881v2`, Section 1,
pp. 2-4). -/
noncomputable def projAreaVector4 (A : Set (Fin 4 → ℝ)) : Fin 6 → ℝ
  | ⟨0, _⟩ => normPlaneProjArea A 2 3
  | ⟨1, _⟩ => normPlaneProjArea A 1 3
  | ⟨2, _⟩ => normPlaneProjArea A 1 2
  | ⟨3, _⟩ => normPlaneProjArea A 0 3
  | ⟨4, _⟩ => normPlaneProjArea A 0 2
  | ⟨5, _⟩ => normPlaneProjArea A 0 1

/-- The tropical Grassmannian cone `Δ(𝕋₂) ⊆ ℝ⁶` (`arXiv:2505.08881v2`, Section 1, p. 2):
entrywise nonnegative sextuples `p` such that `√(p₁₂ p₃₄)`, `√(p₁₃ p₂₄)`, `√(p₁₄ p₂₃)` satisfy
the triangle inequalities. -/
def InDeltaT2 (p : Fin 6 → ℝ) : Prop :=
  (∀ k : Fin 6, 0 ≤ p k) ∧
    Real.sqrt (p 0 * p 5) ≤ Real.sqrt (p 1 * p 4) + Real.sqrt (p 2 * p 3) ∧
    Real.sqrt (p 1 * p 4) ≤ Real.sqrt (p 0 * p 5) + Real.sqrt (p 2 * p 3) ∧
    Real.sqrt (p 2 * p 3) ≤ Real.sqrt (p 0 * p 5) + Real.sqrt (p 1 * p 4)

/-- The nondegenerate interior `Δ(𝕋₂)° ⊆ ℝ⁶` (`arXiv:2505.08881v2`, Section 1, p. 2): strictly
positive sextuples `p` such that `√(p₁₂ p₃₄)`, `√(p₁₃ p₂₄)`, `√(p₁₄ p₂₃)` form the side lengths
of a nondegenerate triangle. -/
def InDeltaT2Interior (p : Fin 6 → ℝ) : Prop :=
  (∀ k : Fin 6, 0 < p k) ∧
    Real.sqrt (p 0 * p 5) < Real.sqrt (p 1 * p 4) + Real.sqrt (p 2 * p 3) ∧
    Real.sqrt (p 1 * p 4) < Real.sqrt (p 0 * p 5) + Real.sqrt (p 2 * p 3) ∧
    Real.sqrt (p 2 * p 3) < Real.sqrt (p 0 * p 5) + Real.sqrt (p 1 * p 4)

/-- The isosceles positive-entry degenerate-triangle locus (`s = 1` in Proposition 4.1 of
`arXiv:2505.08881v2`): strictly positive sextuples in `∂Δ(𝕋₂)` for which two of the three
opposite products `p₁₂ p₃₄`, `p₁₃ p₂₄`, `p₁₄ p₂₃` are equal and the third equals four times
their common value. -/
def IsIsoscelesBoundaryT2 (p : Fin 6 → ℝ) : Prop :=
  (∀ k : Fin 6, 0 < p k) ∧
    ((p 1 * p 4 = p 2 * p 3 ∧ p 0 * p 5 = 4 * (p 1 * p 4)) ∨
      (p 0 * p 5 = p 2 * p 3 ∧ p 1 * p 4 = 4 * (p 0 * p 5)) ∨
      (p 0 * p 5 = p 1 * p 4 ∧ p 2 * p 3 = 4 * (p 0 * p 5)))

/-- Resolution of the Huang-Huh-Michałek-Wang-Wang rational polytope projection-area conjecture
(`arXiv:2505.08881v2`, Section 1, p. 4) on the entire nondegenerate cone `Δ(𝕋₂)° ∩ Λ² ℚ⁴`, all
zero-entry boundary faces, and all isosceles positive-entry boundary rays, together with dense
realizability across the full cone `Δ(𝕋₂)`. -/
def Claim.hhmww_rational_polytope_projection_areas : Prop :=
  (∀ p : Fin 6 → ℚ,
    (InDeltaT2Interior (ratVec6 p) ∨
      (InDeltaT2 (ratVec6 p) ∧ ∃ k : Fin 6, p k = 0) ∨
      IsIsoscelesBoundaryT2 (ratVec6 p)) →
    ∃ A : Set (Fin 4 → ℝ),
      IsRationalPolytope4 A ∧ projAreaVector4 A = ratVec6 p) ∧
  {q : Fin 6 → ℝ | InDeltaT2 q} ⊆
    closure {q : Fin 6 → ℝ | ∃ A : Set (Fin 4 → ℝ),
      IsRationalPolytope4 A ∧ projAreaVector4 A = q}

end

end TruthMines.Results.RationalPolytopeProjectionAreas
