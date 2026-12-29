/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Instances.Matrix

/-!
# Pentagonal Projection-Area Obstruction and Disproof of June Huh's Conjecture 1.7

In *Volume polynomials* (`arXiv:2601.13249v4`, June 4, 2026, Conjecture 1.7, p. 3), June Huh
conjectured that for any collection of nonnegative real numbers `q = (q_{ij})_{1 ≤ i < j ≤ 5}`,
the following two conditions are equivalent:

1. There exists a convex body `A ⊆ ℝ⁵` (a nonempty compact convex subset, following
   R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, §1.1, and D. Huang, J. Huh,
   M. Michałek, B. Wang, and S. Wang, `arXiv:2505.08881v2`, Theorem 1.4(2)) such that
   `q_{ij} = area(φ_{ij}(A))` for all `1 ≤ i < j ≤ 5`, where `φ_{ij} : ℝ⁵ → ℝ²` is the
   coordinate projection `(x₁, …, x₅) ↦ (xᵢ, xⱼ)`.
2. Every `4 × 4` principal submatrix of the hollow symmetric `5 × 5` matrix `Q` with zero
   diagonal entries and off-diagonal entries `q_{ij}` has at most one positive eigenvalue.

This package records two theorems refuting Conjecture 1.7 and its topological closure variant:

* `Claim.pentagonal_projection_area_ratio_bound`: for every convex body `A ⊆ ℝ⁵` whose ten
  2-dimensional coordinate projections have strictly positive area, at least one of the five
  cyclic scale-invariant pentagonal cross-ratios is at most `13 / 5 < (3 + √5) / 2`.
* `Claim.huh_conjecture_1_7_false`: disproves June Huh's Conjecture 1.7 (`¬ HuhConjecture1_7`)
  together with its topological closure variant, exhibiting a hollow nonnegative symmetric
  `5 × 5` matrix `Q` (concretely `Q_*` with `q_{i, i+1} = 34` and `q_{i, i+2} = 13`) satisfying
  Condition (2) while lying outside the topological closure of realizable projection matrices.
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

/-- Hollow, symmetric, entrywise nonnegative `5 × 5` real matrices `Q`, representing
collections `(q_{ij})_{1 ≤ i < j ≤ 5}` of nonnegative real numbers with zero diagonal. -/
def IsHollowNonnegSymm5 (Q : Matrix (Fin 5) (Fin 5) ℝ) : Prop :=
  (∀ i : Fin 5, Q i i = 0) ∧
    (∀ i j : Fin 5, Q i j = Q j i) ∧
    (∀ i j : Fin 5, 0 ≤ Q i j)

/-- Condition (1) of June Huh's Conjecture 1.7 (`arXiv:2601.13249v4`, p. 3): `Q` is the hollow
symmetric matrix of 2-dimensional coordinate projection areas of some convex body `A ⊆ ℝ⁵`. -/
def IsRealizableProjAreaMatrix5 (Q : Matrix (Fin 5) (Fin 5) ℝ) : Prop :=
  IsHollowNonnegSymm5 Q ∧
    ∃ A : Set (Fin 5 → ℝ), IsConvexBody5 A ∧
      ∀ i j : Fin 5, i ≠ j → Q i j = projArea2 A i j

/-- Condition (2) of June Huh's Conjecture 1.7 (`arXiv:2601.13249v4`, p. 3): for every deleted
index `k : Fin 5`, the `4 × 4` principal submatrix `Q.submatrix k.succAbove k.succAbove` is
symmetric and has at most one positive eigenvalue (counted with multiplicity in `Fin 4`). -/
def AllFourPrincipalSubmatricesLorentzian5 (Q : Matrix (Fin 5) (Fin 5) ℝ) : Prop :=
  ∀ k : Fin 5,
    ∃ hH : (Q.submatrix k.succAbove k.succAbove).IsHermitian,
      ∀ r s : Fin 4, 0 < hH.eigenvalues r → 0 < hH.eigenvalues s → r = s

/-- Exact statement of June Huh's Conjecture 1.7 (`arXiv:2601.13249v4`, p. 3): for every hollow
nonnegative symmetric `5 × 5` real matrix `Q`, realizability by a convex body `A ⊆ ℝ⁵` is
equivalent to every `4 × 4` principal submatrix having at most one positive eigenvalue. -/
def HuhConjecture1_7 : Prop :=
  ∀ Q : Matrix (Fin 5) (Fin 5) ℝ, IsHollowNonnegSymm5 Q →
    (IsRealizableProjAreaMatrix5 Q ↔ AllFourPrincipalSubmatricesLorentzian5 Q)

/-- Universal pentagonal projection-area obstruction in `ℝ⁵`: for every convex body `A ⊆ ℝ⁵`
with strictly positive 2D coordinate projection areas, at least one cyclic pentagonal
cross-ratio is bounded above by `13 / 5 < (3 + √5) / 2`. -/
def Claim.pentagonal_projection_area_ratio_bound : Prop :=
  ∀ A : Set (Fin 5 → ℝ), IsConvexBody5 A →
    (∀ i j : Fin 5, i ≠ j → 0 < projArea2 A i j) →
    ∃ i : Fin 5,
      projArea2 A i (i + 1) * projArea2 A (i + 2) (i + 4) ≤
        (13 / 5 : ℝ) * (projArea2 A i (i + 2) * projArea2 A (i + 1) (i + 4))

/-- Disproof of June Huh's Conjecture 1.7 (`arXiv:2601.13249v4`, p. 3) and its topological
closure variant: `HuhConjecture1_7` is false, and there exists a hollow nonnegative symmetric
`5 × 5` matrix `Q` satisfying Condition (2) that lies outside the closure of the set of
realizable convex-body projection-area matrices. -/
def Claim.huh_conjecture_1_7_false : Prop :=
  ¬ HuhConjecture1_7 ∧
    ∃ Q : Matrix (Fin 5) (Fin 5) ℝ,
      IsHollowNonnegSymm5 Q ∧
      AllFourPrincipalSubmatricesLorentzian5 Q ∧
      Q ∉ closure {M : Matrix (Fin 5) (Fin 5) ℝ | IsRealizableProjAreaMatrix5 M}

end

end TruthMines.Results.HuhProjectionAreaPentagon
