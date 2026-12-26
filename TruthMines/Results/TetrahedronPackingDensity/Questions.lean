module

public import TruthMines.Results.TetrahedronPackingDensity.Statement

/-!
# Open Questions for Regular Tetrahedron Packing Density in `ℝ³`

The three settled density and local uncovered-fraction bounds live in `Statement.lean` and
`Solution.lean`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.TetrahedronPackingDensity

/-- **Optimality of the Chen–Engel–Glotzer Dimer-Bipyramid Packing Density (`4000 / 4671`)**:
Does every packing of congruent regular tetrahedra of edge length `a > 0` in `ℝ³` have uniform
upper ball packing density at most `4000 / 4671` (`≈ 0.8563477`, Chen, Engel, and Glotzer,
*Discrete Comput. Geom.* 44, 2010, 253–280)? -/
def RegularTetrahedronPackingDensityAtMostChenEngelGlotzer : Prop :=
  ∀ (ι : Type) (a : ℝ) (T : ι → Set E3),
    0 < a → IsTetrahedronPacking a T →
      uniformUpperBallPackingDensity T ≤ 4000 / 4671

/-- **Macroscopic `99 / 100` Upper Packing Density Bound for Regular Tetrahedra in `ℝ³`**:
Does every packing of congruent regular tetrahedra of edge length `a > 0` in `ℝ³` have uniform
upper ball packing density at most `99 / 100`? -/
def RegularTetrahedronPackingDensityBelowPointNineNine : Prop :=
  ∀ (ι : Type) (a : ℝ) (T : ι → Set E3),
    0 < a → IsTetrahedronPacking a T →
      uniformUpperBallPackingDensity T ≤ 99 / 100

end TruthMines.Results.TetrahedronPackingDensity
