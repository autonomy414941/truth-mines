import TruthMines.Frontier
import TruthMines.TetrahedronPackingDensity.LocalUncoveredBound
import TruthMines.TetrahedronPackingDensity.GlobalPackingDensity

/-!
# Named Questions and Frontier for Regular Tetrahedron Packing Density in `ℝ³`

Determining the maximum packing density of congruent regular tetrahedra in three-dimensional
Euclidean space `ℝ³` (part of Hilbert's 18th problem) remains open:

* **Best known lower bound**: `4000 / 4671 ≈ 0.8563477`, achieved by the dimer-bipyramid crystal
  packing of E. R. Chen, M. Engel, and S. C. Glotzer (*Discrete Comput. Geom.* 44, 2010,
  253–280).
* **Published upper bound**: `1 - 2.6 × 10⁻²⁵`, proved by S. Gravel, V. Elser, and Y. Kallus
  (*Discrete Comput. Geom.* 46, 2011, 799–818, `arXiv:1008.2830`).

This package provides a completely self-contained, Lean-4-kernel-verified proof from first-principles
Euclidean definitions (`IsRegularTetrahedron`, `IsTetrahedronPacking`, arbitrary rotations,
reflections, and translations allowed) that both the uniform upper ball packing density and the
uniform upper cube packing density of every packing of congruent regular tetrahedra of edge length
`a > 0` in `ℝ³` are at most

`packingDensityUpperBound = 1 - 3 / 1000000000000 = 1 - 3 × 10⁻¹²`,

strictly improving the `1 - 10⁻¹²` Arb certificate in `experiments/tetrahedron-packing-density/`
by a factor of `3` in the guaranteed void fraction and improving Gravel–Elser–Kallus (2011) by
more than twelve orders of magnitude, with zero external draft assumptions, zero `sorry`, zero
`native_decide`, and standard axioms (`propext`, `Classical.choice`, `Quot.sound`) only.
-/

set_option autoImplicit false

namespace TruthMines.TetrahedronPackingDensity

/-! ## Settled questions -/

/-- **Unconditional `1 - 3 × 10⁻¹²` Uniform Upper Ball Packing Density Bound for Regular
Tetrahedra in `ℝ³`**:
For every index type `ι : Type`, edge length `a > 0`, and packing `T : ι → Set E3` of pairwise
interior-disjoint congruent regular tetrahedra of edge length `a` in `ℝ³` (arbitrary rotations,
reflections, and translations allowed), the uniform upper ball packing density satisfies
`uniformUpperBallPackingDensity T ≤ packingDensityUpperBound` (`= 1 - 3 / 1000000000000`). -/
@[open_question, search_keys "packing of regular tetrahedra" "Gravel Elser Kallus" "1 - 3e-12" "upper packing density" "regular tetrahedron packing"]
def RegularTetrahedronUniformUpperBallPackingDensityBound : Prop :=
  ∀ (ι : Type) (a : ℝ) (T : ι → Set E3),
    0 < a → IsTetrahedronPacking a T →
      uniformUpperBallPackingDensity T ≤ packingDensityUpperBound

/-- Proof of `RegularTetrahedronUniformUpperBallPackingDensityBound` from
`uniformUpperBallPackingDensity_le`. -/
theorem regularTetrahedronUniformUpperBallPackingDensityBound_proved :
    RegularTetrahedronUniformUpperBallPackingDensityBound :=
  fun _ _ _ ha hpack => uniformUpperBallPackingDensity_le ha hpack

/-- **Unconditional `1 - 3 × 10⁻¹²` Uniform Upper Cube Packing Density Bound for Regular
Tetrahedra in `ℝ³`**:
For every index type `ι : Type`, edge length `a > 0`, and packing `T : ι → Set E3` of pairwise
interior-disjoint congruent regular tetrahedra of edge length `a` in `ℝ³`, the uniform upper cube
packing density satisfies `uniformUpperCubePackingDensity T ≤ packingDensityUpperBound`
(`= 1 - 3 / 1000000000000`). -/
@[open_question, search_keys "packing of regular tetrahedra" "cube upper packing density" "Gravel Elser Kallus" "regular tetrahedron packing"]
def RegularTetrahedronUniformUpperCubePackingDensityBound : Prop :=
  ∀ (ι : Type) (a : ℝ) (T : ι → Set E3),
    0 < a → IsTetrahedronPacking a T →
      uniformUpperCubePackingDensity T ≤ packingDensityUpperBound

/-- Proof of `RegularTetrahedronUniformUpperCubePackingDensityBound` from
`uniformUpperCubePackingDensity_le`. -/
theorem regularTetrahedronUniformUpperCubePackingDensityBound_proved :
    RegularTetrahedronUniformUpperCubePackingDensityBound :=
  fun _ _ _ ha hpack => uniformUpperCubePackingDensity_le ha hpack

/-- **Local Edge-Centered Unit-Ball Uncovered Fraction Lower Bound (`51 / 20000000000`)**:
Every finite local configuration `K : LocalConfig 0 M` (`M : ℕ` arbitrary) of pairwise
interior-disjoint dihedral wedges of angle `arccos(1 / 3)` and half-space caps around a centered
dihedral wedge `W₀` in the unit ball `B(0, 1) ⊂ ℝ³` leaves uncovered volume fraction at least
`localVoidFraction = 51 / 20000000000` (`= 2.55 × 10⁻⁹`). -/
@[open_question, search_keys "regular tetrahedron packing" "dihedral wedge uncovered fraction" "arccos(1/3)" "Gravel Elser Kallus"]
def RegularTetrahedronLocalEdgeBallVoidBound : Prop :=
  ∀ (M : ℕ) (K : LocalConfig 0 M),
    localVoidFraction ≤ K.uncoveredFraction

/-- Proof of `RegularTetrahedronLocalEdgeBallVoidBound` from
`LocalConfig.localVoidFraction_le_uncoveredFraction`. -/
theorem regularTetrahedronLocalEdgeBallVoidBound_proved :
    RegularTetrahedronLocalEdgeBallVoidBound :=
  fun _ K => K.localVoidFraction_le_uncoveredFraction

/-! ## Open next questions in the vein -/

/-- **Optimality of the Chen–Engel–Glotzer Dimer-Bipyramid Packing Density (`4000 / 4671`)**:
Does every packing of congruent regular tetrahedra of edge length `a > 0` in `ℝ³` have uniform
upper ball packing density at most `4000 / 4671` (`≈ 0.8563477`, Chen, Engel, and Glotzer,
*Discrete Comput. Geom.* 44, 2010, 253–280)? -/
@[open_question, search_keys "packing of regular tetrahedra" "4000/4671" "Chen Engel Glotzer" "densest packing of regular tetrahedra"]
def RegularTetrahedronPackingDensityAtMostChenEngelGlotzer : Prop :=
  ∀ (ι : Type) (a : ℝ) (T : ι → Set E3),
    0 < a → IsTetrahedronPacking a T →
      uniformUpperBallPackingDensity T ≤ 4000 / 4671

/-- **Macroscopic `99 / 100` Upper Packing Density Bound for Regular Tetrahedra in `ℝ³`**:
Does every packing of congruent regular tetrahedra of edge length `a > 0` in `ℝ³` have uniform
upper ball packing density at most `99 / 100`? -/
@[open_question, search_keys "packing of regular tetrahedra" "regular tetrahedron packing upper bound" "Gravel Elser Kallus" "0.99"]
def RegularTetrahedronPackingDensityBelowPointNineNine : Prop :=
  ∀ (ι : Type) (a : ℝ) (T : ι → Set E3),
    0 < a → IsTetrahedronPacking a T →
      uniformUpperBallPackingDensity T ≤ 99 / 100

end TruthMines.TetrahedronPackingDensity
