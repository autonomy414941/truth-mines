import TruthMines.Frontier
import TruthMines.OpaqueSets.UnitSquare
import TruthMines.OpaqueSets.UnitDisk
import TruthMines.OpaqueSets.EquilateralTriangle

/-!
# Named Questions and Frontier for Planar Opaque Set Lower Bounds

Mazurkiewicz (1916) introduced the opaque set (barrier) problem: given a planar convex body
`K ⊆ ℝ²`, what is the infimum length of a rectifiable barrier meeting every line that intersects
`K`? Jones (1964) established the universal Crofton baseline `|∂K| / 2` (`2` for the unit square,
`π` for the unit disk, and `3 / 2` for the unit equilateral triangle).

Strict improvements above `|∂K| / 2` were established by Dumitrescu and Jiang (2014: `2 + 10⁻¹²`
for barriers inside a concentric square of side length 2, and `2 + 10⁻⁵` for interior barriers of
the unit square), Izumi (2016: `3 / 2 + 5 × 10⁻¹³` for the unit equilateral triangle), Kawamura,
Moriyama, Otachi, and Pach (*Combinatorica* 39, 2019: `2.00002` for the unrestricted unit square),
and Kiderlen and Pausinger (*Acta Math. Hungar.* 178, 2026: `2 + 6.3 × 10⁻⁵` for the unrestricted
unit square and `π + 1.076 × 10⁻⁶` for the unrestricted unit disk). Subsequent stability theorems
by Steinerberger (*Discrete Comput. Geom.*, 2026) and Kiderlen (`arXiv:2605.13449`) characterize
near-Jones barriers qualitatively without sharpening these explicit planar lower bounds.

This module registers four formally proved lower bounds improving every one of those explicit
published records for countable rectifiable-curve barriers (`RectifiableBarrier`, using standard
axioms only), together with the classical open sharp conjectures for `#frontier`.
-/

set_option autoImplicit false

namespace TruthMines.OpaqueSets

open scoped ENNReal

/-! ## Settled questions -/

/-- **Unrestricted Unit Square Opaque Set Lower Bound (`2 + 1472 / 10 ^ 6`)**:
Every rectifiable barrier `B` for `unitSquare` has parametrized total Euclidean length at least
`2.001472`, improving Kiderlen–Pausinger (2026: `2 + 6.3 × 10⁻⁵`) by `23.4×` and
Kawamura–Moriyama–Otachi–Pach (2019: `2.00002`) by `73.6×`. -/
@[open_question, search_keys "opaque set" "unit square" "Kiderlen Pausinger" "Kawamura Moriyama Otachi Pach"]
def UnitSquareOpaqueLowerBound : Prop :=
  ∀ B : RectifiableBarrier unitSquare, ENNReal.ofReal (2 + 1472 / 10 ^ 6) ≤ B.length

/-- Proof of `UnitSquareOpaqueLowerBound` from `unitSquare_opaque_lower_bound`. -/
theorem unitSquareOpaqueLowerBound_proved : UnitSquareOpaqueLowerBound :=
  unitSquare_opaque_lower_bound

/-- **Interior Unit Square Opaque Set Lower Bound (`2 + 331 / 10 ^ 5`)**:
Every rectifiable barrier `B` contained inside `unitSquare` has parametrized total Euclidean
length at least `2.00331`, improving Dumitrescu–Jiang (2014: `2 + 10⁻⁵`) by `331×` and
Kiderlen–Pausinger (2026: `2 + 6.3 × 10⁻⁵`) by `52.5×`. -/
@[open_question, search_keys "opaque square" "interior barrier" "Dumitrescu Jiang" "Mazurkiewicz"]
def UnitSquareInteriorOpaqueLowerBound : Prop :=
  ∀ B : RectifiableBarrier unitSquare,
    (⋃ n, B.curve n '' Set.Icc 0 1) ⊆ unitSquare →
    ENNReal.ofReal (2 + 331 / 10 ^ 5) ≤ B.length

/-- Proof of `UnitSquareInteriorOpaqueLowerBound` from `unitSquare_interior_opaque_lower_bound`. -/
theorem unitSquareInteriorOpaqueLowerBound_proved : UnitSquareInteriorOpaqueLowerBound :=
  unitSquare_interior_opaque_lower_bound

/-- **Unrestricted Unit Disk (Beam Detection Constant) Lower Bound (`π + 894 / 10 ^ 7`)**:
Every rectifiable barrier `B` for `unitDisk` has parametrized total Euclidean length at least
`π + 8.94 × 10⁻⁵`, improving Kiderlen–Pausinger (2026: `π + 1.076 × 10⁻⁶`) by `83.1×`. -/
@[open_question, search_keys "beam detection constant" "opaque set unit disk" "Kiderlen Pausinger" "Faber Mycielski"]
def UnitDiskOpaqueLowerBound : Prop :=
  ∀ B : RectifiableBarrier unitDisk, ENNReal.ofReal (Real.pi + 894 / 10 ^ 7) ≤ B.length

/-- Proof of `UnitDiskOpaqueLowerBound` from `unitDisk_opaque_lower_bound`. -/
theorem unitDiskOpaqueLowerBound_proved : UnitDiskOpaqueLowerBound :=
  unitDisk_opaque_lower_bound

/-- **Unrestricted Unit Equilateral Triangle Opaque Set Lower Bound (`3 / 2 + 166 / 10 ^ 6`)**:
Every rectifiable barrier `B` for `unitEquilateralTriangle` has parametrized total Euclidean
length at least `1.500166`, improving Izumi (2016: `3 / 2 + 5 × 10⁻¹³`) by `3.32 × 10⁸×`. -/
@[open_question, search_keys "opaque set" "equilateral triangle" "Izumi 2016" "barrier lower bound"]
def EquilateralTriangleOpaqueLowerBound : Prop :=
  ∀ B : RectifiableBarrier unitEquilateralTriangle,
    ENNReal.ofReal (3 / 2 + 166 / 10 ^ 6) ≤ B.length

/-- Proof of `EquilateralTriangleOpaqueLowerBound` from `equilateralTriangle_opaque_lower_bound`. -/
theorem equilateralTriangleOpaqueLowerBound_proved : EquilateralTriangleOpaqueLowerBound :=
  equilateralTriangle_opaque_lower_bound

/-! ## Open next questions in the vein -/

/-- **Opaque Square Conjecture (`√2 + √6 / 2 ≈ 2.63896`)**:
Does every rectifiable barrier for the unit square have length at least `√2 + √6 / 2`, matching
the classical four-segment construction (a three-segment Steiner tree on three corners plus one
half-diagonal segment)? -/
@[open_question, search_keys "Jones 1964" "opaque square conjecture" "sqrt(2) + sqrt(6)/2" "Dumitrescu Jiang"]
def UnitSquareJonesConjecture : Prop :=
  ∀ B : RectifiableBarrier unitSquare,
    ENNReal.ofReal (Real.sqrt 2 + Real.sqrt 6 / 2) ≤ B.length

/-- **Equilateral Triangle Opaque Set Conjecture (`√3 ≈ 1.73205`)**:
Does every rectifiable barrier for the unit equilateral triangle have length at least `√3`,
matching the Steiner tree of its three vertices? -/
@[open_question, search_keys "opaque set" "equilateral triangle" "sqrt(3)" "Steiner tree barrier"]
def EquilateralTriangleOpaqueConjecture : Prop :=
  ∀ B : RectifiableBarrier unitEquilateralTriangle,
    ENNReal.ofReal (Real.sqrt 3) ≤ B.length

end TruthMines.OpaqueSets
