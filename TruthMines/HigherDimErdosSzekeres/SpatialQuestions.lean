import TruthMines.Frontier
import TruthMines.HigherDimErdosSzekeres.SpatialMain

/-!
# Named Questions and Frontier for Spatial Three-Dimensional Erdős–Szekeres Numbers

Registers our formally proved three-dimensional lower bounds `g^(3)(7) ≥ 13`, `g^(3)(8) ≥ 17`,
`h^(3)(8) ≥ 17`, `g^(3)(9) ≥ 20`, `h^(3)(9) ≥ 20`, `g^(3)(10) ≥ 21`, and `h^(3)(10) ≥ 21`,
together with open spatial follow-up questions.
-/

set_option autoImplicit false

namespace TruthMines.HigherDimErdosSzekeres

/-- **Spatial Seven-Gon Lower Bound (`g^(3)(7) ≥ 13`)**:
there exists a twelve-point general-position configuration in `ℝ^3` containing no seven-element
subset in convex position, hence `13 ≤ erdosSzekeresThreshold 3 7`. -/
@[open_question, search_keys "Erdos-Szekeres" "higher-dimensional" "g^3(7)" "convex position" "Scheucher" "3D" "13"]
def SpatialSevenGonLowerBound : Prop :=
  ((13 : ℕ) : ENat) ≤ erdosSzekeresThreshold 3 7

/-- Unconditional formal proof of `SpatialSevenGonLowerBound`. -/
theorem spatialSevenGonLowerBound_proved : SpatialSevenGonLowerBound :=
  erdosSzekeresThreshold_three_seven_ge

/-- **Spatial Eight-Gon Lower Bound (`g^(3)(8) ≥ 17`)**:
there exists a sixteen-point general-position configuration in `ℝ^3` containing no eight-element
subset in convex position, hence `17 ≤ erdosSzekeresThreshold 3 8` (strictly improving `g^(3)(8) ≥ 16`). -/
@[open_question, search_keys "Erdos-Szekeres" "higher-dimensional" "g^3(8)" "convex position" "3D" "17"]
def SpatialEightGonLowerBound : Prop :=
  ((17 : ℕ) : ENat) ≤ erdosSzekeresThreshold 3 8

/-- Unconditional formal proof of `SpatialEightGonLowerBound`. -/
theorem spatialEightGonLowerBound_proved : SpatialEightGonLowerBound :=
  erdosSzekeresThreshold_three_eight_ge

/-- **Spatial Eight-Hole Lower Bound (`h^(3)(8) ≥ 17`)**:
there exists a sixteen-point general-position configuration in `ℝ^3` containing no eight-element
convex hole, hence `17 ≤ convexHoleThreshold 3 8`. -/
@[open_question, search_keys "Erdos-Szekeres" "convex hole" "h^3(8)" "empty polytope" "3D" "17"]
def SpatialEightHoleLowerBound : Prop :=
  ((17 : ℕ) : ENat) ≤ convexHoleThreshold 3 8

/-- Unconditional formal proof of `SpatialEightHoleLowerBound`. -/
theorem spatialEightHoleLowerBound_proved : SpatialEightHoleLowerBound :=
  convexHoleThreshold_three_eight_ge

/-- **Spatial Nine-Gon Lower Bound (`g^(3)(9) ≥ 20`)**:
there exists a nineteen-point general-position configuration in `ℝ^3` containing no nine-element
subset in convex position, hence `20 ≤ erdosSzekeresThreshold 3 9` (strictly improving `g^(3)(9) ≥ 19`). -/
@[open_question, search_keys "Erdos-Szekeres" "higher-dimensional" "g^3(9)" "convex position" "3D" "20"]
def SpatialNineGonLowerBound : Prop :=
  ((20 : ℕ) : ENat) ≤ erdosSzekeresThreshold 3 9

/-- Unconditional formal proof of `SpatialNineGonLowerBound`. -/
theorem spatialNineGonLowerBound_proved : SpatialNineGonLowerBound :=
  erdosSzekeresThreshold_three_nine_ge

/-- **Spatial Nine-Hole Lower Bound (`h^(3)(9) ≥ 20`)**:
there exists a nineteen-point general-position configuration in `ℝ^3` containing no nine-element
convex hole, hence `20 ≤ convexHoleThreshold 3 9`. -/
@[open_question, search_keys "Erdos-Szekeres" "convex hole" "h^3(9)" "empty polytope" "3D" "20"]
def SpatialNineHoleLowerBound : Prop :=
  ((20 : ℕ) : ENat) ≤ convexHoleThreshold 3 9

/-- Unconditional formal proof of `SpatialNineHoleLowerBound`. -/
theorem spatialNineHoleLowerBound_proved : SpatialNineHoleLowerBound :=
  convexHoleThreshold_three_nine_ge

/-- **Spatial Ten-Gon Lower Bound (`g^(3)(10) ≥ 21`)**:
there exists a twenty-point general-position configuration in `ℝ^3` containing no ten-element
subset in convex position, hence `21 ≤ erdosSzekeresThreshold 3 10` (strictly improving `g^(3)(10) ≥ 20`). -/
@[open_question, search_keys "Erdos-Szekeres" "higher-dimensional" "g^3(10)" "convex position" "3D" "21"]
def SpatialTenGonLowerBound : Prop :=
  ((21 : ℕ) : ENat) ≤ erdosSzekeresThreshold 3 10

/-- Unconditional formal proof of `SpatialTenGonLowerBound`. -/
theorem spatialTenGonLowerBound_proved : SpatialTenGonLowerBound :=
  erdosSzekeresThreshold_three_ten_ge

/-- **Spatial Ten-Hole Lower Bound (`h^(3)(10) ≥ 21`)**:
there exists a twenty-point general-position configuration in `ℝ^3` containing no ten-element
convex hole, hence `21 ≤ convexHoleThreshold 3 10`. -/
@[open_question, search_keys "Erdos-Szekeres" "convex hole" "h^3(10)" "empty polytope" "3D" "21"]
def SpatialTenHoleLowerBound : Prop :=
  ((21 : ℕ) : ENat) ≤ convexHoleThreshold 3 10

/-- Unconditional formal proof of `SpatialTenHoleLowerBound`. -/
theorem spatialTenHoleLowerBound_proved : SpatialTenHoleLowerBound :=
  convexHoleThreshold_three_ten_ge

/-- **Spatial Eight-Gon Eighteen Lower Bound (`g^(3)(8) ≥ 18`)**:
Does there exist a seventeen-point general-position configuration in `ℝ^3` containing no
eight-element subset in convex position? -/
@[open_question, search_keys "Erdos-Szekeres" "higher-dimensional" "g^3(8)" "chirotope" "Scheucher" "3D" "18"]
def SpatialEightGonEighteenLowerBound : Prop :=
  ((18 : ℕ) : ENat) ≤ erdosSzekeresThreshold 3 8

end TruthMines.HigherDimErdosSzekeres
