import TruthMines.HigherDimErdosSzekeres.SpatialMain

/-!
# Named Questions and Frontier for Spatial 3-Dimensional Erdős–Szekeres Numbers

Registers our formally proved 3-dimensional lower bounds `g^(3)(7) ≥ 13`, `g^(3)(8) ≥ 17`,
`h^(3)(8) ≥ 17`, `g^(3)(9) ≥ 20`, `h^(3)(9) ≥ 20`, `g^(3)(10) ≥ 21`, and `h^(3)(10) ≥ 21`,
together with open spatial follow-up questions.
-/

set_option autoImplicit false

namespace TruthMines.HigherDimErdosSzekeres

/-- **Spatial 7-Gon Lower Bound (`g^(3)(7) ≥ 13`)**:
there exists a 12-point general-position configuration in `ℝ^3` containing no 7-element
subset in convex position, hence `13 ≤ erdosSzekeresThreshold 3 7`. -/
def SpatialSevenGonLowerBound : Prop :=
  ((13 : ℕ) : ENat) ≤ erdosSzekeresThreshold 3 7

/-- Unconditional formal proof of `SpatialSevenGonLowerBound`. -/
theorem spatial7GonLowerBound_proved : SpatialSevenGonLowerBound :=
  erdosSzekeresThreshold_3_7_ge

/-- **Spatial 8-Gon Lower Bound (`g^(3)(8) ≥ 17`)**:
there exists a 16-point general-position configuration in `ℝ^3` containing no 8-element
subset in convex position, hence `17 ≤ erdosSzekeresThreshold 3 8` (strictly improving `g^(3)(8) ≥ 16`). -/
def SpatialEightGonLowerBound : Prop :=
  ((17 : ℕ) : ENat) ≤ erdosSzekeresThreshold 3 8

/-- Unconditional formal proof of `SpatialEightGonLowerBound`. -/
theorem spatial8GonLowerBound_proved : SpatialEightGonLowerBound :=
  erdosSzekeresThreshold_3_8_ge

/-- **Spatial 8-Hole Lower Bound (`h^(3)(8) ≥ 17`)**:
there exists a 16-point general-position configuration in `ℝ^3` containing no 8-element
convex hole, hence `17 ≤ convexHoleThreshold 3 8`. -/
def SpatialEightHoleLowerBound : Prop :=
  ((17 : ℕ) : ENat) ≤ convexHoleThreshold 3 8

/-- Unconditional formal proof of `SpatialEightHoleLowerBound`. -/
theorem spatial8HoleLowerBound_proved : SpatialEightHoleLowerBound :=
  convexHoleThreshold_3_8_ge

/-- **Spatial 9-Gon Lower Bound (`g^(3)(9) ≥ 20`)**:
there exists a 19-point general-position configuration in `ℝ^3` containing no 9-element
subset in convex position, hence `20 ≤ erdosSzekeresThreshold 3 9` (strictly improving `g^(3)(9) ≥ 19`). -/
def SpatialNineGonLowerBound : Prop :=
  ((20 : ℕ) : ENat) ≤ erdosSzekeresThreshold 3 9

/-- Unconditional formal proof of `SpatialNineGonLowerBound`. -/
theorem spatial9GonLowerBound_proved : SpatialNineGonLowerBound :=
  erdosSzekeresThreshold_3_9_ge

/-- **Spatial 9-Hole Lower Bound (`h^(3)(9) ≥ 20`)**:
there exists a 19-point general-position configuration in `ℝ^3` containing no 9-element
convex hole, hence `20 ≤ convexHoleThreshold 3 9`. -/
def SpatialNineHoleLowerBound : Prop :=
  ((20 : ℕ) : ENat) ≤ convexHoleThreshold 3 9

/-- Unconditional formal proof of `SpatialNineHoleLowerBound`. -/
theorem spatial9HoleLowerBound_proved : SpatialNineHoleLowerBound :=
  convexHoleThreshold_3_9_ge

/-- **Spatial 10-Gon Lower Bound (`g^(3)(10) ≥ 21`)**:
there exists a 20-point general-position configuration in `ℝ^3` containing no 10-element
subset in convex position, hence `21 ≤ erdosSzekeresThreshold 3 10` (strictly improving `g^(3)(10) ≥ 20`). -/
def SpatialTenGonLowerBound : Prop :=
  ((21 : ℕ) : ENat) ≤ erdosSzekeresThreshold 3 10

/-- Unconditional formal proof of `SpatialTenGonLowerBound`. -/
theorem spatial10GonLowerBound_proved : SpatialTenGonLowerBound :=
  erdosSzekeresThreshold_3_10_ge

/-- **Spatial 10-Hole Lower Bound (`h^(3)(10) ≥ 21`)**:
there exists a 20-point general-position configuration in `ℝ^3` containing no 10-element
convex hole, hence `21 ≤ convexHoleThreshold 3 10`. -/
def SpatialTenHoleLowerBound : Prop :=
  ((21 : ℕ) : ENat) ≤ convexHoleThreshold 3 10

/-- Unconditional formal proof of `SpatialTenHoleLowerBound`. -/
theorem spatial10HoleLowerBound_proved : SpatialTenHoleLowerBound :=
  convexHoleThreshold_3_10_ge

/-- **Spatial 8-Gon Lower Bound of 18 (`g^(3)(8) ≥ 18`)**:
Does there exist a 17-point general-position configuration in `ℝ^3` containing no
8-element subset in convex position? -/
def SpatialEightGonEighteenLowerBound : Prop :=
  ((18 : ℕ) : ENat) ≤ erdosSzekeresThreshold 3 8

end TruthMines.HigherDimErdosSzekeres
