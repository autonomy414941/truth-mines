import TruthMines.HigherDimErdosSzekeres.Main
import TruthMines.HigherDimErdosSzekeres.Spatial7Hole

/-!
# Named Questions and Frontier for Higher-Dimensional Erdős–Szekeres Numbers

This module registers our formally proved lower bounds `g^(5)(9) ≥ 13`, `h^(5)(9) ≥ 13`,
`g^(4)(8) ≥ 13`, `h^(4)(8) ≥ 13`, `g^(4)(9) ≥ 15`, `h^(4)(9) ≥ 15`, and `h^(3)(7) ≥ 14`, together with open
follow-up questions on higher-dimensional Erdős–Szekeres and convex hole thresholds.
-/

set_option autoImplicit false

namespace TruthMines.HigherDimErdosSzekeres

/-! ## Settled questions -/

/-- **5-Dimensional 9-Gon Lower Bound (`g^(5)(9) ≥ 13`)**:
there exists a 12-point general-position configuration in `ℝ^5` containing no 9-element
subset in convex position, hence `13 ≤ erdosSzekeresThreshold 5 9`. -/
def FiveDimNineGonLowerBound : Prop :=
  ((13 : ℕ) : ENat) ≤ erdosSzekeresThreshold 5 9

/-- Unconditional formal proof of `FiveDimNineGonLowerBound`. -/
theorem dim5Gon9LowerBound_proved : FiveDimNineGonLowerBound :=
  erdosSzekeresThreshold_5_9_ge

/-- **5-Dimensional 9-Hole Lower Bound (`h^(5)(9) ≥ 13`)**:
there exists a 12-point general-position configuration in `ℝ^5` containing no 9-element
convex hole, hence `13 ≤ convexHoleThreshold 5 9`. -/
def FiveDimNineHoleLowerBound : Prop :=
  ((13 : ℕ) : ENat) ≤ convexHoleThreshold 5 9

/-- Unconditional formal proof of `FiveDimNineHoleLowerBound`. -/
theorem dim5Hole9LowerBound_proved : FiveDimNineHoleLowerBound :=
  convexHoleThreshold_5_9_ge

/-- **4-Dimensional 8-Gon Lower Bound (`g^(4)(8) ≥ 13`)**:
there exists a 12-point general-position configuration in `ℝ^4` containing no 8-element
subset in convex position, hence `13 ≤ erdosSzekeresThreshold 4 8`. -/
def FourDimEightGonLowerBound : Prop :=
  ((13 : ℕ) : ENat) ≤ erdosSzekeresThreshold 4 8

/-- Unconditional formal proof of `FourDimEightGonLowerBound`. -/
theorem dim4Gon8LowerBound_proved : FourDimEightGonLowerBound :=
  erdosSzekeresThreshold_4_8_ge

/-- **4-Dimensional 8-Hole Lower Bound (`h^(4)(8) ≥ 13`)**:
there exists a 12-point general-position configuration in `ℝ^4` containing no 8-element
convex hole, hence `13 ≤ convexHoleThreshold 4 8`. -/
def FourDimEightHoleLowerBound : Prop :=
  ((13 : ℕ) : ENat) ≤ convexHoleThreshold 4 8

/-- Unconditional formal proof of `FourDimEightHoleLowerBound`. -/
theorem dim4Hole8LowerBound_proved : FourDimEightHoleLowerBound :=
  convexHoleThreshold_4_8_ge

/-- **4-Dimensional 9-Gon Lower Bound (`g^(4)(9) ≥ 15`)**:
there exists a 14-point general-position configuration in `ℝ^4` containing no
9-element subset in convex position, hence `15 ≤ erdosSzekeresThreshold 4 9`. -/
def FourDimNineGonLowerBound : Prop :=
  ((15 : ℕ) : ENat) ≤ erdosSzekeresThreshold 4 9

/-- Unconditional formal proof of `FourDimNineGonLowerBound`. -/
theorem dim4Gon9LowerBound_proved : FourDimNineGonLowerBound :=
  erdosSzekeresThreshold_4_9_ge

/-- **4-Dimensional 9-Hole Lower Bound (`h^(4)(9) ≥ 15`)**:
there exists a 14-point general-position configuration in `ℝ^4` containing no
9-element convex hole, hence `15 ≤ convexHoleThreshold 4 9`. -/
def FourDimNineHoleLowerBound : Prop :=
  ((15 : ℕ) : ENat) ≤ convexHoleThreshold 4 9

/-- Unconditional formal proof of `FourDimNineHoleLowerBound`. -/
theorem dim4Hole9LowerBound_proved : FourDimNineHoleLowerBound :=
  convexHoleThreshold_4_9_ge

/-- **Spatial 7-Hole Lower Bound (`h^(3)(7) ≥ 14`)**:
a 13-point general-position configuration in `ℝ^3` has no 7-element convex hole. -/
def SpatialSevenHoleLowerBound : Prop :=
  ((14 : ℕ) : ENat) ≤ convexHoleThreshold 3 7

/-- Unconditional formal proof of `SpatialSevenHoleLowerBound`. -/
theorem spatial7HoleLowerBound_proved : SpatialSevenHoleLowerBound :=
  convexHoleThreshold_3_7_ge_fourteen

/-! ## Open questions in the vein -/

/-- **4-Dimensional 9-Gon Stronger Lower Bound (`g^(4)(9) ≥ 16`)**:
Does there exist a 15-point general-position configuration in `ℝ^4` containing no
9-element subset in convex position? -/
def FourDimNineGonSixteenLowerBound : Prop :=
  ((16 : ℕ) : ENat) ≤ erdosSzekeresThreshold 4 9

end TruthMines.HigherDimErdosSzekeres
