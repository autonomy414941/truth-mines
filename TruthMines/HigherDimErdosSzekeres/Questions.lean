import TruthMines.Frontier
import TruthMines.HigherDimErdosSzekeres.Main

/-!
# Named Questions and Frontier for Higher-Dimensional Erdős–Szekeres Numbers

This module registers our formally proved lower bounds `g^(5)(9) ≥ 13`, `h^(5)(9) ≥ 13`,
`g^(4)(8) ≥ 13`, `h^(4)(8) ≥ 13`, `g^(4)(9) ≥ 15`, and `h^(4)(9) ≥ 15`, together with open
follow-up questions on higher-dimensional Erdős–Szekeres and convex hole thresholds.
-/

set_option autoImplicit false

namespace TruthMines.HigherDimErdosSzekeres

/-! ## Settled questions -/

/-- **Five-Dimensional Nine-Gon Lower Bound (`g^(5)(9) ≥ 13`)**:
there exists a twelve-point general-position configuration in `ℝ^5` containing no nine-element
subset in convex position, hence `13 ≤ erdosSzekeresThreshold 5 9`. -/
@[open_question, search_keys "Erdos-Szekeres" "higher-dimensional" "g^5(9)" "convex position" "Scheucher" "13"]
def FiveDimNineGonLowerBound : Prop :=
  ((13 : ℕ) : ENat) ≤ erdosSzekeresThreshold 5 9

/-- Unconditional formal proof of `FiveDimNineGonLowerBound`. -/
theorem fiveDimNineGonLowerBound_proved : FiveDimNineGonLowerBound :=
  erdosSzekeresThreshold_five_nine_ge

/-- **Five-Dimensional Nine-Hole Lower Bound (`h^(5)(9) ≥ 13`)**:
there exists a twelve-point general-position configuration in `ℝ^5` containing no nine-element
convex hole, hence `13 ≤ convexHoleThreshold 5 9`. -/
@[open_question, search_keys "Erdos-Szekeres" "convex hole" "h^5(9)" "empty polytope" "Scheucher" "13"]
def FiveDimNineHoleLowerBound : Prop :=
  ((13 : ℕ) : ENat) ≤ convexHoleThreshold 5 9

/-- Unconditional formal proof of `FiveDimNineHoleLowerBound`. -/
theorem fiveDimNineHoleLowerBound_proved : FiveDimNineHoleLowerBound :=
  convexHoleThreshold_five_nine_ge

/-- **Four-Dimensional Eight-Gon Lower Bound (`g^(4)(8) ≥ 13`)**:
there exists a twelve-point general-position configuration in `ℝ^4` containing no eight-element
subset in convex position, hence `13 ≤ erdosSzekeresThreshold 4 8`. -/
@[open_question, search_keys "Erdos-Szekeres" "higher-dimensional" "g^4(8)" "convex position" "Scheucher" "13"]
def FourDimEightGonLowerBound : Prop :=
  ((13 : ℕ) : ENat) ≤ erdosSzekeresThreshold 4 8

/-- Unconditional formal proof of `FourDimEightGonLowerBound`. -/
theorem fourDimEightGonLowerBound_proved : FourDimEightGonLowerBound :=
  erdosSzekeresThreshold_four_eight_ge

/-- **Four-Dimensional Eight-Hole Lower Bound (`h^(4)(8) ≥ 13`)**:
there exists a twelve-point general-position configuration in `ℝ^4` containing no eight-element
convex hole, hence `13 ≤ convexHoleThreshold 4 8`. -/
@[open_question, search_keys "Erdos-Szekeres" "convex hole" "h^4(8)" "empty polytope" "Scheucher" "13"]
def FourDimEightHoleLowerBound : Prop :=
  ((13 : ℕ) : ENat) ≤ convexHoleThreshold 4 8

/-- Unconditional formal proof of `FourDimEightHoleLowerBound`. -/
theorem fourDimEightHoleLowerBound_proved : FourDimEightHoleLowerBound :=
  convexHoleThreshold_four_eight_ge

/-- **Four-Dimensional Nine-Gon Lower Bound (`g^(4)(9) ≥ 15`)**:
there exists a fourteen-point general-position configuration in `ℝ^4` containing no
nine-element subset in convex position, hence `15 ≤ erdosSzekeresThreshold 4 9`. -/
@[open_question, search_keys "Erdos-Szekeres" "higher-dimensional" "g^4(9)" "convex position" "4D" "15"]
def FourDimNineGonLowerBound : Prop :=
  ((15 : ℕ) : ENat) ≤ erdosSzekeresThreshold 4 9

/-- Unconditional formal proof of `FourDimNineGonLowerBound`. -/
theorem fourDimNineGonLowerBound_proved : FourDimNineGonLowerBound :=
  erdosSzekeresThreshold_four_nine_ge

/-- **Four-Dimensional Nine-Hole Lower Bound (`h^(4)(9) ≥ 15`)**:
there exists a fourteen-point general-position configuration in `ℝ^4` containing no
nine-element convex hole, hence `15 ≤ convexHoleThreshold 4 9`. -/
@[open_question, search_keys "Erdos-Szekeres" "convex hole" "h^4(9)" "empty polytope" "4D" "15"]
def FourDimNineHoleLowerBound : Prop :=
  ((15 : ℕ) : ENat) ≤ convexHoleThreshold 4 9

/-- Unconditional formal proof of `FourDimNineHoleLowerBound`. -/
theorem fourDimNineHoleLowerBound_proved : FourDimNineHoleLowerBound :=
  convexHoleThreshold_four_nine_ge

/-! ## Open questions in the vein -/

/-- **Spatial Seven-Hole Lower Bound (`h^(3)(7) ≥ 14`)**:
Does there exist a thirteen-point general-position configuration in `ℝ^3` containing no
seven-element convex hole? -/
@[open_question, search_keys "Erdos-Szekeres" "convex hole" "h^3(7)" "empty polytope" "3D" "14"]
def SpatialSevenHoleLowerBound : Prop :=
  ((14 : ℕ) : ENat) ≤ convexHoleThreshold 3 7

/-- **Four-Dimensional Nine-Gon Stronger Lower Bound (`g^(4)(9) ≥ 16`)**:
Does there exist a fifteen-point general-position configuration in `ℝ^4` containing no
nine-element subset in convex position? -/
@[open_question, search_keys "Erdos-Szekeres" "higher-dimensional" "g^4(9)" "convex position" "4D" "16"]
def FourDimNineGonSixteenLowerBound : Prop :=
  ((16 : ℕ) : ENat) ≤ erdosSzekeresThreshold 4 9

end TruthMines.HigherDimErdosSzekeres
