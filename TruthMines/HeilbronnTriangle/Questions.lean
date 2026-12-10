import TruthMines.Frontier
import TruthMines.HeilbronnTriangle.LowerBound
import TruthMines.HeilbronnTriangle.UnitDiskExactValues

/-! # Heilbronn triangle problem constructions and exact unit-disk values in the frontier registry -/

set_option autoImplicit false

namespace TruthMines.HeilbronnTriangle

/-- A fourteen-point set in the closed unit square has minimum triangle area equal to the
smallest positive root of `320t³ + 768t² − 60t + 1`. -/
@[open_question, search_keys "Heilbronn triangle problem" "Beyleveld" "Chappell" "14 points"]
def BeyleveldMinimum : Prop :=
  ∃ S : Finset Plane, S.card = 14 ∧ ↑S ⊆ unitSquare ∧ IsLeast (triangleAreas S) recordArea

theorem beyleveldMinimum_proved : BeyleveldMinimum := exists_configuration_minimum

/-- The exact five-point Heilbronn number of the closed unit disk (Erdős Problem #507) equals `√(50 - 10√5) / 8`,
attained by the inscribed regular pentagon. -/
@[open_question, search_keys "Heilbronn triangle problem" "Erdos Problem 507" "unit disk" "5 points"]
def UnitDiskHeilbronnFive : Prop :=
  diskHeilbronnNumber 5 = Real.sqrt (50 - 10 * Real.sqrt 5) / 8

theorem unitDiskHeilbronnFive_proved : UnitDiskHeilbronnFive := diskHeilbronnNumber_five

/-- The exact six-point Heilbronn number of the closed unit disk (Erdős Problem #507) equals `√3 / 4`, attained by the inscribed regular
hexagon. -/
@[open_question, search_keys "Heilbronn triangle problem" "Erdos Problem 507" "unit disk" "6 points"]
def UnitDiskHeilbronnSix : Prop :=
  diskHeilbronnNumber 6 = Real.sqrt 3 / 4

theorem unitDiskHeilbronnSix_proved : UnitDiskHeilbronnSix := diskHeilbronnNumber_six

end TruthMines.HeilbronnTriangle
