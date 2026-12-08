import TruthMines.Frontier
import TruthMines.HeilbronnTriangle.LowerBound

/-! # The fourteen-point Heilbronn construction in the frontier registry -/

set_option autoImplicit false

namespace TruthMines.HeilbronnTriangle

/-- A fourteen-point set in the closed unit square has minimum triangle area equal to the
smallest positive root of `320t³ + 768t² − 60t + 1`. -/
@[open_question, search_keys "Heilbronn triangle problem" "Beyleveld" "Chappell" "14 points"]
def BeyleveldMinimum : Prop :=
  ∃ S : Finset Plane, S.card = 14 ∧ ↑S ⊆ unitSquare ∧ IsLeast (triangleAreas S) recordArea

theorem beyleveldMinimum_proved : BeyleveldMinimum := exists_configuration_minimum

end TruthMines.HeilbronnTriangle
