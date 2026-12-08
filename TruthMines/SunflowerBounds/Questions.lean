import TruthMines.Frontier
import TruthMines.SunflowerBounds.Main

/-! # Rank-3 sunflower upper and lower bounds in the frontier registry -/

set_option autoImplicit false

namespace TruthMines.SunflowerBounds

/-- Five-petal rank-3 sunflower bounds `86 ≤ f(3, 5) ≤ 132`. -/
@[open_question, search_keys "sunflower lemma" "rank-3 sunflower" "five petals" "f(3, 5)"]
def RankThreeFivePetalSunflowerBounds : Prop :=
  (∃ F : Finset (Finset (Fin 22)), IsThreeUniform F ∧ IsSunflowerFree 5 F ∧ F.card = 86) ∧
  (∀ (α : Type) [DecidableEq α] (F : Finset (Finset α)),
    IsThreeUniform F → IsSunflowerFree 5 F → F.card ≤ 132)

theorem rankThreeFivePetalSunflowerBounds_proved : RankThreeFivePetalSunflowerBounds :=
  ⟨five_petal_witness_exists, fun _ _ _ h3 hSF => five_petal_upper_bound h3 hSF⟩

/-- Six-petal rank-3 sunflower upper bound `f(3, 6) ≤ 232`. -/
@[open_question, search_keys "sunflower lemma" "rank-3 sunflower" "six petals" "f(3, 6)"]
def RankThreeSixPetalSunflowerUpperBound : Prop :=
  ∀ (α : Type) [DecidableEq α] (F : Finset (Finset α)),
    IsThreeUniform F → IsSunflowerFree 6 F → F.card ≤ 232

theorem rankThreeSixPetalSunflowerUpperBound_proved : RankThreeSixPetalSunflowerUpperBound :=
  fun _ _ _ h3 hSF => six_petal_upper_bound h3 hSF

/-- Seven-petal rank-3 sunflower bounds `266 ≤ f(3, 7) ≤ 417`. -/
@[open_question, search_keys "sunflower lemma" "rank-3 sunflower" "seven petals" "f(3, 7)"]
def RankThreeSevenPetalSunflowerBounds : Prop :=
  (∃ F : Finset (Finset (Fin 44)), IsThreeUniform F ∧ IsSunflowerFree 7 F ∧ F.card = 266) ∧
  (∀ (α : Type) [DecidableEq α] (F : Finset (Finset α)),
    IsThreeUniform F → IsSunflowerFree 7 F → F.card ≤ 417)

theorem rankThreeSevenPetalSunflowerBounds_proved : RankThreeSevenPetalSunflowerBounds :=
  ⟨seven_petal_witness_exists, fun _ _ _ h3 hSF => seven_petal_upper_bound h3 hSF⟩

end TruthMines.SunflowerBounds
