import TruthMines.Frontier
import TruthMines.SunflowerBounds.IteratedBounds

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

/-- Explicit upper bounds at all depths and a strict improvement from eleven petals on. -/
@[open_question, search_keys "rank-3 sunflower" "sunflower-free triples" "maximum matching" "Axante"]
def RankThreeIteratedSunflowerBounds : Prop :=
  ∀ D : ℕ, 4 ≤ D →
    (∀ (α : Type) [DecidableEq α] (F : Finset (Finset α)),
      IsThreeUniform F → IsSunflowerFree (D + 1) F →
      (∀ k, F.card ≤ iteratedUpperBound D k) ∧
      (∀ n, D ≤ n * n → 4 * F.card ≤ D ^ 2 * (6 * D + 6 + 7 * n))) ∧
    (10 ≤ D → iteratedUpperBound D 1 < sunflowerUpperBound D ∧
      iteratedUpperBound D 1 < D * (3 * sunflowerH D + sunflowerG D - 1) / 2)

theorem rankThreeIteratedSunflowerBounds_proved : RankThreeIteratedSunflowerBounds :=
  fun _ hD => ⟨fun _ _ _ h3 hf => ⟨iterated_sunflower_bound hD h3 hf,
    fun _ hn => square_root_sunflower_bound hD h3 hf hn⟩,
    fun hd => ⟨iteratedUpperBound_lt_sunflowerUpperBound hd, iteratedUpperBound_lt_axante hd⟩⟩

/-- Comparisons in the module README, in the order (Axante et al., earlier
repository bound, iterated bound). The parameter D is the petal count minus one. -/
theorem iterated_bound_values :
    let bounds := fun D k => (D * (3 * sunflowerH D + sunflowerG D - 1) / 2,
      sunflowerUpperBound D, iteratedUpperBound D k)
    bounds 10 1 = (2120, 1888, 1885) ∧
    bounds 11 1 = (2706, 2443, 2415) ∧
    bounds 12 1 = (3630, 3292, 3187) ∧
    bounds 20 1 = (16490, 15546, 14162) ∧
    bounds 50 2 = (253100, 247188, 208545) ∧
    bounds 100 2 = (2012450, 1988726, 1617951) ∧
    bounds 1000 4 = (2001249500, 1998874751, 1536814908) := by
  decide

end TruthMines.SunflowerBounds
