import TruthMines.Frontier
import TruthMines.LinearAlternatingPseudoRotations.Main

/-! # How many non-alternating labels a pseudo-rotation with `q` alternating labels needs -/

namespace TruthMines.LinearAlternatingPseudoRotations

/-- Çineli–Ginzburg–Gürel, Remark 6.4 (`arXiv:2611.17542v1`): how small can `|X|` be for a
normalized ultra-formal pseudo-rotation with `|Y| = q`? Their construction uses
`|X| = 2((q + 1)^q - 1)`. This proposition asks whether a linear number suffices. -/
@[open_question, search_keys "ultra-formal pseudo-rotation" "Hofer–Zehnder conjecture for Reeb flows" "alternating orbits"]
def LinearlyManyNonAlternatingLabelsSuffice : Prop :=
  ∃ C : ℕ, ∀ q : ℕ, ∃ X Y : Finset ℝ,
    IsUltraFormalPseudoRotation X Y ∧ IsNormalized X Y ∧ Y.card = q ∧ X.card ≤ C * (q + 1)

theorem linearlyManyNonAlternatingLabelsSuffice_proved :
    LinearlyManyNonAlternatingLabelsSuffice := by
  refine ⟨15, fun q => ?_⟩
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · obtain ⟨X₀, huf₀, hX₀⟩ := exists_zero_alternating 4
    have hne : (X₀ ∪ ∅).Nonempty := by
      rw [Finset.union_empty]
      exact Finset.card_pos.mp (by omega)
    obtain ⟨X, Y, huf, hnorm, hXc, hYc, -⟩ := huf₀.exists_normalized hne
    exact ⟨X, Y, huf, hnorm, by simpa using hYc, by omega⟩
  · obtain ⟨X, Y, huf, hnorm, hXc, hYc, -⟩ :=
      exists_normalized_rankTwo_ultraFormalPseudoRotation (11 * q + 4) q hq le_rfl
    exact ⟨X, Y, huf, hnorm, hYc, by omega⟩

end TruthMines.LinearAlternatingPseudoRotations
