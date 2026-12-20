module

public import TruthMines.SevenQuadratics.Replacement
public import TruthMines.SevenQuadratics.Witness

/-! The seven-variable case of Green’s Problem 99(i). See README.md for the argument. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.SevenQuadratics

/-- Green's Problem 99(i). Progression discrepancy suffices, uniformly in the level. -/
theorem seven_variables (Q : Form) (hQ : Q.Generic) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (X : ℕ), 0 < X → ∀ A ⊆ interval X,
      UniformAP A X δ → ∀ n : ℤ,
        |(reps Q A n : ℝ) - ((A.card : ℝ) / X) ^ 7 * reps Q (interval X) n| ≤
          ε * (X : ℝ) ^ 5 := by
  obtain ⟨δ,hδ,hd⟩ := one_cancellation Q hQ (show 0 < ε/7 by positivity)
  refine ⟨δ/2,by positivity,?_⟩
  intro X hx A hA hu n
  have : NeZero X := ⟨hx.ne'⟩
  have he : SingleError Q X A n (ε/7 * (X:ℝ)^5) :=
    fun _ _ _ hb hi ↦ hd hb (cancels_bal hu hb hi) n
  exact (replace_all hA he).trans (le_of_eq (by ring))

end TruthMines.SevenQuadratics
