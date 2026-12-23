module

public import Mathlib.Analysis.InnerProductSpace.StarOrder

/-!
# A quantitative target for the true vacuum spectral gap

The orthocomplement is the actual closed subspace of a complex Hilbert space. The
spectrum is Mathlib's real algebra spectrum, not a defined correlation-decay proxy.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The spectral bound tested against a dense family in the Hilbert space. -/
def DenseSpectralCriterion (T : H →L[ℂ] H) {ι : Type*} (q : ι → H) (r : ℝ) : Prop :=
  spectrum ℝ T ⊆ Set.Icc 0 r ↔
    ∀ i : ι, ∃ C : ℝ, ∀ n : ℕ, ‖inner ℂ (q i) ((T^n) (q i))‖ ≤ C * r^n

/-- Excitations are the orthogonal complement of the chosen vacuum vector. -/
abbrev vacuumOrthogonal (Ω : H) : Submodule ℂ H := (Submodule.span ℂ {Ω})ᗮ

/-- This canonical compression agrees with the true restriction for a symmetric
transfer fixing the vacuum; invariance is proved, not postulated. -/
def vacuumRestriction (T : H →L[ℂ] H) (Ω : H) : vacuumOrthogonal Ω →L[ℂ] vacuumOrthogonal Ω :=
  (vacuumOrthogonal Ω).orthogonalProjectionOnto ∘L T ∘L (vacuumOrthogonal Ω).subtypeL

/-- The target at a fixed positive temporal rate. The constants need not be uniform
over the channel, whereas the single rate r is common to the whole dense family. -/
def VacuumSpectralDecayCriterion (T : H →L[ℂ] H) (Ω : H) {ι : Type*}
    (q : ι → H) (r : ℝ) : Prop :=
  spectrum ℝ (vacuumRestriction T Ω) ⊆ Set.Icc 0 r ↔
    ∀ i : ι, ∃ C : ℝ, ∀ n : ℕ,
      ‖inner ℂ (q i) ((T^n) (q i)) - star (inner ℂ Ω (q i)) * inner ℂ Ω (q i)‖ ≤ C * r^n

end TruthMines.Core.OperatorTheory.OsterwalderSchrader
