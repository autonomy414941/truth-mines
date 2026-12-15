import TruthMines.AbsolutePPTSeparability.Main

/-!
# Named Questions and Frontier for All-Dimension Absolutely PPT Werner States

Registers for `#frontier` our unconditional Lean 4 resolution of the all-dimension Werner state
open problem posed by S. Arunachalam, N. Johnston, and V. Russo, *"Is Absolute Separability
Determined by the Partial Transpose?"*, *Quantum Inf. Comput.* **15** (2015), 0694–0720
(`arXiv:1405.5853v3`, Section 6.1, Theorem 5 & p. 13):

* `AllDimensionWernerStatesAPPTCharacterization` (**proved**): for all `n ≥ 2` and `α : ℝ`,
  `IsAbsolutelyPPT (wernerState n α) ↔ -1 / ((n : ℝ) - 1) ≤ α ∧ α ≤ 1 / (n : ℝ)`.
-/

set_option autoImplicit false

namespace TruthMines.AbsolutePPTSeparability

/-- **Arunachalam–Johnston–Russo All-Dimension Werner State APPT Characterization (2015, §6.1)**:
For every local dimension `n ≥ 2` and every `α : ℝ`, the `n ⊗ n` Werner operator
`wernerState n α = (n^2 - n α)⁻¹ • (1 - α • swapMatrix n)` is absolutely PPT if and only if
`-1 / (n - 1) ≤ α ≤ 1 / n`. -/
def AllDimensionWernerStatesAPPTCharacterization : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ α : ℝ,
    IsAbsolutelyPPT (wernerState n α) ↔ -1 / ((n : ℝ) - 1) ≤ α ∧ α ≤ 1 / (n : ℝ)

theorem allDimensionWernerStatesAPPTCharacterization_proved :
    AllDimensionWernerStatesAPPTCharacterization :=
  fun _ hn α => wernerState_isAbsolutelyPPT_iff hn α

end TruthMines.AbsolutePPTSeparability
