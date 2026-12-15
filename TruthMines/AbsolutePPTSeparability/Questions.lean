import TruthMines.AbsolutePPTSeparability.Main

/-!
# Named Questions and Frontier for Absolutely PPT Quantum States

Registers for `#frontier` our unconditional Lean 4 resolutions of two open problems posed by
S. Arunachalam, N. Johnston, and V. Russo, *"Is Absolute Separability Determined by the Partial
Transpose?"*, *Quantum Inf. Comput.* **15** (2015), 0694–0720 (`arXiv:1405.5853v3`):

* `GeneralizedChoiMapsFailToDetectTwoQutritAPPT` (**proved**): every positive Cho–Kye–Lee
  generalized Choi map `Φ_{b, c}` satisfies `((id_3 ⊗ Φ_{b, c})(ρ)).PosSemidef` for every
  `ρ ∈ APPT_{3, 3}` (Arunachalam–Johnston–Russo 2015, Section 5.3 & Section 7).
* `AllDimensionWernerStatesAPPTCharacterization` (**proved**): for all `n ≥ 2` and `α : ℝ`,
  `IsAbsolutelyPPT (wernerState n α) ↔ -1 / ((n : ℝ) - 1) ≤ α ∧ α ≤ 1 / (n : ℝ)`
  (Arunachalam–Johnston–Russo 2015, Section 6.1, Theorem 5 & p. 13).
-/

set_option autoImplicit false

open scoped ComplexOrder

namespace TruthMines.AbsolutePPTSeparability

/-- **Arunachalam–Johnston–Russo Open Generalized Choi Map Problem (2015, §5.3 & §7)**:
Every positive Cho–Kye–Lee generalized Choi map `Φ_{b, c} : M_3(ℂ) → M_3(ℂ)` fails to detect
entanglement in any two-qutrit absolutely PPT state `ρ ∈ APPT_{3, 3}`, and the exposed curved
boundary `1 < b + c ∧ (b + c - 1)^2 = b * c` is non-empty. -/
def GeneralizedChoiMapsFailToDetectTwoQutritAPPT : Prop :=
  (∃ b c : ℝ, IsPositiveGeneralizedChoiParam b c ∧ 1 < b + c ∧ (b + c - 1) ^ 2 = b * c) ∧
  ∀ (b c : ℝ), IsPositiveGeneralizedChoiParam b c →
    ∀ ρ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ,
      IsAbsolutelyPPT ρ → (idTensorGeneralizedChoi b c ρ).PosSemidef

theorem generalizedChoiMapsFailToDetectTwoQutritAPPT_proved :
    GeneralizedChoiMapsFailToDetectTwoQutritAPPT :=
  ⟨exists_exposed_generalizedChoiParam,
   fun _ _ hbc _ hρ => twoQutrit_generalizedChoi_posSemidef_of_isAbsolutelyPPT hbc hρ⟩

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
