import TruthMines.AbsolutePPTSeparability.GeneralizedChoiMaps
import TruthMines.AbsolutePPTSeparability.WernerStatesAPPT

/-!
# Generalized Choi Maps and All-Dimension Werner States on Absolutely PPT Quantum States

Main entry point for `TruthMines.AbsolutePPTSeparability`, resolving two open problems of
S. Arunachalam, N. Johnston, and V. Russo, *"Is Absolute Separability Determined by the Partial
Transpose?"*, *Quantum Inf. Comput.* **15** (2015), 0694–0720 (`arXiv:1405.5853v3`):

1. **`twoQutrit_generalizedChoi_posSemidef_of_isAbsolutelyPPT`** (`GeneralizedChoiMaps.lean`,
   settling AJR Section 5.3, Figure 2, and Section 7 "Outlook"): every positive Cho–Kye–Lee
   generalized Choi map `Φ_{b, c} : M_3(ℂ) → M_3(ℂ)` (`IsPositiveGeneralizedChoiParam b c`,
   including the entire exposed curved region `(b + c - 1)^2 ≤ b * c`) fails to detect
   entanglement in any two-qutrit absolutely PPT state `ρ ∈ APPT_{3, 3}`:
   `((id_3 ⊗ Φ_{b, c})(ρ)).PosSemidef`.
2. **`wernerState_isAbsolutelyPPT_iff`** (`WernerStatesAPPT.lean`, settling AJR Section 6.1,
   Theorem 5 & p. 13 open question across all dimensions `n ≥ 2`): for every `n ≥ 2` and `α : ℝ`,
   the `n ⊗ n` Werner operator `wernerState n α = (n^2 - n α)⁻¹ • (1 - α • swapMatrix n)`
   satisfies `IsAbsolutelyPPT (wernerState n α) ↔ -1 / ((n : ℝ) - 1) ≤ α ∧ α ≤ 1 / (n : ℝ)`.
-/

set_option autoImplicit false

namespace TruthMines.AbsolutePPTSeparability

/-- Non-vacuity witness at the lower APPT boundary `α = -1 / (n - 1)` outside the previously proved
`[-1 / n, 1 / n]` absolutely separable interval for every `n ≥ 3`. -/
theorem wernerState_lowerBoundary_isAbsolutelyPPT {n : ℕ} (hn : 3 ≤ n) :
    IsAbsolutelyPPT (wernerState n (-1 / ((n : ℝ) - 1))) ∧
      -1 / ((n : ℝ) - 1) < -1 / (n : ℝ) := by
  have hn2 : 2 ≤ n := by omega
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  refine ⟨(wernerState_isAbsolutelyPPT_iff hn2 (-1 / ((n : ℝ) - 1))).mpr ⟨le_rfl, ?_⟩, ?_⟩
  · have h1 : -1 / ((n : ℝ) - 1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (by linarith)
    have h2 : 0 ≤ 1 / (n : ℝ) := div_nonneg (by norm_num) (by linarith)
    exact le_trans h1 h2
  · rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    linarith

end TruthMines.AbsolutePPTSeparability
