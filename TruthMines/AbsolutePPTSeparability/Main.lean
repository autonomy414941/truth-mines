import TruthMines.AbsolutePPTSeparability.WernerStatesAPPT

/-!
# All-Dimension Characterization of Absolutely PPT Werner States

Main entry point for `TruthMines.AbsolutePPTSeparability`, resolving the all-dimension Werner state
open problem posed by S. Arunachalam, N. Johnston, and V. Russo, *"Is Absolute Separability
Determined by the Partial Transpose?"*, *Quantum Inf. Comput.* **15** (2015), 0694–0720
(`arXiv:1405.5853v3`, Section 6.1, Theorem 5 & p. 13 open question):

- **`wernerState_isAbsolutelyPPT_iff`** (`WernerStatesAPPT.lean`): for every dimension `n ≥ 2` and
  every `α : ℝ`, the `n ⊗ n` Werner operator
  `wernerState n α = (n^2 - n α)⁻¹ • (1 - α • swapMatrix n)` satisfies
  `IsAbsolutelyPPT (wernerState n α) ↔ -1 / ((n : ℝ) - 1) ≤ α ∧ α ≤ 1 / (n : ℝ)`.
- **`effect_partialTransposeB_bounds`** (`WernerProjectionPT.lean`): for every `n ≥ 2` and every
  bipartite Hermitian effect `0 ≤ P ≤ 1` on `ℂ^n ⊗ ℂ^n` with `Re Tr(P) ≤ n(n - 1) / 2`, both
  `((n - 1) / 2) • 1 + P^{Γ_B}` and `(n / 2) • 1 - P^{Γ_B}` are positive semidefinite.
-/

set_option autoImplicit false

namespace TruthMines.AbsolutePPTSeparability

/-- Explicit non-vacuity witness at the lower APPT boundary `α = -1 / (n - 1)` strictly outside the
previously proved `[-1 / n, 1 / n]` absolutely separable interval for every `n ≥ 3`. -/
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
