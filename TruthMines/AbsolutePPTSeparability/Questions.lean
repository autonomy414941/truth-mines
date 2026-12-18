import TruthMines.AbsolutePPTSeparability.Main

/-!
# Named Questions and Frontier for Absolutely PPT Quantum States

Registers our unconditional Lean 4 results addressing open problems posed by S. Arunachalam,
N. Johnston, and V. Russo, *"Is Absolute Separability Determined by the Partial Transpose?"*,
*Quantum Inf. Comput.* **15**(7&8) (2015), 0694–0720 (`arXiv:1405.5853v3`):

* `AllDimensionWernerStatesAPPTCharacterization` (**proved**, Section 6.1, Theorem 5 & p. 13):
  for all `n ≥ 2` and `α : ℝ`,
  `IsAbsolutelyPPT (wernerState n α) ↔ -1 / ((n : ℝ) - 1) ≤ α ∧ α ≤ 1 / (n : ℝ)`.
* `AllDimensionTraceNormCovarianceMatrixAPPTNonDetection` (**proved**, partial progress on
  Section 7): for all `m, n ≥ 2`, every absolutely PPT state `ρ` on `ℂ^m ⊗ ℂ^n`, and all finite
  Hilbert–Schmidt orthonormal Hermitian observable families `A` and `B`, the
  Gittsovich–Gühne–Hyllus–Eisert trace-norm Covariance Matrix Criterion
  (`arXiv:0803.0757v3`, Proposition IV.2, Eq. (42))
  `‖C(ρ, A, B)‖_Tr^2 ≤ (1 - Tr(ρ_A^2)) (1 - Tr(ρ_B^2))` holds unconditionally. The full
  block-matrix Covariance Matrix Criterion (`γ(ρ) ≥ κ_A ⊕ κ_B`, Proposition III.1) and its
  locally filtered strengthenings remain open on APPT states for `m, n ≥ 3`.
* `AllDimensionWernerAPPTAbsoluteTwoBoseExtendibility` (**proved**, partial progress on Section 7
  across the full Section 6.1 APPT Werner family): for all `n ≥ 2` and `α : ℝ`, every absolutely
  PPT Werner state `wernerState n α` (including the open Section 6.1 interval
  `[-1 / (n - 1), -1 / n)` for `n ≥ 3`) is absolutely two-copy Bose-symmetric extendible
  (`IsAbsolutelyTwoBoseExtendible`, `[DPS04]` Section II, Eq. (3)).
* `AllDimensionSingularAPPTAbsoluteTwoBoseExtendibility` (**proved**, partial progress on
  Section 7 across the full singular boundary of `APPT_{m, n}`): for all `m, n ≥ 2`, every
  singular (`ρ.det = 0`) absolutely PPT state `ρ` on `ℂ^m ⊗ ℂ^n` is absolutely two-copy
  Bose-symmetric extendible (`IsAbsolutelyTwoBoseExtendible ρ`). General interior full-rank
  non-Werner APPT states (`m, n ≥ 3`), PPT-constrained `[DPS04]` extensions (`k ≥ 2`), and higher
  `k ≥ 3` Bose-symmetric extensions on APPT states remain open.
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

/-- **All-Dimension Trace-Norm Covariance Matrix Criterion Non-Detection on APPT States**
(partial progress on Arunachalam–Johnston–Russo 2015, §7, `arXiv:1405.5853v3`, for the trace-norm
consequence in Gittsovich–Gühne–Hyllus–Eisert 2008, `arXiv:0803.0757v3`, Proposition IV.2, Eq. (42)):
For every pair of local dimensions `m, n ≥ 2`, every absolutely PPT state `ρ` on `ℂ^m ⊗ ℂ^n`,
and all finite Hilbert–Schmidt orthonormal Hermitian observable families
`A : Fin kA → Matrix (Fin m) (Fin m) ℂ` and `B : Fin kB → Matrix (Fin n) (Fin n) ℂ`,
`‖C(ρ, A, B)‖_Tr^2 ≤ (1 - Tr(ρ_A^2)) (1 - Tr(ρ_B^2))`. -/
def AllDimensionTraceNormCovarianceMatrixAPPTNonDetection : Prop :=
  ∀ {m n : ℕ}, 2 ≤ m → 2 ≤ n →
    ∀ {kA kB : ℕ} {ρ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ},
      IsAbsolutelyPPT ρ →
      ∀ {A : Fin kA → Matrix (Fin m) (Fin m) ℂ} {B : Fin kB → Matrix (Fin n) (Fin n) ℂ},
        IsOrthonormalHermitianFamily A → IsOrthonormalHermitianFamily B →
        (nuclearNorm (crossCovarianceMatrix ρ A B)) ^ 2 ≤
          (1 - (partialTraceB ρ * partialTraceB ρ).trace.re) *
            (1 - (partialTraceA ρ * partialTraceA ρ).trace.re)

theorem allDimensionTraceNormCovarianceMatrixAPPTNonDetection_proved :
    AllDimensionTraceNormCovarianceMatrixAPPTNonDetection := by
  intro _ _ hm hn _ _ _ hρ _ _ hA hB
  exact nuclearNorm_crossCovarianceMatrix_sq_le_of_isAbsolutelyPPT hm hn hρ hA hB

/-- **All-Dimension Absolute Two-Copy Bose-Symmetric Extendibility of APPT Werner States**
(partial progress on Arunachalam–Johnston–Russo 2015, §7, `arXiv:1405.5853v3`, across the full §6.1
APPT Werner family for the two-copy Bose-symmetric extension criterion of Doherty–Parrilo–Spedalieri
2004, `arXiv:quant-ph/0310075`, §II, Eq. (3)):
For every local dimension `n ≥ 2` and every `α : ℝ`, if `wernerState n α` is absolutely PPT, then
`wernerState n α` is absolutely two-copy Bose-symmetric extendible (`U (wernerState n α) Uᴴ`
admits a two-copy Bose-symmetric extension for every `U ∈ U(n × n)`). -/
def AllDimensionWernerAPPTAbsoluteTwoBoseExtendibility : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ {α : ℝ},
    IsAbsolutelyPPT (wernerState n α) → IsAbsolutelyTwoBoseExtendible (wernerState n α)

theorem allDimensionWernerAPPTAbsoluteTwoBoseExtendibility_proved :
    AllDimensionWernerAPPTAbsoluteTwoBoseExtendibility :=
  fun {_} hn {_} hρ => wernerState_isAbsolutelyTwoBoseExtendible_of_isAbsolutelyPPT hn hρ

/-- **All-Dimension Boundary (Singular) APPT Absolute Two-Copy Bose-Symmetric Extendibility**
(partial progress on Arunachalam–Johnston–Russo 2015, §7, `arXiv:1405.5853v3`, across all boundary
singular absolutely PPT states for Doherty–Parrilo–Spedalieri 2004, `arXiv:quant-ph/0310075`, §II,
Eq. (3)):
For every pair of local dimensions `m, n ≥ 2`, every singular (`ρ.det = 0`) absolutely PPT state `ρ`
on `ℂ^m ⊗ ℂ^n` is absolutely two-copy Bose-symmetric extendible (`U ρ Uᴴ` admits a two-copy
Bose-symmetric extension for every `U ∈ U(m × n)`). -/
def AllDimensionSingularAPPTAbsoluteTwoBoseExtendibility : Prop :=
  ∀ {m n : ℕ}, 2 ≤ m → 2 ≤ n →
    ∀ {ρ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ},
      IsAbsolutelyPPT ρ → ρ.det = 0 → IsAbsolutelyTwoBoseExtendible ρ

theorem allDimensionSingularAPPTAbsoluteTwoBoseExtendibility_proved :
    AllDimensionSingularAPPTAbsoluteTwoBoseExtendibility :=
  fun {_ _} hm hn {_} hρ hdet =>
    isAbsolutelyTwoBoseExtendible_of_isAbsolutelyPPT_of_det_eq_zero hm hn hρ hdet

end TruthMines.AbsolutePPTSeparability
