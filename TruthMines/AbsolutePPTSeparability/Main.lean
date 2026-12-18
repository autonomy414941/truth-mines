import TruthMines.AbsolutePPTSeparability.WernerStatesAPPT
import TruthMines.AbsolutePPTSeparability.CovarianceMatrixAPPT
import TruthMines.AbsolutePPTSeparability.SymmetricExtensionAPPT

/-!
# Absolutely PPT Quantum States: Werner Characterization, Covariance Matrix Non-Detection, and Two-Copy Bose-Symmetric Extensions

Main entry point for `TruthMines.AbsolutePPTSeparability`, addressing open problems from
S. Arunachalam, N. Johnston, and V. Russo, *"Is Absolute Separability Determined by the Partial
Transpose?"*, *Quantum Inf. Comput.* **15**(7&8) (2015), 0694–0720 (`arXiv:1405.5853v3`):

1. **All-Dimension Werner State APPT Characterization** (resolved; `arXiv:1405.5853v3`,
   Section 6.1, Theorem 5 & p. 13):
   - **`wernerState_isAbsolutelyPPT_iff`** (`WernerStatesAPPT.lean`): for every dimension `n ≥ 2`
     and every `α : ℝ`, the `n ⊗ n` Werner operator
     `wernerState n α = (n^2 - n α)⁻¹ • (1 - α • swapMatrix n)` satisfies
     `IsAbsolutelyPPT (wernerState n α) ↔ -1 / ((n : ℝ) - 1) ≤ α ∧ α ≤ 1 / (n : ℝ)`.
   - **`effect_partialTransposeB_bounds`** (`WernerProjectionPT.lean`): sharp partial-transpose
     operator bounds for sub-antisymmetric-rank bipartite Hermitian effects.

2. **All-Dimension Trace-Norm Covariance Matrix Criterion Non-Detection on Absolutely PPT States**
   (partial progress on `arXiv:1405.5853v3`, Section 7, for O. Gittsovich, O. Gühne, P. Hyllus,
   and J. Eisert, *Phys. Rev. A* **78**, 052319 (2008), `arXiv:0803.0757v3`, Proposition IV.2,
   Eq. (42)):
   - **`nuclearNorm_crossCovarianceMatrix_sq_le_of_isAbsolutelyPPT`** (`CovarianceMatrixAPPT.lean`):
     for every `m, n ≥ 2`, every absolutely PPT state `ρ` on `ℂ^m ⊗ ℂ^n`, and all finite
     Hilbert–Schmidt orthonormal Hermitian observable families `A` and `B`,
     `‖C(ρ, A, B)‖_Tr^2 ≤ (1 - Tr(ρ_A^2)) (1 - Tr(ρ_B^2))`. The full block-matrix CMC
     (`γ(ρ) ≥ κ_A ⊕ κ_B`, Proposition III.1) and its locally filtered strengthenings remain open.
   - **`nuclearNorm_crossCovarianceMatrix_sq_le_of_isSeparableState`**
     (`LegendreCovarianceWitness.lean`): soundness of the trace-norm Covariance Matrix Criterion on
     all separable states across all dimensions `m, n ≥ 1`.
   - **`bellState_violates_covarianceMatrixCriterion`** (`TwoQubitCovariancePPT.lean`): explicit
     non-vacuity witness showing the 2-qubit Bell state achieves `‖C‖_Tr^2 = 9 / 4 > 1 / 4`.

3. **All-Dimension Absolute Two-Copy Bose-Symmetric Extendibility of APPT Werner States**
   (partial progress on `arXiv:1405.5853v3`, Section 7, across the Section 6.1 APPT Werner family
   for the bare `(1, 2)` two-copy Bose-symmetric extension criterion of M. Navascués, M. Owari,
   and M. B. Plenio, *Phys. Rev. A* **80**, 052306 (2009), `arXiv:0906.2731`, Definition 1 — the
   base non-PPT Bose-symmetric extension condition of A. C. Doherty, P. A. Parrilo, and
   F. M. Spedalieri, *Phys. Rev. A* **69**, 022308 (2004), `arXiv:quant-ph/0308032`, Section II,
   Eqs. (5)–(6)):
   - **`wernerState_isAbsolutelyTwoBoseExtendible_of_isAbsolutelyPPT`** and
     **`three_by_three_affine_bose_posSemidef`** (`SymmetricExtensionAPPT.lean`): for every
     `n ≥ 2` and every `α : ℝ` with `IsAbsolutelyPPT (wernerState n α)` (i.e.,
     `-1 / (n - 1) ≤ α ≤ 1 / n`, including the unresolved subinterval
     `[-1 / (n - 1), -n / (n^2 - 2))` for `n ≥ 3` outside the Gurvits–Barnum separable ball
     `[-n / (n^2 - 2), 1 / n]`), every global unitary conjugate `U (wernerState n α) Uᴴ`
     (`U ∈ U(n × n)`) admits an explicit two-copy Bose-symmetric extension.
   - General full-rank non-Werner APPT states for `m, n ≥ 3`, PPT-constrained symmetric extensions
     (adjoining `[DPS04]` Eqs. (7)–(8), `k ≥ 2`), higher `k ≥ 3` Bose-symmetric extensions on APPT
     states, and absolute separability of `wernerState n α` on `[-1 / (n - 1), -n / (n^2 - 2))` for
     `n ≥ 3` remain open.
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

/-- Explicit non-vacuity witness combining an APPT state strictly outside the known absolutely
separable Werner interval (`wernerState n (-1 / (n - 1))` for `n ≥ 3`) with unconditional
satisfaction of the Gittsovich–Gühne–Hyllus–Eisert trace-norm Covariance Matrix Criterion across all
orthonormal Hermitian observable families. -/
theorem wernerState_lowerBoundary_satisfies_covarianceMatrixCriterion
    {κA κB : Type*} [Fintype κA] [DecidableEq κA] [Fintype κB] [DecidableEq κB]
    {n : ℕ} (hn : 3 ≤ n)
    {A : κA → Matrix (Fin n) (Fin n) ℂ} {B : κB → Matrix (Fin n) (Fin n) ℂ}
    (hA : IsOrthonormalHermitianFamily A) (hB : IsOrthonormalHermitianFamily B) :
    let ρ := wernerState n (-1 / ((n : ℝ) - 1))
    IsAbsolutelyPPT ρ ∧
      (nuclearNorm (crossCovarianceMatrix ρ A B)) ^ 2 ≤
        (1 - (partialTraceB ρ * partialTraceB ρ).trace.re) *
          (1 - (partialTraceA ρ * partialTraceA ρ).trace.re) := by
  intro ρ
  have hW := (wernerState_lowerBoundary_isAbsolutelyPPT hn).1
  have hn2 : 2 ≤ n := by omega
  exact ⟨hW, nuclearNorm_crossCovarianceMatrix_sq_le_of_isAbsolutelyPPT hn2 hn2 hW hA hB⟩

/-- Endpoint non-vacuity example instantiating `wernerState_isAbsolutelyTwoBoseExtendible_of_isAbsolutelyPPT`
at the lower APPT Werner boundary `α = -1 / (n - 1)` for `n ≥ 3`, strictly outside the
Gurvits–Barnum separable-ball interval `[-n / (n^2 - 2), 1 / n]`. -/
theorem wernerState_lowerBoundary_isAbsolutelyTwoBoseExtendible {n : ℕ} (hn : 3 ≤ n) :
    let ρ := wernerState n (-1 / ((n : ℝ) - 1))
    IsAbsolutelyPPT ρ ∧ IsAbsolutelyTwoBoseExtendible ρ ∧
      -1 / ((n : ℝ) - 1) < -(n : ℝ) / ((n : ℝ) ^ 2 - 2) := by
  intro ρ
  have hAPPT := (wernerState_lowerBoundary_isAbsolutelyPPT hn).1
  have hn2 : 2 ≤ n := by omega
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  refine ⟨hAPPT, wernerState_isAbsolutelyTwoBoseExtendible_of_isAbsolutelyPPT hn2 hAPPT, ?_⟩
  rw [div_lt_div_iff₀ (by linarith) (by nlinarith)]
  nlinarith

end TruthMines.AbsolutePPTSeparability
