module

public import TruthMines.Results.AbsolutePPTSeparability.LegendreCovarianceWitness
public import TruthMines.Results.AbsolutePPTSeparability.TwoQubitCovariancePPT

/-!
# All-Dimension Non-Detection of Absolutely PPT States by the Trace-Norm Covariance Matrix Criterion

Provides partial progress on the covariance-matrix open question posed in Section 7 (Outlook) of
S. Arunachalam, N. Johnston, and V. Russo, *"Is Absolute Separability Determined by the Partial
Transpose?"*, *Quantum Information & Computation* **15**(7&8), 0694–0720 (2015),
`arXiv:1405.5853v3`:

> "For instance, are there other separability criteria that can be shown to be incapable of
> detecting entanglement in absolutely PPT states? There are separability criteria such as those
> based on covariance matrices [55] and symmetric extensions [56] for which we still do not know
> the answer."

Here [55] is O. Gittsovich, O. Gühne, P. Hyllus, and J. Eisert, *"Unifying several separability
conditions using the covariance matrix criterion"*, *Phys. Rev. A* **78**, 052319 (2008),
`arXiv:0803.0757v3`. We prove unconditionally
(`nuclearNorm_crossCovarianceMatrix_sq_le_of_isAbsolutelyPPT`) that every absolutely PPT state `ρ`
on `ℂ^m ⊗ ℂ^n` (`m, n ≥ 2`) satisfies the **trace-norm Covariance Matrix Criterion**
(`arXiv:0803.0757v3`, Proposition IV.2, Eq. (42)):

`‖C(ρ, A, B)‖_Tr^2 ≤ (1 - Tr(ρ_A^2)) · (1 - Tr(ρ_B^2))`

for all finite Hilbert–Schmidt orthonormal Hermitian observable families `A` and `B`. This strictly
strengthens Theorem 1 of `arXiv:1405.5853v3` (realignment/CCNR non-detection on APPT states). The
full block-matrix Covariance Matrix Criterion `γ(ρ) ≥ κ_A ⊕ κ_B` (`arXiv:0803.0757v3`,
Proposition III.1) and its locally filtered strengthenings are not formalized here and remain open
on APPT states for `m, n ≥ 3`.

## Proof Architecture

1. **Zero-loss Legendre witness family** (`LegendreCovarianceWitness.lean`):
   Performing singular-value basis rotation (`exists_orthonormal_diag_sum_eq_nuclearNorm`),
   shifting by the traceless reduced states `X_A = ρ_A - I_m / m` and `X_B = ρ_B - I_n / n`, and
   introducing a Legendre scale `α > 0` constructs a family of block-positive Hermitian operators
   `W(α) = cmcLegendreWitness α X_A X_B A' B'` whose nonnegativity on `ρ` for all `α > 0`
   recovers Eq. (42) with zero algebraic loss.
2. **All dimensions `(m, n) ≠ (2, 2)` via Frobenius witness cap**
   (`FrobeniusWitnessBound.lean`, `cmcLegendreWitness_frobenius_le_three`):
   For `2 ≤ m ≤ n` with `(m, n) ≠ (2, 2)`, orthogonal decomposition of `W(α)` into `(A'_s)_0 ⊗ (B'_s)_0`,
   `U_A ⊗ I_n`, `I_m ⊗ U_B`, and `I_{mn}` together with the inequality `m + 3 ≤ 2 n` (which implies
   `2 (m - 1) (n - 1) ≥ m^2 - 1`) yields `m n Tr(W(α)^2) ≤ 3 (Tr W(α))^2`, whence `Tr(ρ W(α)) ≥ 0`
   on every absolutely PPT state (`trace_mul_nonneg_of_isAbsolutelyPPT_of_frobenius_le`). The
   `n < m` case follows by bipartite subsystem swap (`swapBipartite`).
3. **Internal `2 ⊗ 2` step via exact rank-1 + PT-rank-1 decomposition**
   (`TwoQubitCovariancePPT.lean`, `twoQubit_nuclearNorm_crossCovarianceMatrix_sq_le_of_isPPT`):
   Although `m = n = 2` is already classically covered by Horodecki's PPT = separable theorem, the
   Frobenius condition `m + 3 ≤ 2 n` fails at `(2, 2)`. To keep the theorem uniform over all
   `m, n ≥ 2` without importing Horodecki's theorem, `W(α)` for the orthonormal Pauli basis is
   decomposed directly as `|ψ_P⟩⟨ψ_P| + (|ψ_Q⟩⟨ψ_Q|)^{Γ_B}`, proving Eq. (42) for all `2 ⊗ 2`
   PPT states via 3D singular-value decomposition and `O(3)` Pauli reflection/unitary
   implementation.
-/

set_option autoImplicit false

@[expose] public section

open scoped BigOperators Matrix ComplexOrder

open TruthMines.Core.InformationTheory.Quantum

namespace TruthMines.Results.AbsolutePPTSeparability

/-- Every absolutely PPT state is in particular PPT (evaluating at `U = 1 ∈ U(α × β)`). -/
theorem isPPT_of_isAbsolutelyPPT {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsAbsolutelyPPT ρ) : IsPPT ρ := by
  have h1 := hρ.2 1 (Submonoid.one_mem _)
  simpa [unitaryConj] using h1

private theorem diag_sum_sq_le_of_isAbsolutelyPPT_le
    {ι : Type*} [Fintype ι] [DecidableEq ι] {m n : ℕ}
    (hm : 2 ≤ m) (hmn : m ≤ n) (hne22 : ¬ (m = 2 ∧ n = 2))
    {ρ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ} (hρ : IsAbsolutelyPPT ρ)
    {A : ι → Matrix (Fin m) (Fin m) ℂ} {B : ι → Matrix (Fin n) (Fin n) ℂ}
    (hA : IsOrthonormalHermitianFamily A) (hB : IsOrthonormalHermitianFamily B)
    (hS_nn : 0 ≤ ∑ s : ι, crossCovarianceMatrix ρ A B s s) :
    (∑ s : ι, crossCovarianceMatrix ρ A B s s) ^ 2 ≤
      (1 - (partialTraceRight ρ * partialTraceRight ρ).trace.re) *
        (1 - (partialTraceLeft ρ * partialTraceLeft ρ).trace.re) := by
  have hm1 : 1 ≤ m := by omega
  have hn2 : 2 ≤ n := le_trans hm hmn
  have hn1 : 1 ≤ n := by omega
  have hXA_h : (tracelessPart (partialTraceRight ρ)).IsHermitian :=
    tracelessPart_isHermitian (isHermitian_partialTraceRight hρ.1.1.isHermitian)
  have hXA_0 : (tracelessPart (partialTraceRight ρ)).trace = 0 :=
    tracelessPart_trace_eq_zero hm1 (isHermitian_partialTraceRight hρ.1.1.isHermitian)
  have hXB_h : (tracelessPart (partialTraceLeft ρ)).IsHermitian :=
    tracelessPart_isHermitian (isHermitian_partialTraceLeft hρ.1.1.isHermitian)
  have hXB_0 : (tracelessPart (partialTraceLeft ρ)).trace = 0 :=
    tracelessPart_trace_eq_zero hn1 (isHermitian_partialTraceLeft hρ.1.1.isHermitian)
  refine diag_sum_sq_le_of_cmcLegendreWitness_nonneg hm1 hn1 hρ.1 hA hB ?_ hS_nn
  intro α hα
  rcases cmcLegendreWitness_frobenius_le_three hm hmn hne22 hα hXA_h hXA_0 hXB_h hXB_0 hA hB
    with ⟨hW_pos, hW_frob⟩
  exact trace_mul_nonneg_of_isAbsolutelyPPT_of_frobenius_le hm hn2 hρ
    (cmcLegendreWitness_isHermitian α hXA_h hXB_h hA.1 hB.1) hW_pos hW_frob

/-- **All-Dimension Trace-Norm Covariance Matrix Criterion Non-Detection Theorem for Absolutely PPT
States** (partial progress on the covariance-matrix open question in S. Arunachalam, N. Johnston,
and V. Russo, *Quantum Inf. Comput.* **15**(7&8), 0694–0720 (2015), `arXiv:1405.5853v3`, Section 7):
for every pair of local dimensions `m, n ≥ 2`, every absolutely PPT state `ρ` on `ℂ^m ⊗ ℂ^n`,
and all finite Hilbert–Schmidt orthonormal Hermitian observable families `A` and `B`, the
Gittsovich–Gühne–Hyllus–Eisert trace-norm consequence (`arXiv:0803.0757v3`, Proposition IV.2,
Eq. (42)) holds: `‖C(ρ, A, B)‖_Tr^2 ≤ (1 - Tr(ρ_A^2)) (1 - Tr(ρ_B^2))`. -/
theorem nuclearNorm_crossCovarianceMatrix_sq_le_of_isAbsolutelyPPT
    {κA κB : Type*} [Fintype κA] [DecidableEq κA] [Fintype κB] [DecidableEq κB]
    {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {ρ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ} (hρ : IsAbsolutelyPPT ρ)
    {A : κA → Matrix (Fin m) (Fin m) ℂ} {B : κB → Matrix (Fin n) (Fin n) ℂ}
    (hA : IsOrthonormalHermitianFamily A) (hB : IsOrthonormalHermitianFamily B) :
    (nuclearNorm (crossCovarianceMatrix ρ A B)) ^ 2 ≤
      (1 - (partialTraceRight ρ * partialTraceRight ρ).trace.re) *
        (1 - (partialTraceLeft ρ * partialTraceLeft ρ).trace.re) := by
  by_cases h22 : m = 2 ∧ n = 2
  · obtain ⟨rfl, rfl⟩ := h22
    exact twoQubit_nuclearNorm_crossCovarianceMatrix_sq_le_of_isPPT
      hρ.1 (isPPT_of_isAbsolutelyPPT hρ) hA hB
  · rcases exists_orthonormal_diag_sum_eq_nuclearNorm ρ hA hB with ⟨S, A', B', hA', hB', hnorm⟩
    have hS_nn : 0 ≤ ∑ s : ↥S, crossCovarianceMatrix ρ A' B' s s := by
      rw [← hnorm]; exact nuclearNorm_nonneg _
    rw [hnorm]
    by_cases hmn : m ≤ n
    · exact diag_sum_sq_le_of_isAbsolutelyPPT_le hm hmn h22 hρ hA' hB' hS_nn
    · have hnm : n ≤ m := by omega
      have hne_nm : ¬ (n = 2 ∧ m = 2) := by omega
      have hdiag_swap : (∑ s : ↥S, crossCovarianceMatrix ρ A' B' s s) =
          ∑ s : ↥S, crossCovarianceMatrix (swapBipartite ρ) B' A' s s := by
        refine Finset.sum_congr rfl fun s _ => ?_
        have h1 := congrFun (congrFun (crossCovarianceMatrix_swapBipartite ρ A' B') s) s
        simpa [Matrix.transpose_apply] using h1.symm
      rw [hdiag_swap]
      have hS_swap_nn : 0 ≤ ∑ s : ↥S, crossCovarianceMatrix (swapBipartite ρ) B' A' s s := by
        rwa [← hdiag_swap]
      have hswap := diag_sum_sq_le_of_isAbsolutelyPPT_le hn hnm hne_nm
        (isAbsolutelyPPT_swapBipartite hρ) hB' hA' hS_swap_nn
      rw [partialTraceRight_swapBipartite, partialTraceLeft_swapBipartite, mul_comm] at hswap
      exact hswap

/-- Direct non-detection form: no finite orthonormal Hermitian observable pair `(A, B)` can witness
entanglement of an absolutely PPT state `ρ` (`m, n ≥ 2`) via violation of the trace-norm Covariance
Matrix Criterion. -/
theorem not_covarianceMatrixCriterion_violation_of_isAbsolutelyPPT
    {κA κB : Type*} [Fintype κA] [DecidableEq κA] [Fintype κB] [DecidableEq κB]
    {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {ρ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ} (hρ : IsAbsolutelyPPT ρ)
    {A : κA → Matrix (Fin m) (Fin m) ℂ} {B : κB → Matrix (Fin n) (Fin n) ℂ}
    (hA : IsOrthonormalHermitianFamily A) (hB : IsOrthonormalHermitianFamily B) :
    ¬ ((1 - (partialTraceRight ρ * partialTraceRight ρ).trace.re) *
        (1 - (partialTraceLeft ρ * partialTraceLeft ρ).trace.re) <
      (nuclearNorm (crossCovarianceMatrix ρ A B)) ^ 2) :=
  not_lt.mpr (nuclearNorm_crossCovarianceMatrix_sq_le_of_isAbsolutelyPPT hm hn hρ hA hB)

end TruthMines.Results.AbsolutePPTSeparability
