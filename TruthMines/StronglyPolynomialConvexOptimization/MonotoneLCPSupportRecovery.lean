module

public import TruthMines.Core.Optimization.EliminationAndCircuitRecovery
public import TruthMines.StronglyPolynomialConvexOptimization.CalibratedLabelingAndUniformity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Calibrated Paired-Slot LCP Pricing, Perturbed PSD Regularization, and Sign-Pattern Support Recovery

Formalizes the complete ordered-field mathematical reduction of Section 6.2 (`Theorem 6.1` /
`\ref{thm:lcp}`) of *Strongly polynomial linear programming*:

1. **Canonical LCP Paired-Slot Subspace Basis and Monotone Gap Form
   (`lcpPairedBasis`, `rowComb_lcpPairedBasis_eq`, `basisGapMatrix_lcpPairedBasis`,
   `basisGapMatrix_lcpPairedBasis_isMonotone`)**:
   Constructs the `(N + 1) × 2N` paired-slot row basis `B_0 = lcpPairedBasis M q` of
   `W = {(z, M z + α q) : z ∈ K^N, α ∈ K}`, proves `rowComb (lcpPairedBasis M q) = lcpPair M q`,
   and shows `basisGapMatrix (lcpPairedBasis M q) = (1/2) • (Mᵀ + M) ⪰ 0` whenever
   `IsMonotoneMatrix M`.

2. **Lower-Triangular & Reciprocal Calibration Transform and `H^{-50}` Perturbed PSD Regularization
   (`calibratedLCPTrueBasis`, `basisGapMatrix_calibratedLCPTrueBasis`,
   `basisGapMatrix_calibratedLCPTrueBasis_isMonotone`, `calibrated_approx_basis_psd_shift`)**:
   Proves that for every lower-block calibration transform `(L₀, ℓ, γ)` and nonzero reciprocal
   slot scaling `d`, the true calibrated basis `B_* = L B_0 D` satisfies
   `basisGapMatrix B_* = L₀ * basisGapMatrix (lcpPairedBasis M q) * L₀ᵀ ⪰ 0`, and that every
   approximate basis `B` within `H^{-100}` entrywise of an `‖B_*‖_∞ ≤ 2` basis (`H = 2^{100 N^2}`,
   `N ≥ 1`) satisfies both `|B_{r, s}| ≤ 3` and
   `IsMonotoneMatrix (basisGapMatrix B + H⁻¹ ^ 50 • 1)` — discharging the `hPSD` hypothesis of
   `calibrated_perspectiveQP_excludes_conflicting_labels` unconditionally.

3. **Exact Positive-Slot Perspective Convex-QP Label Consistency (`calibrated_lcp_label_exact`)**:
   Proves that whenever a scaled, normalized solution circuit `y_* = rowComb B_* ξ`
   (`‖ξ‖_∞ ≤ H`, `0 < ξ.2`, `0 ≤ y_* ≤ 1`, `slotGap y_* = 0`) attains `(y_*)_s ≥ 1/3` at a
   surplus-maximizing slot `s = (i, h)` (`s = .inl i` for `h = +1`, `s = .inr i` for `h = -1`),
   testing **only** the positive-slot bounded-polyhedron perspective convex QP
   `∃ ξBar s₀, InSignedSlotPerspectiveQP B (H⁻¹ ^ 50) H (H⁻¹ ^ 10) (.inl i) ξBar s₀` succeeds
   for `s = .inl i` and fails for `s = .inr i`, returning the exact surplus-maximizing sign `h`.

4. **Two-LP Initial Feasibility and Price-Sign Support Recovery
   (`lcpLinearMatrix`, `lcpLinearRHS`, `lcpSignRestrictedMatrix`, `lcpSignRestrictedRHS`,
   `monotoneLCPSolution_of_lpFeasible_signRestricted`,
   `lpFeasible_signRestricted_of_priceDemands`, `monotoneLCP_twoLP_signOracle_reduction`)**:
   Formalizes the two-LP recovery pipeline of `quadratic.tex` §6.2: Call 1 tests linear feasibility
   `-z ≤ 0 ∧ -M z ≤ q` (extracting `MonotoneLCPCertificate M q` on infeasibility), and given any
   price vector `x : Fin N → K` meeting positive demands on a minimal-support solution `z₀`,
   imposing `z_i ≤ 0` when `x_i < 0` and `(M z + q)_i ≤ 0` when `x_i ≥ 0` yields a feasible linear
   system whose **every** feasible point is an exact `MonotoneLCPSolution M q z`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.StronglyPolynomialConvexOptimization

open Finset Matrix
open scoped BigOperators Matrix

section PairedSlotCalibrationAndPricing

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-! ## Section 1: Canonical LCP Paired-Slot Basis and True Calibrated Basis `B_* = L B_0 D` -/

/-- Canonical `(N + 1) × 2N` row basis `B_0` of the homogenized LCP subspace
`W = {(z, M z + α q) : z ∈ K^N, α ∈ K}` (`quadratic.tex` §6.2):
rows `0 .. N - 1` are `(e_r, Mᵀ e_r)` and row `N` is `(0, q)`. -/
def lcpPairedBasis {N : Nat} (M : Matrix (Fin N) (Fin N) K) (q : Fin N → K) :
    Matrix (Fin (N + 1)) (Fin N ⊕ Fin N) K :=
  Matrix.of fun r sl =>
    Fin.lastCases
      (match sl with
       | .inl _ => 0
       | .inr i => q i)
      (fun r₀ =>
        match sl with
        | .inl i => if r₀ = i then 1 else 0
        | .inr i => M i r₀)
      r

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Row combinations of `lcpPairedBasis M q` compute `lcpPair M q` identically. -/
theorem rowComb_lcpPairedBasis_eq {N : Nat} (M : Matrix (Fin N) (Fin N) K) (q : Fin N → K)
    (ξ : (Fin N → K) × K) :
    rowComb (lcpPairedBasis M q) ξ = lcpPair (K := K) M q ξ := by
  funext sl
  rcases sl with i | i
  · simp only [rowComb, lcpPair, LinearMap.coe_mk, AddHom.coe_mk, lcpPairedBasis,
      Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc, mul_zero, add_zero, Sum.elim_inl]
    rw [Finset.sum_eq_single i]
    · simp
    · intro r _ hri; simp [hri]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  · simp only [rowComb, lcpPair, LinearMap.coe_mk, AddHom.coe_mk, lcpPairedBasis,
      Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc, Sum.elim_inr,
      Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    congr 1
    exact Finset.sum_congr rfl fun r _ => mul_comm _ _

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem basisPosSubmatrix_lcpPairedBasis {N : Nat} (M : Matrix (Fin N) (Fin N) K) (q : Fin N → K) :
    basisPosSubmatrix (lcpPairedBasis M q) = (1 : Matrix (Fin N) (Fin N) K) := by
  ext r i
  simp [basisPosSubmatrix, lcpPairedBasis, Matrix.one_apply]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem basisNegSubmatrix_lcpPairedBasis {N : Nat} (M : Matrix (Fin N) (Fin N) K) (q : Fin N → K) :
    basisNegSubmatrix (lcpPairedBasis M q) = M.transpose := by
  ext r i
  simp [basisNegSubmatrix, lcpPairedBasis]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- `basisGapMatrix (lcpPairedBasis M q)` is the symmetric part `(1/2) • (M + Mᵀ)`. -/
theorem basisGapMatrix_lcpPairedBasis {N : Nat} (M : Matrix (Fin N) (Fin N) K) (q : Fin N → K) :
    basisGapMatrix (lcpPairedBasis M q) = ((1 : K) / 2) • (M + M.transpose) := by
  unfold basisGapMatrix
  rw [basisPosSubmatrix_lcpPairedBasis, basisNegSubmatrix_lcpPairedBasis,
    Matrix.transpose_transpose, Matrix.one_mul]

/-- When `M` is monotone, `basisGapMatrix (lcpPairedBasis M q)` is positive semidefinite. -/
theorem basisGapMatrix_lcpPairedBasis_isMonotone {N : Nat} {M : Matrix (Fin N) (Fin N) K}
    (hM : IsMonotoneMatrix M) (q : Fin N → K) :
    IsMonotoneMatrix (basisGapMatrix (lcpPairedBasis M q)) := by
  rw [basisGapMatrix_lcpPairedBasis]
  intro v
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, quadForm_add_transpose]
  have hv := hM v
  linarith

/-- True calibrated paired-slot basis `B_* = L B_0 D` (`Theorem \ref{thm:cal}` and `quadratic.tex`
§6.2), parameterized by the homogeneous `N × N` block `L₀`, last-row coupling `ℓ : Fin N → K`,
positive last diagonal entry `γ`, and reciprocal slot-scaling vector `d : Fin N → K`. -/
def calibratedLCPTrueBasis {N : Nat} (M : Matrix (Fin N) (Fin N) K) (q : Fin N → K)
    (L₀ : Matrix (Fin N) (Fin N) K) (ℓ : Fin N → K) (γ : K) (d : Fin N → K) :
    Matrix (Fin (N + 1)) (Fin N ⊕ Fin N) K :=
  Matrix.of fun r sl =>
    Fin.lastCases
      (match sl with
       | .inl i => ℓ i * d i
       | .inr i => ((M *ᵥ ℓ) i + γ * q i) * (d i)⁻¹)
      (fun r₀ =>
        match sl with
        | .inl i => L₀ r₀ i * d i
        | .inr i => (L₀ * M.transpose) r₀ i * (d i)⁻¹)
      r

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Every row of `calibratedLCPTrueBasis M q L₀ ℓ γ d` is the `d`-reciprocal scaling of a vector
in `W = range (lcpPair M q)`. -/
theorem rowComb_calibratedLCPTrueBasis {N : Nat} (M : Matrix (Fin N) (Fin N) K) (q : Fin N → K)
    (L₀ : Matrix (Fin N) (Fin N) K) (ℓ : Fin N → K) (γ : K) (d : Fin N → K)
    (ξ : (Fin N → K) × K) :
    rowComb (calibratedLCPTrueBasis M q L₀ ℓ γ d) ξ =
      reciprocalScale d (lcpPair (K := K) M q (L₀.transpose *ᵥ ξ.1 + ξ.2 • ℓ, ξ.2 * γ)) := by
  funext sl
  rcases sl with i | i
  · simp only [rowComb, calibratedLCPTrueBasis, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc, reciprocalScale,
      Sum.elim_inl, lcpPair, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_add, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun r _ => by ring
    · ring
  · simp only [rowComb, calibratedLCPTrueBasis, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc, reciprocalScale,
      Sum.elim_inr, lcpPair, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hMz :
        (M *ᵥ (L₀.transpose *ᵥ ξ.1 + ξ.2 • ℓ)) i =
          (∑ r : Fin N, ξ.1 r * (L₀ * M.transpose) r i) + ξ.2 * (M *ᵥ ℓ) i := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      congr 1
      rw [Matrix.mulVec_mulVec]
      have htr : (M * L₀.transpose) = (L₀ * M.transpose).transpose := by
        rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      rw [htr]
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      exact Finset.sum_congr rfl fun r _ => mul_comm _ _
    rw [hMz]
    have hsum :
        (∑ x : Fin N, ξ.1 x * ((L₀ * M.transpose) x i * (d i)⁻¹)) =
          (d i)⁻¹ * ∑ x : Fin N, ξ.1 x * (L₀ * M.transpose) x i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => by ring
    rw [hsum]
    ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Reciprocal slot scaling cancels in `basisGapMatrix (calibratedLCPTrueBasis ...)`, leaving the
congruence transform `L₀ * ((1/2) • (M + Mᵀ)) * L₀ᵀ`. -/
theorem basisGapMatrix_calibratedLCPTrueBasis {N : Nat}
    (M : Matrix (Fin N) (Fin N) K) (q : Fin N → K)
    (L₀ : Matrix (Fin N) (Fin N) K) (ℓ : Fin N → K) (γ : K) {d : Fin N → K}
    (hd : ∀ i, d i ≠ 0) :
    basisGapMatrix (calibratedLCPTrueBasis M q L₀ ℓ γ d) =
      L₀ * basisGapMatrix (lcpPairedBasis M q) * L₀.transpose := by
  have hprod :
      basisPosSubmatrix (calibratedLCPTrueBasis M q L₀ ℓ γ d) *
        (basisNegSubmatrix (calibratedLCPTrueBasis M q L₀ ℓ γ d)).transpose =
      L₀ * M * L₀.transpose := by
    ext r s
    have hLHS :
        (basisPosSubmatrix (calibratedLCPTrueBasis M q L₀ ℓ γ d) *
          (basisNegSubmatrix (calibratedLCPTrueBasis M q L₀ ℓ γ d)).transpose) r s =
        ∑ i : Fin N, (L₀ r i * d i) * ((L₀ * M.transpose) s i * (d i)⁻¹) := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [basisPosSubmatrix, basisNegSubmatrix, calibratedLCPTrueBasis]
    rw [hLHS]
    have hcancel :
        (∑ i : Fin N, (L₀ r i * d i) * ((L₀ * M.transpose) s i * (d i)⁻¹)) =
          ∑ i : Fin N, L₀ r i * (L₀ * M.transpose) s i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hdi := hd i
      field_simp [hdi]
    rw [hcancel]
    have hMrhs : (L₀ * M * L₀.transpose) r s = (L₀ * (L₀ * M.transpose).transpose) r s := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [hMrhs]
    rfl
  rw [basisGapMatrix, hprod, basisGapMatrix_lcpPairedBasis]
  ext r s
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, smul_eq_mul]
  have htr : (L₀ * M * L₀.transpose) s r = (L₀ * M.transpose * L₀.transpose) r s := by
    have h1 : (L₀ * M * L₀.transpose).transpose = L₀ * M.transpose * L₀.transpose := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    exact congrFun (congrFun h1 r) s
  rw [htr]

/-- `basisGapMatrix (calibratedLCPTrueBasis M q L₀ ℓ γ d)` is positive semidefinite over every
ordered field `K` whenever `M` is monotone and `∀ i, d i ≠ 0`. -/
theorem basisGapMatrix_calibratedLCPTrueBasis_isMonotone {N : Nat}
    {M : Matrix (Fin N) (Fin N) K} (hM : IsMonotoneMatrix M) (q : Fin N → K)
    (L₀ : Matrix (Fin N) (Fin N) K) (ℓ : Fin N → K) (γ : K) {d : Fin N → K}
    (hd : ∀ i, d i ≠ 0) :
    IsMonotoneMatrix (basisGapMatrix (calibratedLCPTrueBasis M q L₀ ℓ γ d)) := by
  rw [basisGapMatrix_calibratedLCPTrueBasis M q L₀ ℓ γ hd]
  intro v
  have hquad :
      v ⬝ᵥ ((L₀ * basisGapMatrix (lcpPairedBasis M q) * L₀.transpose) *ᵥ v) =
        (L₀.transpose *ᵥ v) ⬝ᵥ (basisGapMatrix (lcpPairedBasis M q) *ᵥ (L₀.transpose *ᵥ v)) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec]
    have hpos : v ᵥ* L₀ = L₀.transpose *ᵥ v := by
      simpa using Matrix.vecMul_transpose L₀.transpose v
    rw [hpos]
  rw [hquad]
  exact basisGapMatrix_lcpPairedBasis_isMonotone hM q (L₀.transpose *ᵥ v)

/-! ## Section 2: `H^{-100}` Perturbation Calculus and Unconditional `H^{-50}` PSD Regularization -/

private theorem nat_le_two_pow_lcp : ∀ n : Nat, n ≤ 2 ^ n
  | 0 => by decide
  | n + 1 => by
      have ih := nat_le_two_pow_lcp n
      have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
      omega

private theorem scale_bounds_H {N : Nat} (hN : 1 ≤ N) :
    let S : K := (2 : K) ^ (N ^ 2)
    let H : K := (2 : K) ^ (100 * N ^ 2)
    2 ≤ S ∧ (N : K) ≤ S ∧ H = S ^ 100 ∧ 2 ≤ H ∧
      (N : K) + 1 ≤ H ∧ 5 * (N : K) ^ 2 ≤ H ∧ 15 * (N : K) ^ 2 ≤ H ∧
      5 * (N : K) ^ 3 ≤ H ∧ 5 * (N : K) ^ 2 ≤ H ^ 50 := by
  intro S H
  have hN2 : 1 ≤ N ^ 2 := by nlinarith
  have hS_ge2 : (2 : K) ≤ S := by
    have h := pow_le_pow_right₀ (by norm_num : (1 : K) ≤ 2) hN2
    simpa [S] using h
  have hN_le_S : (N : K) ≤ S := by
    have h1 : N ≤ 2 ^ N := nat_le_two_pow_lcp N
    have h2 : 2 ^ N ≤ 2 ^ (N ^ 2) := Nat.pow_le_pow_right (by decide) (by nlinarith)
    dsimp only [S]
    exact_mod_cast h1.trans h2
  have hHS : H = S ^ 100 := by
    dsimp [H, S]
    rw [← pow_mul, Nat.mul_comm]
  have hS1 : (1 : K) ≤ S := by linarith
  have hpow (a b : Nat) (hab : a ≤ b) : S ^ a ≤ S ^ b := pow_le_pow_right₀ hS1 hab
  have hH_ge2 : (2 : K) ≤ H := by
    rw [hHS]
    calc (2 : K) ≤ S ^ 1 := by simpa using hS_ge2
    _ ≤ S ^ 100 := hpow 1 100 (by decide)
  have hNp1 : (N : K) + 1 ≤ H := by
    rw [hHS]
    have h1 : (N : K) + 1 ≤ S ^ 2 := by nlinarith
    exact h1.trans (hpow 2 100 (by decide))
  have h5N2 : 5 * (N : K) ^ 2 ≤ H := by
    rw [hHS]
    have hS3 : (8 : K) ≤ S ^ 3 := by
      calc (8 : K) = 2 ^ 3 := by norm_num
      _ ≤ S ^ 3 := pow_le_pow_left₀ (by norm_num) hS_ge2 3
    have hN2S : (N : K) ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg N) hN_le_S 2
    have h1 : 5 * (N : K) ^ 2 ≤ S ^ 3 * S ^ 2 := by nlinarith
    have h2 : S ^ 3 * S ^ 2 = S ^ 5 := by ring
    exact (h1.trans_eq h2).trans (hpow 5 100 (by decide))
  have h15N2 : 15 * (N : K) ^ 2 ≤ H := by
    rw [hHS]
    have hS4 : (16 : K) ≤ S ^ 4 := by
      calc (16 : K) = 2 ^ 4 := by norm_num
      _ ≤ S ^ 4 := pow_le_pow_left₀ (by norm_num) hS_ge2 4
    have hN2S : (N : K) ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg N) hN_le_S 2
    have h1 : 15 * (N : K) ^ 2 ≤ S ^ 4 * S ^ 2 := by nlinarith
    have h2 : S ^ 4 * S ^ 2 = S ^ 6 := by ring
    exact (h1.trans_eq h2).trans (hpow 6 100 (by decide))
  have h5N3 : 5 * (N : K) ^ 3 ≤ H := by
    rw [hHS]
    have hS3 : (8 : K) ≤ S ^ 3 := by
      calc (8 : K) = 2 ^ 3 := by norm_num
      _ ≤ S ^ 3 := pow_le_pow_left₀ (by norm_num) hS_ge2 3
    have hN3S : (N : K) ^ 3 ≤ S ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg N) hN_le_S 3
    have h1 : 5 * (N : K) ^ 3 ≤ S ^ 3 * S ^ 3 := by nlinarith
    have h2 : S ^ 3 * S ^ 3 = S ^ 6 := by ring
    exact (h1.trans_eq h2).trans (hpow 6 100 (by decide))
  have h5N2_50 : 5 * (N : K) ^ 2 ≤ H ^ 50 := by
    have hH1 : (1 : K) ≤ H := by linarith
    calc 5 * (N : K) ^ 2 ≤ H ^ 1 := by simpa using h5N2
    _ ≤ H ^ 50 := pow_le_pow_right₀ hH1 (by decide)
  exact ⟨hS_ge2, hN_le_S, hHS, hH_ge2, hNp1, h5N2, h15N2, h5N3, h5N2_50⟩

private theorem prod_diff_symm_bound {a b a₀ b₀ M₀ η : K}
    (_hM₀ : 0 ≤ M₀) (_hη : 0 ≤ η)
    (ha₀ : -M₀ ≤ a₀ ∧ a₀ ≤ M₀) (hb₀ : -M₀ ≤ b₀ ∧ b₀ ≤ M₀)
    (hda : -η ≤ a - a₀ ∧ a - a₀ ≤ η) (hdb : -η ≤ b - b₀ ∧ b - b₀ ≤ η) :
    -((2 * M₀ + η) * η) ≤ a * b - a₀ * b₀ ∧ a * b - a₀ * b₀ ≤ (2 * M₀ + η) * η := by
  have hid : a * b - a₀ * b₀ = (a - a₀) * b₀ + a₀ * (b - b₀) + (a - a₀) * (b - b₀) := by ring
  have h1 : -(η * M₀) ≤ (a - a₀) * b₀ ∧ (a - a₀) * b₀ ≤ η * M₀ := by
    rcases le_or_gt 0 (a - a₀) with h | h <;> exact ⟨by nlinarith, by nlinarith⟩
  have h2 : -(M₀ * η) ≤ a₀ * (b - b₀) ∧ a₀ * (b - b₀) ≤ M₀ * η := by
    rcases le_or_gt 0 a₀ with h | h <;> exact ⟨by nlinarith, by nlinarith⟩
  have h3 : -(η * η) ≤ (a - a₀) * (b - b₀) ∧ (a - a₀) * (b - b₀) ≤ η * η := by
    rcases le_or_gt 0 (a - a₀) with h | h <;> exact ⟨by nlinarith, by nlinarith⟩
  rw [hid]
  exact ⟨by nlinarith, by nlinarith⟩

private theorem mul_symm_bounds {a b A B : K}
    (ha : -A ≤ a ∧ a ≤ A) (hb : -B ≤ b ∧ b ≤ B) :
    -(A * B) ≤ a * b ∧ a * b ≤ A * B := by
  rcases le_or_gt 0 a with h0 | h0 <;> exact ⟨by nlinarith, by nlinarith⟩

private theorem prod_diff_le_five {a b a₀ b₀ η : K} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (ha₀ : -2 ≤ a₀ ∧ a₀ ≤ 2) (hb₀ : -2 ≤ b₀ ∧ b₀ ≤ 2)
    (hda : -η ≤ a - a₀ ∧ a - a₀ ≤ η) (hdb : -η ≤ b - b₀ ∧ b - b₀ ≤ η) :
    -(5 * η) ≤ a * b - a₀ * b₀ ∧ a * b - a₀ * b₀ ≤ 5 * η := by
  have hp := prod_diff_symm_bound (by norm_num : (0 : K) ≤ 2) hη0 ha₀ hb₀ hda hdb
  exact ⟨by nlinarith, by nlinarith⟩

/-- Entrywise bound `|B_{r, s}| ≤ 3` for any basis `B` within `H^{-100}` of an `‖B_*‖_∞ ≤ 2`
true basis (`N ≥ 1`). -/
theorem calibrated_approx_entry_le_three {N : Nat} (hN : 1 ≤ N)
    (BStar B : Matrix (Fin (N + 1)) (Fin N ⊕ Fin N) K)
    (hBStar : ∀ r sl, -2 ≤ BStar r sl ∧ BStar r sl ≤ 2)
    (herr : ∀ r sl,
      let H : K := (2 : K) ^ (100 * N ^ 2);
      -(H⁻¹ ^ 100) ≤ B r sl - BStar r sl ∧ B r sl - BStar r sl ≤ H⁻¹ ^ 100) :
    ∀ r sl, -3 ≤ B r sl ∧ B r sl ≤ 3 := by
  intro r sl
  let H : K := (2 : K) ^ (100 * N ^ 2)
  have hH_ge2 : (2 : K) ≤ H := (scale_bounds_H (K := K) hN).2.2.2.1
  have hHinv_le1 : H⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hpow_le1 : H⁻¹ ^ 100 ≤ 1 := pow_le_one₀ (inv_nonneg.mpr (by linarith)) hHinv_le1
  have he : -(H⁻¹ ^ 100) ≤ B r sl - BStar r sl ∧ B r sl - BStar r sl ≤ H⁻¹ ^ 100 := herr r sl
  have hb := hBStar r sl
  exact ⟨by linarith, by linarith⟩

private theorem basisGapMatrix_entry_diff_bound {N : Nat} (hN : 1 ≤ N)
    (BStar B : Matrix (Fin (N + 1)) (Fin N ⊕ Fin N) K)
    (hBStar : ∀ r sl, -2 ≤ BStar r sl ∧ BStar r sl ≤ 2)
    (herr : ∀ r sl,
      let H : K := (2 : K) ^ (100 * N ^ 2);
      -(H⁻¹ ^ 100) ≤ B r sl - BStar r sl ∧ B r sl - BStar r sl ≤ H⁻¹ ^ 100) :
    let H : K := (2 : K) ^ (100 * N ^ 2)
    ∀ r s : Fin N,
      -(5 * (N : K) * H⁻¹ ^ 100) ≤ (basisGapMatrix B - basisGapMatrix BStar) r s ∧
        (basisGapMatrix B - basisGapMatrix BStar) r s ≤ 5 * (N : K) * H⁻¹ ^ 100 := by
  intro H r s
  have hH_ge2 : (2 : K) ≤ H := (scale_bounds_H (K := K) hN).2.2.2.1
  have hη0 : (0 : K) ≤ H⁻¹ ^ 100 := pow_nonneg (inv_nonneg.mpr (by linarith)) 100
  have hη1 : H⁻¹ ^ 100 ≤ 1 :=
    pow_le_one₀ (inv_nonneg.mpr (by linarith)) (inv_le_one_of_one_le₀ (by linarith))
  let M_B := basisPosSubmatrix B * (basisNegSubmatrix B).transpose
  let M_S := basisPosSubmatrix BStar * (basisNegSubmatrix BStar).transpose
  have hM_diff (a b : Fin N) :
      -(5 * H⁻¹ ^ 100) * (N : K) ≤ (M_B - M_S) a b ∧
        (M_B - M_S) a b ≤ (5 * H⁻¹ ^ 100) * (N : K) := by
    simp only [M_B, M_S, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
      basisPosSubmatrix, basisNegSubmatrix, Matrix.of_apply, ← Finset.sum_sub_distrib]
    have hterm (i : Fin N) :
        -(5 * H⁻¹ ^ 100) ≤
          B a.castSucc (.inl i) * B b.castSucc (.inr i) -
            BStar a.castSucc (.inl i) * BStar b.castSucc (.inr i) ∧
        B a.castSucc (.inl i) * B b.castSucc (.inr i) -
          BStar a.castSucc (.inl i) * BStar b.castSucc (.inr i) ≤ 5 * H⁻¹ ^ 100 := by
      have hp := prod_diff_symm_bound (by norm_num : (0 : K) ≤ 2) hη0
        (hBStar a.castSucc (.inl i)) (hBStar b.castSucc (.inr i))
        (herr a.castSucc (.inl i)) (herr b.castSucc (.inr i))
      exact ⟨by nlinarith, by nlinarith⟩
    constructor
    · have h1 := Finset.card_nsmul_le_sum (Finset.univ : Finset (Fin N))
        (fun i => B a.castSucc (.inl i) * B b.castSucc (.inr i) -
          BStar a.castSucc (.inl i) * BStar b.castSucc (.inr i))
        (-(5 * H⁻¹ ^ 100)) (fun i _ => (hterm i).1)
      simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      linarith
    · have h2 := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin N))
        (fun i => B a.castSucc (.inl i) * B b.castSucc (.inr i) -
          BStar a.castSucc (.inl i) * BStar b.castSucc (.inr i))
        (5 * H⁻¹ ^ 100) (fun i _ => (hterm i).2)
      simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
      linarith
  have hrs := hM_diff r s
  have hsr := hM_diff s r
  have hexpr :
      (basisGapMatrix B - basisGapMatrix BStar) r s =
        ((1 : K) / 2) * ((M_B - M_S) r s + (M_B - M_S) s r) := by
    simp only [basisGapMatrix, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
      Matrix.transpose_apply, smul_eq_mul, M_B, M_S]
    ring
  rw [hexpr]
  exact ⟨by linarith, by linarith⟩

/-- **Perturbed Calibrated Basis PSD Theorem (`\widetilde A = A(B) + H^{-50} I ⪰ 0`,
`quadratic.tex` §6.2)**:
For `N ≥ 1` and `H = 2^{100 N^2}`, whenever `basisGapMatrix BStar` is positive semidefinite,
`‖BStar‖_∞ ≤ 2`, and `‖B - BStar‖_∞ ≤ H^{-100}`, the shifted rational matrix
`basisGapMatrix B + H⁻¹ ^ 50 • 1` is positive semidefinite over every ordered field `K`. -/
theorem calibrated_approx_basis_psd_shift {N : Nat} (hN : 1 ≤ N)
    (BStar B : Matrix (Fin (N + 1)) (Fin N ⊕ Fin N) K)
    (hPSDStar : IsMonotoneMatrix (basisGapMatrix BStar))
    (hBStar : ∀ r sl, -2 ≤ BStar r sl ∧ BStar r sl ≤ 2)
    (herr : ∀ r sl,
      let H : K := (2 : K) ^ (100 * N ^ 2);
      -(H⁻¹ ^ 100) ≤ B r sl - BStar r sl ∧ B r sl - BStar r sl ≤ H⁻¹ ^ 100) :
    let H : K := (2 : K) ^ (100 * N ^ 2)
    IsMonotoneMatrix (basisGapMatrix B + (H⁻¹ ^ 50) • (1 : Matrix (Fin N) (Fin N) K)) := by
  intro H u
  have hsc := scale_bounds_H (K := K) hN
  have hH_ge2 : (2 : K) ≤ H := hsc.2.2.2.1
  have hH_pos : (0 : K) < H := by linarith
  have h5N2_50 : 5 * (N : K) ^ 2 ≤ H ^ 50 := hsc.2.2.2.2.2.2.2.2
  have hEntry := basisGapMatrix_entry_diff_bound hN BStar B hBStar herr
  dsimp only at hEntry
  let Δ := basisGapMatrix B - basisGapMatrix BStar
  let μ : K := 5 * (N : K) * H⁻¹ ^ 100
  have hμ0 : 0 ≤ μ := by
    dsimp [μ]
    exact mul_nonneg (by positivity) (pow_nonneg (inv_nonneg.mpr hH_pos.le) 100)
  have hterm (r s : Fin N) :
      -(μ * ((u r ^ 2 + u s ^ 2) / 2)) ≤ u r * (Δ r s * u s) := by
    have hΔ := hEntry r s
    change -μ ≤ Δ r s ∧ Δ r s ≤ μ at hΔ
    have hsq1 : 0 ≤ (u r - u s) ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ (u r + u s) ^ 2 := sq_nonneg _
    have huv : -((u r ^ 2 + u s ^ 2) / 2) ≤ u r * u s ∧ u r * u s ≤ (u r ^ 2 + u s ^ 2) / 2 :=
      ⟨by nlinarith, by nlinarith⟩
    have hprod : u r * (Δ r s * u s) = Δ r s * (u r * u s) := by ring
    rw [hprod]
    rcases le_or_gt 0 (u r * u s) with h0 | h0 <;> nlinarith
  have hrow (r : Fin N) :
      ∑ s : Fin N, (-(μ * ((u r ^ 2 + u s ^ 2) / 2))) ≤ u r * ((Δ *ᵥ u) r) := by
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_le_sum fun s _ => hterm r s
  have hquad_Δ : -(5 * (N : K) ^ 2 * H⁻¹ ^ 100 * (u ⬝ᵥ u)) ≤ u ⬝ᵥ (Δ *ᵥ u) := by
    have hsum1 :
        (∑ r : Fin N, ∑ s : Fin N, (-(μ * ((u r ^ 2 + u s ^ 2) / 2)))) ≤ u ⬝ᵥ (Δ *ᵥ u) :=
      Finset.sum_le_sum fun r _ => hrow r
    have hsum_eq :
        (∑ r : Fin N, ∑ s : Fin N, (-(μ * ((u r ^ 2 + u s ^ 2) / 2)))) =
          -(5 * (N : K) ^ 2 * H⁻¹ ^ 100 * (u ⬝ᵥ u)) := by
      have hinner (r : Fin N) :
          (∑ s : Fin N, (-(μ * ((u r ^ 2 + u s ^ 2) / 2)))) =
            -(μ / 2 * ((N : K) * u r ^ 2 + (u ⬝ᵥ u))) := by
        have h1 :
            (∑ s : Fin N, (u r ^ 2 + u s ^ 2)) = (N : K) * u r ^ 2 + (u ⬝ᵥ u) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          congr 1
          simp only [dotProduct]
          exact Finset.sum_congr rfl fun s _ => sq (u s)
        calc
          (∑ s : Fin N, (-(μ * ((u r ^ 2 + u s ^ 2) / 2)))) =
              (-(μ / 2)) * ∑ s : Fin N, (u r ^ 2 + u s ^ 2) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun s _ => by ring
          _ = -(μ / 2 * ((N : K) * u r ^ 2 + (u ⬝ᵥ u))) := by rw [h1]; ring
      simp_rw [hinner]
      have h2 :
          (∑ r : Fin N, (-(μ / 2 * ((N : K) * u r ^ 2 + (u ⬝ᵥ u))))) =
            (-(μ / 2)) * ((N : K) * (∑ r : Fin N, u r ^ 2) + (N : K) * (u ⬝ᵥ u)) := by
        calc
          (∑ r : Fin N, (-(μ / 2 * ((N : K) * u r ^ 2 + (u ⬝ᵥ u))))) =
              (-(μ / 2)) * ∑ r : Fin N, ((N : K) * u r ^ 2 + (u ⬝ᵥ u)) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun r _ => by ring
          _ = (-(μ / 2)) * ((N : K) * (∑ r : Fin N, u r ^ 2) + (N : K) * (u ⬝ᵥ u)) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]
      rw [h2]
      have h3 : (∑ r : Fin N, u r ^ 2) = u ⬝ᵥ u :=
        Finset.sum_congr rfl fun r _ => sq (u r)
      rw [h3]
      dsimp [μ]
      ring
    rwa [hsum_eq] at hsum1
  have hcoef : 5 * (N : K) ^ 2 * H⁻¹ ^ 100 ≤ H⁻¹ ^ 50 := by
    have h1 := mul_le_mul_of_nonneg_right h5N2_50 (pow_nonneg (inv_nonneg.mpr hH_pos.le) 100)
    have h2 : H ^ 50 * H⁻¹ ^ 100 = H⁻¹ ^ 50 := by
      have hsplit : H⁻¹ ^ 100 = H⁻¹ ^ 50 * H⁻¹ ^ 50 := by ring
      rw [hsplit, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hH_pos.ne', one_pow, one_mul]
    rwa [h2] at h1
  have huu_nonneg : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)
  have hStar := hPSDStar u
  have hdecomp :
      u ⬝ᵥ ((basisGapMatrix B + (H⁻¹ ^ 50) • (1 : Matrix (Fin N) (Fin N) K)) *ᵥ u) =
        u ⬝ᵥ (basisGapMatrix BStar *ᵥ u) + u ⬝ᵥ (Δ *ᵥ u) + H⁻¹ ^ 50 * (u ⬝ᵥ u) := by
    have hB_eq : basisGapMatrix B = basisGapMatrix BStar + Δ := by
      dsimp [Δ]; abel
    rw [hB_eq, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_add, dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [hdecomp]
  have hdom :
      5 * (N : K) ^ 2 * H⁻¹ ^ 100 * (u ⬝ᵥ u) ≤ H⁻¹ ^ 50 * (u ⬝ᵥ u) :=
    mul_le_mul_of_nonneg_right hcoef huu_nonneg
  linarith

/-! ## Section 3: Exact Positive-Slot Perspective Convex-QP Label Consistency (`quadratic.tex` §6.2) -/

private theorem rowComb_approx_diff_bound {N : Nat} (hN : 1 ≤ N)
    (BStar B : Matrix (Fin (N + 1)) (Fin N ⊕ Fin N) K)
    (herr : ∀ r sl,
      let H : K := (2 : K) ^ (100 * N ^ 2);
      -(H⁻¹ ^ 100) ≤ B r sl - BStar r sl ∧ B r sl - BStar r sl ≤ H⁻¹ ^ 100)
    {ξ : (Fin N → K) × K}
    (hv : ∀ r : Fin N,
      let H : K := (2 : K) ^ (100 * N ^ 2);
      -H ≤ ξ.1 r ∧ ξ.1 r ≤ H)
    (hlam0 : 0 ≤ ξ.2)
    (hlamH : ξ.2 ≤ (2 : K) ^ (100 * N ^ 2)) :
    let H : K := (2 : K) ^ (100 * N ^ 2)
    ∀ sl : Fin N ⊕ Fin N,
      -(H⁻¹ ^ 98) ≤ rowComb B ξ sl - rowComb BStar ξ sl ∧
        rowComb B ξ sl - rowComb BStar ξ sl ≤ H⁻¹ ^ 98 := by
  intro H sl
  have hsc := scale_bounds_H (K := K) hN
  have hH_ge2 : (2 : K) ≤ H := hsc.2.2.2.1
  have hH_pos : (0 : K) < H := by linarith
  have hNp1 : (N : K) + 1 ≤ H := hsc.2.2.2.2.1
  have hterm_r (r : Fin N) :
      -(H⁻¹ ^ 99) ≤ ξ.1 r * (B r.castSucc sl - BStar r.castSucc sl) ∧
        ξ.1 r * (B r.castSucc sl - BStar r.castSucc sl) ≤ H⁻¹ ^ 99 := by
    have hvr := hv r
    dsimp only at hvr
    change -H ≤ ξ.1 r ∧ ξ.1 r ≤ H at hvr
    have her := herr r.castSucc sl
    dsimp only at her
    change -(H⁻¹ ^ 100) ≤ B r.castSucc sl - BStar r.castSucc sl ∧
      B r.castSucc sl - BStar r.castSucc sl ≤ H⁻¹ ^ 100 at her
    have hcancel : H * H⁻¹ ^ 100 = H⁻¹ ^ 99 := by
      have hs : H⁻¹ ^ 100 = H⁻¹ * H⁻¹ ^ 99 := by ring
      rw [hs, ← mul_assoc, mul_inv_cancel₀ hH_pos.ne', one_mul]
    rcases le_or_gt 0 (ξ.1 r) with h0 | h0 <;> exact ⟨by nlinarith, by nlinarith⟩
  have hterm_last :
      -(H⁻¹ ^ 99) ≤ ξ.2 * (B (Fin.last N) sl - BStar (Fin.last N) sl) ∧
        ξ.2 * (B (Fin.last N) sl - BStar (Fin.last N) sl) ≤ H⁻¹ ^ 99 := by
    have her := herr (Fin.last N) sl
    dsimp only at her
    change -(H⁻¹ ^ 100) ≤ B (Fin.last N) sl - BStar (Fin.last N) sl ∧
      B (Fin.last N) sl - BStar (Fin.last N) sl ≤ H⁻¹ ^ 100 at her
    have hcancel : H * H⁻¹ ^ 100 = H⁻¹ ^ 99 := by
      have hs : H⁻¹ ^ 100 = H⁻¹ * H⁻¹ ^ 99 := by ring
      rw [hs, ← mul_assoc, mul_inv_cancel₀ hH_pos.ne', one_mul]
    exact ⟨by nlinarith, by nlinarith⟩
  have hdiff_eq :
      rowComb B ξ sl - rowComb BStar ξ sl =
        (∑ r : Fin N, ξ.1 r * (B r.castSucc sl - BStar r.castSucc sl)) +
          ξ.2 * (B (Fin.last N) sl - BStar (Fin.last N) sl) := by
    simp only [rowComb, LinearMap.coe_mk, AddHom.coe_mk]
    rw [show (∑ r : Fin N, ξ.1 r * B r.castSucc sl + ξ.2 * B (Fin.last N) sl) -
        (∑ r : Fin N, ξ.1 r * BStar r.castSucc sl + ξ.2 * BStar (Fin.last N) sl) =
      (∑ r : Fin N, ξ.1 r * B r.castSucc sl - ∑ r : Fin N, ξ.1 r * BStar r.castSucc sl) +
        ξ.2 * (B (Fin.last N) sl - BStar (Fin.last N) sl) by ring,
      ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun r _ => by ring
  rw [hdiff_eq]
  have hsum_lo := Finset.card_nsmul_le_sum (Finset.univ : Finset (Fin N))
    (fun r => ξ.1 r * (B r.castSucc sl - BStar r.castSucc sl)) (-(H⁻¹ ^ 99))
    (fun r _ => (hterm_r r).1)
  have hsum_hi := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin N))
    (fun r => ξ.1 r * (B r.castSucc sl - BStar r.castSucc sl)) (H⁻¹ ^ 99)
    (fun r _ => (hterm_r r).2)
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_lo hsum_hi
  have hdom : ((N : K) + 1) * H⁻¹ ^ 99 ≤ H⁻¹ ^ 98 := by
    have h1 := mul_le_mul_of_nonneg_right hNp1 (pow_nonneg (inv_nonneg.mpr hH_pos.le) 99)
    have h2 : H * H⁻¹ ^ 99 = H⁻¹ ^ 98 := by
      have hs : H⁻¹ ^ 99 = H⁻¹ * H⁻¹ ^ 98 := by ring
      rw [hs, ← mul_assoc, mul_inv_cancel₀ hH_pos.ne', one_mul]
    rwa [h2] at h1
  exact ⟨by linarith, by linarith⟩

private theorem basisGapLinear_approx_diff_le {N : Nat} (hN : 1 ≤ N)
    (BStar B : Matrix (Fin (N + 1)) (Fin N ⊕ Fin N) K)
    (hBStar : ∀ r sl, -2 ≤ BStar r sl ∧ BStar r sl ≤ 2)
    (herr : ∀ r sl,
      let H : K := (2 : K) ^ (100 * N ^ 2);
      -(H⁻¹ ^ 100) ≤ B r sl - BStar r sl ∧ B r sl - BStar r sl ≤ H⁻¹ ^ 100)
    {ξ : (Fin N → K) × K}
    (hv : ∀ r : Fin N,
      let H : K := (2 : K) ^ (100 * N ^ 2);
      -H ≤ ξ.1 r ∧ ξ.1 r ≤ H)
    (hlam0 : 0 ≤ ξ.2)
    (hlamH : ξ.2 ≤ (2 : K) ^ (100 * N ^ 2)) :
    let H : K := (2 : K) ^ (100 * N ^ 2)
    basisGapLinear BStar ξ - basisGapLinear B ξ ≤ H⁻¹ ^ 98 := by
  intro H
  have hsc := scale_bounds_H (K := K) hN
  have hH_ge2 : (2 : K) ≤ H := hsc.2.2.2.1
  have hH_pos : (0 : K) < H := by linarith
  have h15N2 : 15 * (N : K) ^ 2 ≤ H := hsc.2.2.2.2.2.2.1
  have hη0 : (0 : K) ≤ H⁻¹ ^ 100 := pow_nonneg (inv_nonneg.mpr hH_pos.le) 100
  have hη1 : H⁻¹ ^ 100 ≤ 1 :=
    pow_le_one₀ (inv_nonneg.mpr hH_pos.le) (inv_le_one_of_one_le₀ (by linarith))
  have hcancel99 : H * H⁻¹ ^ 100 = H⁻¹ ^ 99 := by
    have hs : H⁻¹ ^ 100 = H⁻¹ * H⁻¹ ^ 99 := by ring
    rw [hs, ← mul_assoc, mul_inv_cancel₀ hH_pos.ne', one_mul]
  have hcross1 :
      (((basisPosSubmatrix B).transpose *ᵥ ξ.1) ⬝ᵥ basisLastNeg B) -
        (((basisPosSubmatrix BStar).transpose *ᵥ ξ.1) ⬝ᵥ basisLastNeg BStar) ≤
          5 * (N : K) ^ 2 * H⁻¹ ^ 99 := by
    have hexp (C : Matrix (Fin (N + 1)) (Fin N ⊕ Fin N) K) :
        ((basisPosSubmatrix C).transpose *ᵥ ξ.1) ⬝ᵥ basisLastNeg C =
          ∑ i : Fin N, ∑ r : Fin N, ξ.1 r * (C r.castSucc (.inl i) * C (Fin.last N) (.inr i)) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, basisPosSubmatrix,
        Matrix.of_apply, basisLastNeg, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun r _ => by ring
    rw [hexp B, hexp BStar, ← Finset.sum_sub_distrib]
    have houter (i : Fin N) :
        (∑ r : Fin N, ξ.1 r * (B r.castSucc (.inl i) * B (Fin.last N) (.inr i))) -
          (∑ r : Fin N, ξ.1 r * (BStar r.castSucc (.inl i) * BStar (Fin.last N) (.inr i))) ≤
          (N : K) * (5 * H⁻¹ ^ 99) := by
      rw [← Finset.sum_sub_distrib]
      have hinner (r : Fin N) :
          ξ.1 r * (B r.castSucc (.inl i) * B (Fin.last N) (.inr i)) -
            ξ.1 r * (BStar r.castSucc (.inl i) * BStar (Fin.last N) (.inr i)) ≤
            5 * H⁻¹ ^ 99 := by
        have hp := prod_diff_le_five hη0 hη1
          (hBStar r.castSucc (.inl i)) (hBStar (Fin.last N) (.inr i))
          (herr r.castSucc (.inl i)) (herr (Fin.last N) (.inr i))
        have hvr : -H ≤ ξ.1 r ∧ ξ.1 r ≤ H := hv r
        have hsub :
            ξ.1 r * (B r.castSucc (.inl i) * B (Fin.last N) (.inr i)) -
              ξ.1 r * (BStar r.castSucc (.inl i) * BStar (Fin.last N) (.inr i)) =
            ξ.1 r * (B r.castSucc (.inl i) * B (Fin.last N) (.inr i) -
              BStar r.castSucc (.inl i) * BStar (Fin.last N) (.inr i)) := by ring
        rw [hsub]
        have hm := (mul_symm_bounds hvr hp).2
        have hRHS : H * (5 * H⁻¹ ^ 100) = 5 * H⁻¹ ^ 99 := by
          calc H * (5 * H⁻¹ ^ 100) = 5 * (H * H⁻¹ ^ 100) := by ring
          _ = 5 * H⁻¹ ^ 99 := by rw [hcancel99]
        rwa [hRHS] at hm
      have hs := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin N)) _ (5 * H⁻¹ ^ 99)
        (fun r _ => hinner r)
      simpa [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hs
    have hs := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin N)) _
      ((N : K) * (5 * H⁻¹ ^ 99)) (fun i _ => houter i)
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    linarith
  have hcross2 :
      (basisLastPos B ⬝ᵥ ((basisNegSubmatrix B).transpose *ᵥ ξ.1)) -
        (basisLastPos BStar ⬝ᵥ ((basisNegSubmatrix BStar).transpose *ᵥ ξ.1)) ≤
          5 * (N : K) ^ 2 * H⁻¹ ^ 99 := by
    have hexp (C : Matrix (Fin (N + 1)) (Fin N ⊕ Fin N) K) :
        basisLastPos C ⬝ᵥ ((basisNegSubmatrix C).transpose *ᵥ ξ.1) =
          ∑ i : Fin N, ∑ r : Fin N, ξ.1 r * (C (Fin.last N) (.inl i) * C r.castSucc (.inr i)) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, basisNegSubmatrix,
        Matrix.of_apply, basisLastPos, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun r _ => by ring
    rw [hexp B, hexp BStar, ← Finset.sum_sub_distrib]
    have houter (i : Fin N) :
        (∑ r : Fin N, ξ.1 r * (B (Fin.last N) (.inl i) * B r.castSucc (.inr i))) -
          (∑ r : Fin N, ξ.1 r * (BStar (Fin.last N) (.inl i) * BStar r.castSucc (.inr i))) ≤
          (N : K) * (5 * H⁻¹ ^ 99) := by
      rw [← Finset.sum_sub_distrib]
      have hinner (r : Fin N) :
          ξ.1 r * (B (Fin.last N) (.inl i) * B r.castSucc (.inr i)) -
            ξ.1 r * (BStar (Fin.last N) (.inl i) * BStar r.castSucc (.inr i)) ≤
            5 * H⁻¹ ^ 99 := by
        have hp := prod_diff_le_five hη0 hη1
          (hBStar (Fin.last N) (.inl i)) (hBStar r.castSucc (.inr i))
          (herr (Fin.last N) (.inl i)) (herr r.castSucc (.inr i))
        have hvr : -H ≤ ξ.1 r ∧ ξ.1 r ≤ H := hv r
        have hsub :
            ξ.1 r * (B (Fin.last N) (.inl i) * B r.castSucc (.inr i)) -
              ξ.1 r * (BStar (Fin.last N) (.inl i) * BStar r.castSucc (.inr i)) =
            ξ.1 r * (B (Fin.last N) (.inl i) * B r.castSucc (.inr i) -
              BStar (Fin.last N) (.inl i) * BStar r.castSucc (.inr i)) := by ring
        rw [hsub]
        have hm := (mul_symm_bounds hvr hp).2
        have hRHS : H * (5 * H⁻¹ ^ 100) = 5 * H⁻¹ ^ 99 := by
          calc H * (5 * H⁻¹ ^ 100) = 5 * (H * H⁻¹ ^ 100) := by ring
          _ = 5 * H⁻¹ ^ 99 := by rw [hcancel99]
        rwa [hRHS] at hm
      have hs := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin N)) _ (5 * H⁻¹ ^ 99)
        (fun r _ => hinner r)
      simpa [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hs
    have hs := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin N)) _
      ((N : K) * (5 * H⁻¹ ^ 99)) (fun i _ => houter i)
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    linarith
  have hcross3 :
      ξ.2 * (basisLastPos B ⬝ᵥ basisLastNeg B) -
        ξ.2 * (basisLastPos BStar ⬝ᵥ basisLastNeg BStar) ≤
          5 * (N : K) ^ 2 * H⁻¹ ^ 99 := by
    have hdot :
        (basisLastPos B ⬝ᵥ basisLastNeg B) - (basisLastPos BStar ⬝ᵥ basisLastNeg BStar) ≤
          (N : K) * (5 * H⁻¹ ^ 100) := by
      simp only [dotProduct, basisLastPos, basisLastNeg, ← Finset.sum_sub_distrib]
      have hterm (i : Fin N) :
          B (Fin.last N) (.inl i) * B (Fin.last N) (.inr i) -
            BStar (Fin.last N) (.inl i) * BStar (Fin.last N) (.inr i) ≤ 5 * H⁻¹ ^ 100 := by
        have hp := prod_diff_symm_bound (by norm_num : (0 : K) ≤ 2) hη0
          (hBStar (Fin.last N) (.inl i)) (hBStar (Fin.last N) (.inr i))
          (herr (Fin.last N) (.inl i)) (herr (Fin.last N) (.inr i))
        nlinarith
      have hs := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin N)) _ (5 * H⁻¹ ^ 100)
        (fun i _ => hterm i)
      simpa [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hs
    have hmul := mul_le_mul_of_nonneg_left hdot hlam0
    have hN_ge1 : (1 : K) ≤ (N : K) := by exact_mod_cast hN
    have hNN : (N : K) ≤ (N : K) ^ 2 := by nlinarith
    have h1 : ξ.2 * ((N : K) * (5 * H⁻¹ ^ 100)) ≤ H * ((N : K) * (5 * H⁻¹ ^ 100)) :=
      mul_le_mul_of_nonneg_right hlamH (by positivity)
    have h2 : H * ((N : K) * (5 * H⁻¹ ^ 100)) = 5 * (N : K) * (H * H⁻¹ ^ 100) := by ring
    rw [h2, hcancel99] at h1
    have h3 : 5 * (N : K) * H⁻¹ ^ 99 ≤ 5 * (N : K) ^ 2 * H⁻¹ ^ 99 :=
      mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (inv_nonneg.mpr hH_pos.le) 99)
    linarith
  have hsum15 : 15 * (N : K) ^ 2 * H⁻¹ ^ 99 ≤ H⁻¹ ^ 98 := by
    have h1 := mul_le_mul_of_nonneg_right h15N2 (pow_nonneg (inv_nonneg.mpr hH_pos.le) 99)
    have h2 : H * H⁻¹ ^ 99 = H⁻¹ ^ 98 := by
      have hs : H⁻¹ ^ 99 = H⁻¹ * H⁻¹ ^ 98 := by ring
      rw [hs, ← mul_assoc, mul_inv_cancel₀ hH_pos.ne', one_mul]
    rwa [h2] at h1
  simp only [basisGapLinear, LinearMap.coe_mk, AddHom.coe_mk]
  linarith

/-- **Calibrated Solution-Circuit Candidate Containment (`quadratic.tex` §6.2)**:
For `N ≥ 1`, `H = 2^{100 N^2}`, `ε = H^{-10}`, and `δ = H^{-50}`, whenever `basisGapMatrix BStar`
is positive semidefinite, `‖BStar‖_∞ ≤ 2`, `‖B - BStar‖_∞ ≤ H^{-100}`, and `ξ = (v, λ)`
represents a normalized nonnegative complementary vector `y_* = rowComb BStar ξ`
(`‖ξ‖_∞ ≤ H`, `0 < λ`, `0 ≤ y_* ≤ 1`, `slotGap y_* = 0`), we have
`InCalibratedBaseCandidate B δ H ε ξ`, and any slot `s` with `(1/3 : K) ≤ y_* s` satisfies
`(1/4 : K) ≤ rowComb B ξ s`. -/
theorem calibrated_lcp_circuit_candidate {N : Nat} (hN : 1 ≤ N)
    (BStar B : Matrix (Fin (N + 1)) (Fin N ⊕ Fin N) K)
    (hPSDStar : IsMonotoneMatrix (basisGapMatrix BStar))
    (hBStar : ∀ r sl, -2 ≤ BStar r sl ∧ BStar r sl ≤ 2)
    (herr : ∀ r sl,
      let H : K := (2 : K) ^ (100 * N ^ 2);
      -(H⁻¹ ^ 100) ≤ B r sl - BStar r sl ∧ B r sl - BStar r sl ≤ H⁻¹ ^ 100)
    {ξ : (Fin N → K) × K}
    (hv : ∀ r : Fin N,
      let H : K := (2 : K) ^ (100 * N ^ 2);
      -H ≤ ξ.1 r ∧ ξ.1 r ≤ H)
    (hlam_pos : 0 < ξ.2)
    (hlamH : ξ.2 ≤ (2 : K) ^ (100 * N ^ 2))
    (hyStar_box : ∀ sl : Fin N ⊕ Fin N, 0 ≤ rowComb BStar ξ sl ∧ rowComb BStar ξ sl ≤ 1)
    (hyStar_gap : slotGap (rowComb BStar ξ) = 0) :
    let H : K := (2 : K) ^ (100 * N ^ 2)
    let ε : K := H⁻¹ ^ 10
    let δ : K := H⁻¹ ^ 50
    InCalibratedBaseCandidate B δ H ε ξ ∧
      ∀ sl : Fin N ⊕ Fin N, (1 / 3 : K) ≤ rowComb BStar ξ sl → (1 / 4 : K) ≤ rowComb B ξ sl := by
  intro H ε δ
  have hsc := scale_bounds_H (K := K) hN
  have hS_ge2 : (2 : K) ≤ (2 : K) ^ (N ^ 2) := hsc.1
  have hN_le_S : (N : K) ≤ (2 : K) ^ (N ^ 2) := hsc.2.1
  have hH_ge2 : (2 : K) ≤ H := hsc.2.2.2.1
  have h5N3 : 5 * (N : K) ^ 3 ≤ H := hsc.2.2.2.2.2.2.2.1
  have hN_le_H : (N : K) ≤ H := by
    have hNp1 := hsc.2.2.2.2.1
    linarith
  have hH_pos : (0 : K) < H := by linarith
  have hHinv_pos : (0 : K) < H⁻¹ := inv_pos.mpr hH_pos
  have hHinv_le_half : H⁻¹ ≤ (1 / 2 : K) := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) hH_ge2
  have hHinv_le1 : H⁻¹ ≤ 1 := by linarith
  have hpow_anti (a b : Nat) (hab : a ≤ b) : H⁻¹ ^ b ≤ H⁻¹ ^ a :=
    pow_le_pow_of_le_one hHinv_pos.le hHinv_le1 hab
  have h98_le_12 : H⁻¹ ^ 98 ≤ (1 / 12 : K) := by
    have h4 : H⁻¹ ^ 4 ≤ (1 / 2 : K) ^ 4 := pow_le_pow_left₀ hHinv_pos.le hHinv_le_half 4
    have h98_4 : H⁻¹ ^ 98 ≤ H⁻¹ ^ 4 := hpow_anti 4 98 (by decide)
    have hnum : ((1 / 2 : K) ^ 4) ≤ (1 / 12 : K) := by norm_num
    exact h98_4.trans (h4.trans hnum)
  have h98_le_ε : H⁻¹ ^ 98 ≤ ε := hpow_anti 10 98 (by decide)
  have hε_le1 : ε ≤ 1 := pow_le_one₀ hHinv_pos.le hHinv_le1
  have hε0 : 0 ≤ ε := pow_nonneg hHinv_pos.le 10
  have hrow_diff := rowComb_approx_diff_bound hN BStar B herr hv hlam_pos.le hlamH
  dsimp only at hrow_diff
  have hbox (sl : Fin N ⊕ Fin N) : -ε ≤ rowComb B ξ sl ∧ rowComb B ξ sl ≤ 2 := by
    have hd := hrow_diff sl
    have hs := hyStar_box sl
    exact ⟨by linarith, by linarith⟩
  have hthr (sl : Fin N ⊕ Fin N) (h3 : (1 / 3 : K) ≤ rowComb BStar ξ sl) :
      (1 / 4 : K) ≤ rowComb B ξ sl := by
    have hd := (hrow_diff sl).1
    linarith
  -- Shifted rotated cone verification via `shiftedRotatedCone_of_approx_solution`
  have hexact : ξ.1 ⬝ᵥ (basisGapMatrix BStar *ᵥ ξ.1) = ξ.2 * basisGapLinear BStar ξ := by
    have hgap := slotGap_rowComb_eq BStar ξ
    rw [hyStar_gap] at hgap
    linarith
  have hgStar_nonneg : 0 ≤ basisGapLinear BStar ξ := by
    have hq0 : 0 ≤ ξ.1 ⬝ᵥ (basisGapMatrix BStar *ᵥ ξ.1) := hPSDStar ξ.1
    rw [hexact] at hq0
    exact nonneg_of_mul_nonneg_right hq0 hlam_pos
  have hg_diff := basisGapLinear_approx_diff_le hN BStar B hBStar herr hv hlam_pos.le hlamH
  dsimp only at hg_diff
  have hg_err₁ : basisGapLinear BStar ξ - basisGapLinear B ξ ≤ ε / 2 := by
    have h1 : H⁻¹ ^ 98 = H⁻¹ ^ 88 * ε := by dsimp [ε]; ring
    have h2 : H⁻¹ ^ 88 ≤ (1 / 2 : K) :=
      (hpow_anti 1 88 (by decide)).trans (by simpa using hHinv_le_half)
    have h3 : H⁻¹ ^ 98 ≤ (1 / 2 : K) * ε := by
      rw [h1]; exact mul_le_mul_of_nonneg_right h2 hε0
    linarith
  have hg_err₂ :
      (ξ.2 + ε) * (basisGapLinear BStar ξ - basisGapLinear B ξ) ≤ ε ^ 2 / 2 := by
    rcases le_or_gt (basisGapLinear BStar ξ - basisGapLinear B ξ) 0 with hneg | hpos
    · have h1 : (ξ.2 + ε) * (basisGapLinear BStar ξ - basisGapLinear B ξ) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) hneg
      have h2 : 0 ≤ ε ^ 2 / 2 := by positivity
      linarith
    · have hlam_eps : ξ.2 + ε ≤ 2 * H := by linarith
      have h1 : (ξ.2 + ε) * (basisGapLinear BStar ξ - basisGapLinear B ξ) ≤
          (2 * H) * H⁻¹ ^ 98 :=
        mul_le_mul hlam_eps hg_diff hpos.le (by linarith)
      have h2 : (2 * H) * H⁻¹ ^ 98 = 2 * H⁻¹ ^ 97 := by
        have hs : H⁻¹ ^ 98 = H⁻¹ * H⁻¹ ^ 97 := by ring
        rw [hs, show (2 * H) * (H⁻¹ * H⁻¹ ^ 97) = 2 * (H * H⁻¹) * H⁻¹ ^ 97 by ring,
          mul_inv_cancel₀ hH_pos.ne']
        ring
      have h3 : 2 * H⁻¹ ^ 97 ≤ ε ^ 2 / 2 := by
        have he2 : ε ^ 2 = H⁻¹ ^ 20 := by dsimp [ε]; ring
        rw [he2]
        have hs : 2 * H⁻¹ ^ 97 = (2 * H⁻¹ ^ 77) * H⁻¹ ^ 20 := by ring
        rw [hs]
        have h77 : H⁻¹ ^ 77 ≤ (1 / 4 : K) := by
          have h2pow : H⁻¹ ^ 2 ≤ (1 / 2 : K) ^ 2 := pow_le_pow_left₀ hHinv_pos.le hHinv_le_half 2
          exact (hpow_anti 2 77 (by decide)).trans (by norm_num at h2pow ⊢; exact h2pow)
        have hm : 2 * H⁻¹ ^ 77 ≤ (1 / 2 : K) := by linarith
        have hr := mul_le_mul_of_nonneg_right hm (pow_nonneg hHinv_pos.le 20)
        linarith
      exact h1.trans (h2.trans_le h3)
  have hA_err :
      ξ.1 ⬝ᵥ ((basisGapMatrix B + δ • (1 : Matrix (Fin N) (Fin N) K)) *ᵥ ξ.1) -
        ξ.1 ⬝ᵥ (basisGapMatrix BStar *ᵥ ξ.1) ≤ ε ^ 2 / 2 := by
    have hEntry := basisGapMatrix_entry_diff_bound hN BStar B hBStar herr
    dsimp only at hEntry
    let Δ := basisGapMatrix B - basisGapMatrix BStar
    have hquad_Δ : ξ.1 ⬝ᵥ (Δ *ᵥ ξ.1) ≤ 5 * (N : K) ^ 3 * H⁻¹ ^ 98 := by
      have hcancel98 : H ^ 2 * H⁻¹ ^ 100 = H⁻¹ ^ 98 := by
        have hs : H⁻¹ ^ 100 = H⁻¹ ^ 2 * H⁻¹ ^ 98 := by ring
        rw [hs, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hH_pos.ne', one_pow, one_mul]
      have hrow (r : Fin N) :
          ξ.1 r * ((Δ *ᵥ ξ.1) r) ≤ (N : K) * (5 * (N : K) * H⁻¹ ^ 98) := by
        rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
        have hcell (s : Fin N) :
            ξ.1 r * (Δ r s * ξ.1 s) ≤ 5 * (N : K) * H⁻¹ ^ 98 := by
          have hvr : -H ≤ ξ.1 r ∧ ξ.1 r ≤ H := hv r
          have hvs : -H ≤ ξ.1 s ∧ ξ.1 s ≤ H := hv s
          have huv0 := mul_symm_bounds hvr hvs
          have huv : -(H ^ 2) ≤ ξ.1 r * ξ.1 s ∧ ξ.1 r * ξ.1 s ≤ H ^ 2 := by
            simpa only [sq] using huv0
          have hΔ : -(5 * (N : K) * H⁻¹ ^ 100) ≤ Δ r s ∧ Δ r s ≤ 5 * (N : K) * H⁻¹ ^ 100 :=
            hEntry r s
          have hp : ξ.1 r * (Δ r s * ξ.1 s) = Δ r s * (ξ.1 r * ξ.1 s) := by ring
          rw [hp]
          have hm := (mul_symm_bounds hΔ huv).2
          have hRHS : (5 * (N : K) * H⁻¹ ^ 100) * H ^ 2 = 5 * (N : K) * H⁻¹ ^ 98 := by
            calc (5 * (N : K) * H⁻¹ ^ 100) * H ^ 2 = 5 * (N : K) * (H ^ 2 * H⁻¹ ^ 100) := by ring
            _ = 5 * (N : K) * H⁻¹ ^ 98 := by rw [hcancel98]
          rwa [hRHS] at hm
        have hs := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin N)) _
          (5 * (N : K) * H⁻¹ ^ 98) (fun s _ => hcell s)
        simpa [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hs
      have hs := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin N)) _
        ((N : K) * (5 * (N : K) * H⁻¹ ^ 98)) (fun r _ => hrow r)
      simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
      change (∑ r : Fin N, ξ.1 r * (Δ *ᵥ ξ.1) r) ≤ _
      linarith
    have hvv : δ * (ξ.1 ⬝ᵥ ξ.1) ≤ (N : K) * H⁻¹ ^ 48 := by
      have hsq (r : Fin N) : ξ.1 r * ξ.1 r ≤ H ^ 2 := by
        have hvr : -H ≤ ξ.1 r ∧ ξ.1 r ≤ H := hv r
        simpa only [sq] using (mul_symm_bounds hvr hvr).2
      have hs := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin N)) _ (H ^ 2)
        (fun r _ => hsq r)
      simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
      have hm := mul_le_mul_of_nonneg_left hs (pow_nonneg hHinv_pos.le 50 : 0 ≤ δ)
      have hc : δ * ((N : K) * H ^ 2) = (N : K) * H⁻¹ ^ 48 := by
        dsimp [δ]
        have hs50 : H⁻¹ ^ 50 = H⁻¹ ^ 2 * H⁻¹ ^ 48 := by ring
        rw [hs50, show (H⁻¹ ^ 2 * H⁻¹ ^ 48) * ((N : K) * H ^ 2) =
          (N : K) * (H ^ 2 * H⁻¹ ^ 2) * H⁻¹ ^ 48 by ring,
          ← mul_pow, mul_inv_cancel₀ hH_pos.ne', one_pow, mul_one]
      rwa [hc] at hm
    have h1 : 5 * (N : K) ^ 3 * H⁻¹ ^ 98 ≤ H⁻¹ ^ 97 := by
      have hm := mul_le_mul_of_nonneg_right h5N3 (pow_nonneg hHinv_pos.le 98)
      have hc : H * H⁻¹ ^ 98 = H⁻¹ ^ 97 := by
        have hs : H⁻¹ ^ 98 = H⁻¹ * H⁻¹ ^ 97 := by ring
        rw [hs, ← mul_assoc, mul_inv_cancel₀ hH_pos.ne', one_mul]
      rwa [hc] at hm
    have h2 : (N : K) * H⁻¹ ^ 48 ≤ H⁻¹ ^ 47 := by
      have hm := mul_le_mul_of_nonneg_right hN_le_H (pow_nonneg hHinv_pos.le 48)
      have hc : H * H⁻¹ ^ 48 = H⁻¹ ^ 47 := by
        have hs : H⁻¹ ^ 48 = H⁻¹ * H⁻¹ ^ 47 := by ring
        rw [hs, ← mul_assoc, mul_inv_cancel₀ hH_pos.ne', one_mul]
      rwa [hc] at hm
    have h97_47 : H⁻¹ ^ 97 ≤ H⁻¹ ^ 47 := hpow_anti 47 97 (by decide)
    have h47_eps : 2 * H⁻¹ ^ 47 ≤ ε ^ 2 / 2 := by
      have he2 : ε ^ 2 = H⁻¹ ^ 20 := by dsimp [ε]; ring
      rw [he2, show 2 * H⁻¹ ^ 47 = (2 * H⁻¹ ^ 27) * H⁻¹ ^ 20 by ring]
      have h27 : H⁻¹ ^ 27 ≤ (1 / 4 : K) := by
        have h2pow : H⁻¹ ^ 2 ≤ (1 / 2 : K) ^ 2 := pow_le_pow_left₀ hHinv_pos.le hHinv_le_half 2
        exact (hpow_anti 2 27 (by decide)).trans (by norm_num at h2pow ⊢; exact h2pow)
      have hm : 2 * H⁻¹ ^ 27 ≤ (1 / 2 : K) := by linarith
      have hr := mul_le_mul_of_nonneg_right hm (pow_nonneg hHinv_pos.le 20)
      linarith
    have hdecomp :
        ξ.1 ⬝ᵥ ((basisGapMatrix B + δ • (1 : Matrix (Fin N) (Fin N) K)) *ᵥ ξ.1) -
          ξ.1 ⬝ᵥ (basisGapMatrix BStar *ᵥ ξ.1) =
        ξ.1 ⬝ᵥ (Δ *ᵥ ξ.1) + δ * (ξ.1 ⬝ᵥ ξ.1) := by
      have hB_eq : basisGapMatrix B = basisGapMatrix BStar + Δ := by dsimp [Δ]; abel
      rw [hB_eq, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_add, dotProduct_add, dotProduct_smul, smul_eq_mul]
      ring
    rw [hdecomp]
    linarith
  have hcone := shiftedRotatedCone_of_approx_solution
    (basisGapMatrix BStar) (basisGapMatrix B + δ • (1 : Matrix (Fin N) (Fin N) K))
    (basisGapLinear BStar) (basisGapLinear B) hε0 hlam_pos.le hgStar_nonneg hexact
    hg_err₁ hg_err₂ hA_err
  exact ⟨⟨hv, hlamH, hbox, hcone⟩, hthr⟩

/-- **Exact Positive-Slot Perspective Convex-QP Label Theorem (`quadratic.tex` §6.2)**:
Under `H^{-100}` calibration accuracy (`N ≥ 1`, `H = 2^{100 N^2}`, `ε = H^{-10}`, `δ = H^{-50}`),
whenever a scaled normalized solution circuit `y_* = rowComb BStar ξ` attains `(1/3 : K) ≤ y_* sl`
at a surplus-maximizing slot `sl ∈ {.inl i, .inr i}`, the positive-slot bounded-polyhedron
perspective convex QP `∃ ξBar s₀, InSignedSlotPerspectiveQP B δ H ε (.inl i) ξBar s₀` holds **if
and only if** `sl = .inl i` (succeeding for `h = +1` and failing for `h = -1`). -/
theorem calibrated_lcp_label_exact {N : Nat} (hN : 1 ≤ N)
    (BStar B : Matrix (Fin (N + 1)) (Fin N ⊕ Fin N) K)
    (hPSDStar : IsMonotoneMatrix (basisGapMatrix BStar))
    (hBStar : ∀ r sl, -2 ≤ BStar r sl ∧ BStar r sl ≤ 2)
    (herr : ∀ r sl,
      let H : K := (2 : K) ^ (100 * N ^ 2);
      -(H⁻¹ ^ 100) ≤ B r sl - BStar r sl ∧ B r sl - BStar r sl ≤ H⁻¹ ^ 100)
    {ξ : (Fin N → K) × K}
    (hv : ∀ r : Fin N,
      let H : K := (2 : K) ^ (100 * N ^ 2);
      -H ≤ ξ.1 r ∧ ξ.1 r ≤ H)
    (hlam_pos : 0 < ξ.2)
    (hlamH : ξ.2 ≤ (2 : K) ^ (100 * N ^ 2))
    (hyStar_box : ∀ sl : Fin N ⊕ Fin N, 0 ≤ rowComb BStar ξ sl ∧ rowComb BStar ξ sl ≤ 1)
    (hyStar_gap : slotGap (rowComb BStar ξ) = 0)
    (i : Fin N) (positiveMax : Bool)
    (hsurplus :
      (1 / 3 : K) ≤ rowComb BStar ξ (if positiveMax then .inl i else .inr i)) :
    let H : K := (2 : K) ^ (100 * N ^ 2)
    let ε : K := H⁻¹ ^ 10
    let δ : K := H⁻¹ ^ 50
    (∃ ξBar s₀, InSignedSlotPerspectiveQP B δ H ε (.inl i) ξBar s₀) ↔ positiveMax = true := by
  intro H ε δ
  have hH_pos : (0 : K) < H := pow_pos (by norm_num) (100 * N ^ 2)
  have hε_pos : (0 : K) < ε := pow_pos (inv_pos.mpr hH_pos) 10
  have hδ_nonneg : (0 : K) ≤ δ := pow_nonneg (inv_nonneg.mpr hH_pos.le) 50
  have hB3 := calibrated_approx_entry_le_three hN BStar B hBStar herr
  have hPSD_shift := calibrated_approx_basis_psd_shift hN BStar B hPSDStar hBStar herr
  obtain ⟨hcand, hthr⟩ := calibrated_lcp_circuit_candidate hN BStar B hPSDStar hBStar herr
    hv hlam_pos hlamH hyStar_box hyStar_gap
  cases positiveMax with
  | true =>
    simp only [ite_true] at hsurplus
    simp only [iff_true]
    exact (signedSlotCandidate_perspective_iff B δ hH_pos.le hε_pos (.inl i)).mp
      ⟨ξ, hcand, hthr (.inl i) hsurplus⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false] at hsurplus ⊢
    simp only [iff_false]
    have hinr : ∃ ξBar₂ s₂, InSignedSlotPerspectiveQP B δ H ε (.inr i) ξBar₂ s₂ :=
      (signedSlotCandidate_perspective_iff B δ hH_pos.le hε_pos (.inr i)).mp
        ⟨ξ, hcand, hthr (.inr i) hsurplus⟩
    have hexcl := calibrated_perspectiveQP_excludes_conflicting_labels hN B hδ_nonneg
      hPSD_shift hB3 i
    intro hinl
    exact hexcl ⟨hinl, hinr⟩

/-! ## Section 4: Two-LP Initial Feasibility and Price-Sign Support Recovery (`quadratic.tex` §6.2) -/

/-- Call-1 `(2N × N)` LP constraint matrix for Monotone LCP linear feasibility `-z ≤ 0 ∧ -M z ≤ q`. -/
def lcpLinearMatrix {N : Nat} (M : Matrix (Fin N) (Fin N) K) :
    Matrix (Fin (N + N)) (Fin N) K :=
  Matrix.of fun r j =>
    Fin.addCases (fun i => if i = j then (-1 : K) else 0) (fun i => -M i j) r

/-- Call-1 `2N`-vector right-hand side `(0, q)` for `-z ≤ 0 ∧ -M z ≤ q`. -/
def lcpLinearRHS {N : Nat} (q : Fin N → K) : Fin (N + N) → K :=
  Fin.addCases (fun _ => (0 : K)) q

/-- Exact equivalence between `LPFeasible (lcpLinearMatrix M) (lcpLinearRHS q)` and
`MonotoneLCPLinearFeasible M q`. -/
theorem lpFeasible_lcpLinear_iff {N : Nat} (M : Matrix (Fin N) (Fin N) K) (q z : Fin N → K) :
    LPFeasible (lcpLinearMatrix M) (lcpLinearRHS q) z ↔ MonotoneLCPLinearFeasible M q z := by
  have hrow1 (i : Fin N) :
      ((lcpLinearMatrix M) *ᵥ z) (Fin.castAdd N i) = -z i := by
    simp only [lcpLinearMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.addCases_left]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hrow2 (i : Fin N) :
      ((lcpLinearMatrix M) *ᵥ z) (Fin.natAdd N i) = -(M *ᵥ z) i := by
    simp only [lcpLinearMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.addCases_right,
      neg_mul, Finset.sum_neg_distrib]
  constructor
  · intro h
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have hi := h (Fin.castAdd N i)
      rw [hrow1 i] at hi
      simp only [lcpLinearRHS, Fin.addCases_left] at hi
      change 0 ≤ z i
      linarith
    · have hi := h (Fin.natAdd N i)
      rw [hrow2 i] at hi
      simp only [lcpLinearRHS, Fin.addCases_right] at hi
      change 0 ≤ (M *ᵥ z) i + q i
      linarith
  · rintro ⟨hz, hw⟩ r
    refine Fin.addCases (fun i => ?_) (fun i => ?_) r
    · rw [hrow1 i]; simp only [lcpLinearRHS, Fin.addCases_left]
      have hzi : 0 ≤ z i := hz i
      linarith
    · rw [hrow2 i]; simp only [lcpLinearRHS, Fin.addCases_right]
      have hwi : 0 ≤ (M *ᵥ z) i + q i := hw i
      linarith

/-- Extracting the `MonotoneLCPCertificate M q u` from a Farkas certificate of
`(lcpLinearMatrix M, lcpLinearRHS q)`. -/
theorem monotoneLCPCertificate_of_lpCertificate_lcpLinear {N : Nat}
    (M : Matrix (Fin N) (Fin N) K) (q : Fin N → K) {y : Fin (N + N) → K}
    (hy : LPCertificate (lcpLinearMatrix M) (lcpLinearRHS q) y) :
    let u : Fin N → K := fun i => y (Fin.natAdd N i)
    MonotoneLCPCertificate M q u ∧ q ⬝ᵥ u = lcpLinearRHS q ⬝ᵥ y := by
  rcases hy with ⟨hy0, hATy, hby⟩
  let v : Fin N → K := fun i => y (Fin.castAdd N i)
  let u : Fin N → K := fun i => y (Fin.natAdd N i)
  have hcol (j : Fin N) : -v j - (M.transpose *ᵥ u) j = 0 := by
    have hj := congrFun hATy j
    simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      lcpLinearMatrix, Matrix.of_apply] at hj
    rw [Fin.sum_univ_add] at hj
    simp only [Fin.addCases_left, Fin.addCases_right] at hj
    have hvj : (∑ i : Fin N, (if i = j then (-1 : K) else 0) * y (Fin.castAdd N i)) = -v j := by
      rw [Finset.sum_eq_single j]
      · simp [v]
      · intro i _ hij; simp [hij]
      · intro hj'; exact (hj' (Finset.mem_univ j)).elim
    have huj : (∑ i : Fin N, (-M i j) * y (Fin.natAdd N i)) = -(M.transpose *ᵥ u) j := by
      simp [Matrix.mulVec, dotProduct, u, neg_mul, Finset.sum_neg_distrib]
    rw [hvj, huj] at hj
    linarith
  have hdot : lcpLinearRHS q ⬝ᵥ y = q ⬝ᵥ u := by
    simp only [dotProduct, lcpLinearRHS]
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right, zero_mul, Finset.sum_const_zero, zero_add]
    rfl
  refine ⟨⟨fun i => hy0 (Fin.natAdd N i), fun j => ?_, by linarith⟩, hdot.symm⟩
  have hcj := hcol j
  have hvj0 : 0 ≤ v j := hy0 (Fin.castAdd N j)
  change (M.transpose *ᵥ u) j ≤ 0
  linarith

/-- Call-2 `(3N × N)` sign-restricted LP matrix (`quadratic.tex` §6.2, lines 247–253):
enforces `-z ≤ 0`, `-M z ≤ q`, and for each `i : Fin N`, `(M z)_i ≤ -q_i` when `σ i = true` or
`z_i ≤ 0` when `σ i = false`. -/
def lcpSignRestrictedMatrix {N : Nat} (M : Matrix (Fin N) (Fin N) K) (σ : Fin N → Bool) :
    Matrix (Fin ((N + N) + N)) (Fin N) K :=
  Matrix.of fun r j =>
    Fin.addCases
      (fun r₀ => lcpLinearMatrix M r₀ j)
      (fun i => if σ i then M i j else (if i = j then 1 else 0))
      r

/-- Call-2 `3N`-vector sign-restricted LP right-hand side. -/
def lcpSignRestrictedRHS {N : Nat} (q : Fin N → K) (σ : Fin N → Bool) :
    Fin ((N + N) + N) → K :=
  Fin.addCases
    (lcpLinearRHS q)
    (fun i => if σ i then -q i else 0)

/-- **Soundness of Sign-Restricted LP Support Recovery (`quadratic.tex` §6.2)**:
Every LP-feasible point `z` of `(lcpSignRestrictedMatrix M σ, lcpSignRestrictedRHS q σ)` is an
exact `MonotoneLCPSolution M q z`. -/
theorem monotoneLCPSolution_of_lpFeasible_signRestricted {N : Nat}
    (M : Matrix (Fin N) (Fin N) K) (q : Fin N → K) (σ : Fin N → Bool)
    {z : Fin N → K}
    (hz : LPFeasible (lcpSignRestrictedMatrix M σ) (lcpSignRestrictedRHS q σ) z) :
    MonotoneLCPSolution M q z := by
  have hlin : LPFeasible (lcpLinearMatrix M) (lcpLinearRHS q) z := fun r₀ => by
    have hr := hz (Fin.castAdd N r₀)
    simpa [lcpSignRestrictedMatrix, lcpSignRestrictedRHS, Matrix.mulVec, dotProduct] using hr
  obtain ⟨hz0, hw0⟩ := (lpFeasible_lcpLinear_iff M q z).mp hlin
  rw [monotoneLCPSolution_iff_coordwise]
  refine ⟨hz0, hw0, fun i => ?_⟩
  have hthird := hz (Fin.natAdd (N + N) i)
  cases hσ : σ i with
  | true =>
    have hMz : (M *ᵥ z) i ≤ -q i := by
      simpa [lcpSignRestrictedMatrix, lcpSignRestrictedRHS, hσ, Matrix.mulVec, dotProduct]
        using hthird
    have hwi0 : 0 ≤ (M *ᵥ z) i + q i := hw0 i
    have hwi : (M *ᵥ z + q) i = 0 := by
      change (M *ᵥ z) i + q i = 0
      linarith
    rw [hwi, mul_zero]
  | false =>
    have hzi_le : z i ≤ 0 := by
      simp only [lcpSignRestrictedMatrix, lcpSignRestrictedRHS, hσ, Matrix.mulVec, dotProduct,
        Matrix.of_apply, Fin.addCases_right, Bool.false_eq_true, ite_false] at hthird
      rw [Finset.sum_eq_single i] at hthird
      · simpa using hthird
      · intro j _ hji; simp [Ne.symm hji]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    have hzi : z i = 0 := le_antisymm hzi_le (hz0 i)
    rw [hzi, zero_mul]

/-- **Completeness of Sign-Restricted LP Support Recovery from Price-Game Demands
(`quadratic.tex` §6.2, lines 245–254)**:
If `z₀` is a `MonotoneLCPSolution M q z₀` and `x : Fin N → K` satisfies the extremal price-game
postcondition on `support(z₀, M *ᵥ z₀ + q)` (`0 < z₀ i → 1 ≤ x i` and
`0 < (M *ᵥ z₀ + q) i → x i ≤ -1`), then `σ i := decide (0 ≤ x i)` makes `z₀` LP-feasible for
`(lcpSignRestrictedMatrix M σ, lcpSignRestrictedRHS q σ)`. -/
theorem lpFeasible_signRestricted_of_priceDemands {N : Nat}
    (M : Matrix (Fin N) (Fin N) K) (q : Fin N → K)
    {z₀ x : Fin N → K}
    (hz₀ : MonotoneLCPSolution M q z₀)
    (hpos_demand : ∀ i : Fin N, 0 < z₀ i → 1 ≤ x i)
    (hneg_demand : ∀ i : Fin N, 0 < (M *ᵥ z₀ + q) i → x i ≤ -1) :
    let σ : Fin N → Bool := fun i => decide (0 ≤ x i)
    LPFeasible (lcpSignRestrictedMatrix M σ) (lcpSignRestrictedRHS q σ) z₀ := by
  intro σ r
  obtain ⟨hz0, hw0, hcomp⟩ := (monotoneLCPSolution_iff_coordwise M q z₀).mp hz₀
  have hlin := (lpFeasible_lcpLinear_iff M q z₀).mpr ⟨hz0, hw0⟩
  refine Fin.addCases (fun r₀ => ?_) (fun i => ?_) r
  · have hr := hlin r₀
    simpa [lcpSignRestrictedMatrix, lcpSignRestrictedRHS, Matrix.mulVec, dotProduct] using hr
  · by_cases hx : 0 ≤ x i
    · have hσ : σ i = true := decide_eq_true hx
      have hw_zero : (M *ᵥ z₀ + q) i = 0 := by
        by_contra hne
        have hpos : 0 < (M *ᵥ z₀ + q) i := lt_of_le_of_ne (hw0 i) (Ne.symm hne)
        have hxi := hneg_demand i hpos
        linarith
      simp only [lcpSignRestrictedMatrix, lcpSignRestrictedRHS, hσ, ite_true,
        Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.addCases_right]
      change (M *ᵥ z₀) i ≤ -q i
      change (M *ᵥ z₀) i + q i = 0 at hw_zero
      linarith
    · have hσ : σ i = false := decide_eq_false hx
      have hz_zero : z₀ i = 0 := by
        by_contra hne
        have hpos : 0 < z₀ i := lt_of_le_of_ne (hz0 i) (Ne.symm hne)
        have hxi := hpos_demand i hpos
        linarith
      simp only [lcpSignRestrictedMatrix, lcpSignRestrictedRHS, hσ, Bool.false_eq_true, ite_false,
        Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.addCases_right]
      rw [Finset.sum_eq_single i]
      · simp [hz_zero]
      · intro j _ hji; simp [Ne.symm hji]
      · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- **End-to-End Two-LP + Price-Sign Reduction for Monotone LCP (`quadratic.tex` §6.2)**:
Combines Call 1 (`lcpLinearMatrix`) and Call 2 (`lcpSignRestrictedMatrix`): either Call 1 produces a
normalized `MonotoneLCPCertificate M q u` (`q ⬝ᵥ u = -1`), or given any price vector `x` meeting
unit demands on the support of a solution `z₀`, the Call-2 LP is guaranteed feasible (excluding
any Farkas certificate) and **every** feasible solution returned by Call 2 is an exact
`MonotoneLCPSolution M q z`. -/
theorem monotoneLCP_twoLP_signOracle_reduction {N : Nat}
    (M : Matrix (Fin N) (Fin N) K) (q : Fin N → K)
    (call1 : (∃ z₁, LPFeasible (lcpLinearMatrix M) (lcpLinearRHS q) z₁) ∨
      ∃ y₁, LPCertificate (lcpLinearMatrix M) (lcpLinearRHS q) y₁ ∧
        lcpLinearRHS q ⬝ᵥ y₁ = -1)
    (priceOracle : (∃ z₁, MonotoneLCPLinearFeasible M q z₁) →
      ∃ z₀ x : Fin N → K,
        MonotoneLCPSolution M q z₀ ∧
        (∀ i : Fin N, 0 < z₀ i → 1 ≤ x i) ∧
        (∀ i : Fin N, 0 < (M *ᵥ z₀ + q) i → x i ≤ -1)) :
    (∃ u : Fin N → K, MonotoneLCPCertificate M q u ∧ q ⬝ᵥ u = -1) ∨
      ∃ σ : Fin N → Bool,
        (∃ z₀, LPFeasible (lcpSignRestrictedMatrix M σ) (lcpSignRestrictedRHS q σ) z₀) ∧
        (¬ ∃ y₂, LPCertificate (lcpSignRestrictedMatrix M σ) (lcpSignRestrictedRHS q σ) y₂) ∧
        ∀ z, LPFeasible (lcpSignRestrictedMatrix M σ) (lcpSignRestrictedRHS q σ) z →
          MonotoneLCPSolution M q z := by
  rcases call1 with ⟨z₁, hz₁⟩ | ⟨y₁, hy₁, hnorm₁⟩
  · right
    obtain ⟨z₀, x, hz₀, hpos, hneg⟩ :=
      priceOracle ⟨z₁, (lpFeasible_lcpLinear_iff M q z₁).mp hz₁⟩
    let σ : Fin N → Bool := fun i => decide (0 ≤ x i)
    have hfeas₀ : LPFeasible (lcpSignRestrictedMatrix M σ) (lcpSignRestrictedRHS q σ) z₀ :=
      lpFeasible_signRestricted_of_priceDemands M q hz₀ hpos hneg
    refine ⟨σ, ⟨z₀, hfeas₀⟩, ?_, fun z hz => monotoneLCPSolution_of_lpFeasible_signRestricted M q σ hz⟩
    rintro ⟨y₂, hy₂⟩
    exact lpCertificate_excludes_feasible _ _ hy₂ ⟨z₀, hfeas₀⟩
  · left
    obtain ⟨hcert, hdot⟩ := monotoneLCPCertificate_of_lpCertificate_lcpLinear M q hy₁
    exact ⟨fun i => y₁ (Fin.natAdd N i), hcert, hdot.trans hnorm₁⟩

end PairedSlotCalibrationAndPricing

end TruthMines.StronglyPolynomialConvexOptimization
