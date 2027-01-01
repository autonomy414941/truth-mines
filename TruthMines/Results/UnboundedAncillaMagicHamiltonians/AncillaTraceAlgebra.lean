/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import TruthMines.Results.UnboundedAncillaMagicHamiltonians.Statement
public import TruthMines.Core.InformationTheory.Quantum.Stabilizer.PermutationClifford
public import TruthMines.Core.InformationTheory.Quantum.Separability.Duality

/-!
# Ancilla trace and projector identities for the magic-state proof

The shared Clifford and Pauli theory has moved to Core. The original problem-specific
projector and ancilla-register trace formulas remain here, including the density
constructor and the duality between tracing out ancillas and padding a Pauli string.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.UnboundedAncillaMagicHamiltonians

open Matrix
open scoped BigOperators ComplexOrder Kronecker
open TruthMines.Core
open TruthMines.Core.LinearAlgebra
open TruthMines.Core.InformationTheory.Quantum
theorem pureProjMat_apply {ι : Type*} (ψ : ι → ℂ) (i j : ι) :
    pureProjMat ψ i j = ψ i * star (ψ j) := rfl

theorem pureProjMat_conjTranspose {ι : Type*} (ψ : ι → ℂ) :
    (pureProjMat ψ)ᴴ = pureProjMat ψ :=
  (pureProj_isHermitian ψ).eq

theorem trace_mul_pureProjMat {ι : Type*} [Fintype ι]
    (H : Matrix ι ι ℂ) (ψ : ι → ℂ) :
    (H * pureProjMat ψ).trace = star ψ ⬝ᵥ (H *ᵥ ψ) :=
  trace_mul_pureProj H ψ

theorem trace_pureProjMat_mul {ι : Type*} [Fintype ι]
    (ψ : ι → ℂ) (H : Matrix ι ι ℂ) :
    (pureProjMat ψ * H).trace = star ψ ⬝ᵥ (H *ᵥ ψ) := by
  rw [Matrix.trace_mul_comm, trace_mul_pureProjMat]

theorem mul_pureProjMat_conjTranspose {ι : Type*} [Fintype ι]
    (U : Matrix ι ι ℂ) (ψ : ι → ℂ) :
    U * pureProjMat ψ * Uᴴ = pureProjMat (U *ᵥ ψ) :=
  mul_pureProj_mul_conjTranspose U ψ

/-- Density matrix `Tr_A(|Ψ⟩⟨Ψ|)` obtained by tracing out `A` ancilla qubits from a unit vector `Ψ`. -/
def densityOfPureAncilla (N A : ℕ) {Ψ : QubitBasis (N + A) → ℂ}
    (hΨ : ∑ x : QubitBasis (N + A), ‖Ψ x‖ ^ 2 = 1) :
    DensityMatrix (QubitBasis N) where
  mat := partialTraceAncillaMat N A (pureProjMat Ψ)
  posSemidef := by
    unfold partialTraceAncillaMat
    refine posSemidef_partialTraceRight ?_
    exact (Matrix.posSemidef_vecMulVec_self_star Ψ).submatrix (splitBasis N A)
  trace_one := by
    unfold partialTraceAncillaMat
    rw [trace_partialTraceRight]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply, pureProjMat_apply]
    have hcomp := (splitBasis N A).sum_comp (fun x => Ψ x * star (Ψ x))
    rw [hcomp]
    simpa [DensityMatrix.pureVec, Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply] using
      (DensityMatrix.pureVec hΨ).trace_one

theorem partialTraceAncillaMat_zero (N : ℕ)
    (M : Matrix (QubitBasis (N + 0)) (QubitBasis (N + 0)) ℂ) :
    partialTraceAncillaMat N 0 M = M := by
  ext x y
  simp only [partialTraceAncillaMat, partialTraceRight, Matrix.of_apply, Matrix.submatrix_apply]
  have huniq : (Finset.univ : Finset (QubitBasis 0)) = {allZeroBasis 0} := by
    ext z
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    funext j; exact Fin.elim0 j
  rw [huniq, Finset.sum_singleton]
  have hx : splitBasis N 0 (x, allZeroBasis 0) = x := by
    funext i; simp [splitBasis]
  have hy : splitBasis N 0 (y, allZeroBasis 0) = y := by
    funext i; simp [splitBasis]
  rw [hx, hy]

/-- Pad an `N`-qubit Pauli index string with `A` trailing identities (`0`). -/
def padPauli (N A : ℕ) (p : Fin N → Fin 4) : Fin (N + A) → Fin 4 :=
  fun i => if h : i.1 < N then p ⟨i.1, h⟩ else 0

theorem pauliString_padPauli_split (N A : ℕ) (p : Fin N → Fin 4)
    (x₁ y₁ : QubitBasis N) (x₂ y₂ : QubitBasis A) :
    pauliString (padPauli N A p) (splitBasis N A (x₁, x₂)) (splitBasis N A (y₁, y₂)) =
      if x₂ = y₂ then pauliString p x₁ y₁ else 0 := by
  rw [pauliString_apply]
  let e : Fin N ⊕ Fin A ≃ Fin (N + A) := finSumFinEquiv
  rw [← Equiv.prod_comp e]
  rw [Fintype.prod_sum_type]
  have hL : (∏ i : Fin N,
      pauliMatrix (padPauli N A p (e (Sum.inl i)))
        (bitToFin2 (splitBasis N A (x₁, x₂) (e (Sum.inl i))))
        (bitToFin2 (splitBasis N A (y₁, y₂) (e (Sum.inl i))))) = pauliString p x₁ y₁ := by
    rw [pauliString_apply]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hi : (e (Sum.inl i)).1 = i.1 := rfl
    have hlt : i.1 < N := i.2
    simp [e, padPauli, splitBasis, hlt]
  have hR : (∏ j : Fin A,
      pauliMatrix (padPauli N A p (e (Sum.inr j)))
        (bitToFin2 (splitBasis N A (x₁, x₂) (e (Sum.inr j))))
        (bitToFin2 (splitBasis N A (y₁, y₂) (e (Sum.inr j))))) =
      if x₂ = y₂ then (1 : ℂ) else 0 := by
    have hterm : ∀ j : Fin A,
        pauliMatrix (padPauli N A p (e (Sum.inr j)))
          (bitToFin2 (splitBasis N A (x₁, x₂) (e (Sum.inr j))))
          (bitToFin2 (splitBasis N A (y₁, y₂) (e (Sum.inr j)))) =
        pauliMatrix 0 (bitToFin2 (x₂ j)) (bitToFin2 (y₂ j)) := by
      intro j
      have hj : (e (Sum.inr j)).1 = N + j.1 := rfl
      have hnlt : ¬ (N + j.1 < N) := by omega
      simp [e, padPauli, splitBasis, hnlt]
    simp_rw [hterm]
    have h0 := congr_fun (congr_fun (pauliString_zero A) x₂) y₂
    rw [pauliString_apply] at h0
    rw [h0]
    by_cases hxy : x₂ = y₂
    · subst hxy; simp
    · simp [hxy, Matrix.one_apply_ne hxy]
  rw [hL, hR]
  by_cases hxy : x₂ = y₂ <;> simp [hxy]

/-- Lift an `N`-qubit operator `H` to `N + A` qubits as `H ⊗ I_{2^A}` via `splitBasis N A`. -/
def liftSystemMat (N A : ℕ) (H : Matrix (QubitBasis N) (QubitBasis N) ℂ) :
    Matrix (QubitBasis (N + A)) (QubitBasis (N + A)) ℂ :=
  (H ⊗ₖ (1 : Matrix (QubitBasis A) (QubitBasis A) ℂ)).submatrix
    (splitBasis N A).symm (splitBasis N A).symm

theorem trace_partialTraceAncillaMat_mul (N A : ℕ)
    (M : Matrix (QubitBasis (N + A)) (QubitBasis (N + A)) ℂ)
    (H : Matrix (QubitBasis N) (QubitBasis N) ℂ) :
    (partialTraceAncillaMat N A M * H).trace = (M * liftSystemMat N A H).trace := by
  unfold partialTraceAncillaMat liftSystemMat
  have h1 : (partialTraceRight (M.submatrix (splitBasis N A) (splitBasis N A)) * H).trace =
      hsInner Hᴴ (partialTraceRight (M.submatrix (splitBasis N A) (splitBasis N A))) := by
    rw [Matrix.trace_mul_comm]; simp [hsInner]
  rw [h1, hsInner_partialTraceRight]
  simp only [hsInner, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_one, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.submatrix_apply]
  have hcomp1 := ((splitBasis N A).sum_comp (fun u : QubitBasis (N + A) =>
    (∑ v : QubitBasis (N + A),
      M u v * (H ⊗ₖ (1 : Matrix (QubitBasis A) (QubitBasis A) ℂ))
        ((splitBasis N A).symm v) ((splitBasis N A).symm u) : ℂ))).symm
  rw [hcomp1]
  have hcomp2 : ∀ p : QubitBasis N × QubitBasis A,
      (∑ v : QubitBasis (N + A),
        M (splitBasis N A p) v * (H ⊗ₖ (1 : Matrix (QubitBasis A) (QubitBasis A) ℂ))
          ((splitBasis N A).symm v) ((splitBasis N A).symm (splitBasis N A p))) =
      ∑ q : QubitBasis N × QubitBasis A,
        M (splitBasis N A p) (splitBasis N A q) *
          (H ⊗ₖ (1 : Matrix (QubitBasis A) (QubitBasis A) ℂ)) q p := by
    intro p
    rw [← (splitBasis N A).sum_comp (fun v : QubitBasis (N + A) =>
      (M (splitBasis N A p) v * (H ⊗ₖ (1 : Matrix (QubitBasis A) (QubitBasis A) ℂ))
        ((splitBasis N A).symm v) ((splitBasis N A).symm (splitBasis N A p)) : ℂ))]
    refine Finset.sum_congr rfl fun q _ => by simp only [Equiv.symm_apply_apply]
  simp_rw [hcomp2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => mul_comm _ _

theorem liftSystemMat_pauliString (N A : ℕ) (p : Fin N → Fin 4) :
    liftSystemMat N A (pauliString p) = pauliString (padPauli N A p) := by
  ext u v
  obtain ⟨⟨x₁, x₂⟩, rfl⟩ := (splitBasis N A).surjective u
  obtain ⟨⟨y₁, y₂⟩, rfl⟩ := (splitBasis N A).surjective v
  rw [pauliString_padPauli_split]
  simp only [liftSystemMat, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply]
  by_cases h : x₂ = y₂ <;> simp [h]

theorem trace_partialTraceAncillaMat_mul_pauliString (N A : ℕ)
    (M : Matrix (QubitBasis (N + A)) (QubitBasis (N + A)) ℂ) (p : Fin N → Fin 4) :
    (partialTraceAncillaMat N A M * pauliString p).trace =
      (M * pauliString (padPauli N A p)).trace := by
  rw [trace_partialTraceAncillaMat_mul, liftSystemMat_pauliString]


end TruthMines.Results.UnboundedAncillaMagicHamiltonians
