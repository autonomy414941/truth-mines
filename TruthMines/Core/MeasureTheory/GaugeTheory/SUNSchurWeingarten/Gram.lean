module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten.SchurWeyl
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.PosDef

/-! # The unitary Weingarten Gram matrix in every range

The columns of the synthesis matrix are the actual place-permutation
operators in matrix-entry coordinates. Their Gram matrix is proved
to have entries N to the number of cycles of the relative permutation.
The Moore–Penrose inverse is the Hermitian functional calculus with
reciprocal on nonzero eigenvalues (and zero at zero). No invertibility
assumption is made.

See Collins, Proc. ICM 2022, vol. 4, Theorems 2.2–2.3 (Gram and
pseudoinverse formulation of the Weingarten calculus).
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators Matrix ComplexOrder
open Matrix Finset Equiv
namespace TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten

variable {N k : ℕ}

/-- The number of permutation cycles, including singleton fixed points,
using Mathlib's actual same-cycle equivalence relation. -/
def cycleCount (σ : Equiv.Perm (Fin k)) : ℕ :=
  Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ))

/-- Colorings fixed by a place permutation are functions on its actual cycle quotient. -/
def fixedColorEquiv {α : Type*} [Finite α] (σ : Equiv.Perm α) :
    {i : α → Fin N // i ∘ σ = i} ≃ (Quotient (Equiv.Perm.SameCycle.setoid σ) → Fin N) where
  toFun i := Quotient.lift i.val (fun a b hab => by
    change σ.SameCycle a b at hab
    obtain ⟨n,rfl⟩ := hab.exists_nat_pow_eq
    clear hab
    have h (t : α) : i.val (σ t) = i.val t := congrFun i.property t
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, h, ih])
  invFun f := ⟨fun t => f (Quotient.mk _ t), by
    funext t
    change f (Quotient.mk _ (σ t)) = f (Quotient.mk _ t)
    congr 1
    exact Quotient.sound ⟨-1,by simp⟩⟩
  left_inv i := by apply Subtype.ext; funext t; rfl
  right_inv f := by funext x; induction x using Quotient.inductionOn; rfl

private theorem fixed_color_card (σ : Equiv.Perm (Fin k)) :
    Nat.card {i : MultiIndex N k // i ∘ σ = i} = N ^ cycleCount σ := by
  rw [Nat.card_congr (fixedColorEquiv (N := N) σ)]
  classical
  let _ : Fintype (Quotient (Equiv.Perm.SameCycle.setoid σ)) := Fintype.ofFinite _
  simp [cycleCount, Nat.card_eq_fintype_card]

theorem trace_placeMatrix (σ : Equiv.Perm (Fin k)) :
    (placeMatrix (N := N) σ).trace = (N : ℂ) ^ cycleCount σ := by
  change (((placePerm σ)⁻¹).permMatrix ℂ).trace = _
  rw [Matrix.trace_permutation, ← Nat.card_coe_set_eq]
  change (Nat.card {i : MultiIndex N k // i ∘ σ = i} : ℂ) = _
  rw [fixed_color_card]
  push_cast
  rfl

/-- Pair indices for entries in the tensor-power endomorphism algebra. -/
abbrev PairIndex (N k : ℕ) := MultiIndex N k × MultiIndex N k

/-- Entry-coordinate synthesis with all permutation operators as columns. -/
def synthesis (N k : ℕ) :
    Matrix (PairIndex N k) (Equiv.Perm (Fin k)) ℂ :=
  Matrix.of (fun i σ => placeMatrix σ i.1 i.2)

/-- Gram matrix of the permutation vectors, without a stable-range assumption. -/
def gram (N k : ℕ) : Matrix (Equiv.Perm (Fin k)) (Equiv.Perm (Fin k)) ℂ :=
  (synthesis N k)ᴴ * synthesis N k

theorem gram_hermitian (N k : ℕ) : (gram N k).IsHermitian :=
  Matrix.isHermitian_conjTranspose_mul_self _

theorem gram_posSemidef (N k : ℕ) : (gram N k).PosSemidef :=
  Matrix.posSemidef_conjTranspose_mul_self _

/-- The exact cycle-count Gram entries. -/
theorem gram_entry (σ τ : Equiv.Perm (Fin k)) :
    gram N k σ τ = (N : ℂ) ^ cycleCount (σ⁻¹ * τ) := by
  have h : gram N k σ τ = ((placeMatrix (N := N) σ)ᴴ * placeMatrix τ).trace := by
    simp only [gram, synthesis, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type]
    exact Finset.sum_comm
  rw [h, placeMatrix_adjoint, ← map_mul, trace_placeMatrix]

/-- The Weingarten matrix: spectral Moore–Penrose inverse of the actual Gram.
The ordinary reciprocal on ℝ is already zero at zero. -/
def weingartenMatrix (N k : ℕ) : Matrix (Equiv.Perm (Fin k)) (Equiv.Perm (Fin k)) ℂ :=
  (gram_hermitian N k).cfc (fun x => x⁻¹)

private def spectralConjugation (N k : ℕ) :
    Matrix (Equiv.Perm (Fin k)) (Equiv.Perm (Fin k)) ℂ ≃⋆ₐ[ℂ]
      Matrix (Equiv.Perm (Fin k)) (Equiv.Perm (Fin k)) ℂ :=
  Unitary.conjStarAlgAut ℂ _ (gram_hermitian N k).eigenvectorUnitary

private theorem gram_spectral (N k : ℕ) :
    gram N k = spectralConjugation N k
      (Matrix.diagonal fun i => ((gram_hermitian N k).eigenvalues i : ℂ)) :=
  (gram_hermitian N k).spectral_theorem

private theorem weingarten_spectral (N k : ℕ) :
    weingartenMatrix N k = spectralConjugation N k
      (Matrix.diagonal fun i => (((gram_hermitian N k).eigenvalues i)⁻¹ : ℝ)) := rfl

theorem weingartenMatrix_hermitian (N k : ℕ) : (weingartenMatrix N k).IsHermitian := by
  rw [Matrix.IsHermitian, ← Matrix.star_eq_conjTranspose, weingarten_spectral, ← map_star]
  congr 1
  rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
  congr 1
  funext i
  simp

theorem gram_weingarten_commute (N k : ℕ) : Commute (gram N k) (weingartenMatrix N k) := by
  rw [gram_spectral, weingarten_spectral]
  apply Commute.map
  apply Matrix.ext
  intro i j
  simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  split_ifs <;> ring

theorem gram_weingarten_gram (N k : ℕ) :
    gram N k * weingartenMatrix N k * gram N k = gram N k := by
  rw [gram_spectral, weingarten_spectral, ← map_mul, ← map_mul]
  congr 1
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  push_cast
  by_cases h : (gram_hermitian N k).eigenvalues i = 0 <;> simp [h]

theorem weingarten_gram_weingarten (N k : ℕ) :
    weingartenMatrix N k * gram N k * weingartenMatrix N k = weingartenMatrix N k := by
  rw [gram_spectral, weingarten_spectral, ← map_mul, ← map_mul]
  congr 1
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  push_cast
  by_cases h : (gram_hermitian N k).eigenvalues i = 0 <;> simp [h]

/-- The matrix synthesis times the inverse Gram and Gram is the synthesis,
also when the Gram has a nontrivial kernel. -/
theorem synthesis_weingarten_gram (N k : ℕ) :
    synthesis N k * weingartenMatrix N k * gram N k = synthesis N k := by
  have h : gram N k * (weingartenMatrix N k * gram N k - 1) = 0 := by
    rw [mul_sub, ← Matrix.mul_assoc, gram_weingarten_gram, mul_one, sub_self]
  have h' := (Matrix.conjTranspose_mul_self_mul_eq_zero (synthesis N k)
    (weingartenMatrix N k * gram N k - 1)).mp h
  rw [Matrix.mul_sub, ← Matrix.mul_assoc, Matrix.mul_one, sub_eq_zero] at h'
  exact h'

/-- The exact Gram-based orthogonal projection onto the permutation columns. -/
def weingartenProjection (N k : ℕ) : Matrix (PairIndex N k) (PairIndex N k) ℂ :=
  synthesis N k * weingartenMatrix N k * (synthesis N k)ᴴ

theorem weingartenProjection_synthesis (N k : ℕ) :
    weingartenProjection N k * synthesis N k = synthesis N k := by
  rw [weingartenProjection, Matrix.mul_assoc, ← gram, synthesis_weingarten_gram]

theorem weingartenProjection_hermitian (N k : ℕ) : (weingartenProjection N k).IsHermitian := by
  rw [Matrix.IsHermitian, weingartenProjection, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    (weingartenMatrix_hermitian N k).eq, Matrix.mul_assoc]

theorem weingartenProjection_idempotent (N k : ℕ) :
    weingartenProjection N k * weingartenProjection N k = weingartenProjection N k := by
  change weingartenProjection N k * (synthesis N k * weingartenMatrix N k * (synthesis N k)ᴴ) = _
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, weingartenProjection_synthesis]
  rfl

/-- Orthogonal projection onto the permutation Gram range, valid also at
singular low ranks. -/
def gramRangeProjection (N r : ℕ) : Matrix (Equiv.Perm (Fin r)) (Equiv.Perm (Fin r)) ℂ :=
  weingartenMatrix N r * gram N r

theorem gramRangeProjection_herm (N r : ℕ) : (gramRangeProjection N r).IsHermitian := by
  unfold gramRangeProjection Matrix.IsHermitian
  rw [Matrix.conjTranspose_mul,(gram_hermitian N r).eq,(weingartenMatrix_hermitian N r).eq]
  exact (gram_weingarten_commute N r).eq

theorem gramRangeProjection_idem (N r : ℕ) : gramRangeProjection N r * gramRangeProjection N r = gramRangeProjection N r := by
  unfold gramRangeProjection
  rw [← Matrix.mul_assoc,weingarten_gram_weingarten]

end TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten
