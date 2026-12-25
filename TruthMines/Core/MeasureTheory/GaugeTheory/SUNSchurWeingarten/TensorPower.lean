module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-! # Tensor powers in their actual multi-index basis

The tensor-power matrix has the ordinary Kronecker entries in the full
tensor basis. Place permutations use the existing permutation matrices.
These are the two commuting actions in the Schur–Weyl / Weingarten
calculus (Collins–Śniady, CMP 264 (2006), §2).
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators Matrix
open Finset Matrix Equiv
namespace TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten

variable {N k : ℕ}

/-- Multi-indices for the canonical tensor basis of (ℂ^N)^{⊗k}. -/
abbrev MultiIndex (N k : ℕ) := Fin k → Fin N

/-- Matrix of a tensor product of k linear operators in the
multi-index basis (valid over every commutative semiring). -/
def tensorMatrix {R : Type*} [CommSemiring R]
    (A : Fin k → Matrix (Fin N) (Fin N) R) : Matrix (MultiIndex N k) (MultiIndex N k) R :=
  Matrix.of (fun i j => ∏ t, A t (i t) (j t))

/-- Tensor power with the same factor at every position. -/
abbrev tensorPower {R : Type*} [CommSemiring R] (k : ℕ)
    (A : Matrix (Fin N) (Fin N) R) : Matrix (MultiIndex N k) (MultiIndex N k) R :=
  tensorMatrix (fun _ : Fin k => A)

theorem tensorMatrix_apply {R : Type*} [CommSemiring R]
    (A : Fin k → Matrix (Fin N) (Fin N) R) (i j : MultiIndex N k) :
    tensorMatrix A i j = ∏ t, A t (i t) (j t) := rfl

theorem tensorMatrix_mul {R : Type*} [CommSemiring R]
    (A B : Fin k → Matrix (Fin N) (Fin N) R) :
    tensorMatrix (fun t => A t * B t) = tensorMatrix A * tensorMatrix B := by
  ext i j
  simp only [tensorMatrix_apply, Matrix.mul_apply, ← Finset.prod_mul_distrib, Fintype.prod_sum]

theorem tensorMatrix_one {R : Type*} [CommSemiring R] :
    tensorMatrix (fun _ : Fin k => (1 : Matrix (Fin N) (Fin N) R)) = 1 := by
  ext i j
  by_cases h : i = j
  · subst j; simp [tensorMatrix_apply]
  · obtain ⟨t, ht⟩ : ∃ t, i t ≠ j t := by
      by_contra! h'; exact h (funext h')
    rw [tensorMatrix_apply, Matrix.one_apply_ne h]
    exact Finset.prod_eq_zero (Finset.mem_univ t) (Matrix.one_apply_ne ht)

theorem tensorMatrix_adjoint {R : Type*} [CommSemiring R] [StarRing R]
    (A : Fin k → Matrix (Fin N) (Fin N) R) :
    (tensorMatrix A)ᴴ = tensorMatrix (fun t => (A t)ᴴ) := by
  ext i j
  simp [tensorMatrix_apply, Matrix.conjTranspose_apply, star_prod]

theorem tensorMatrix_map {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (A : Fin k → Matrix (Fin N) (Fin N) R) :
    (tensorMatrix A).map f = tensorMatrix (fun t => (A t).map f) := by
  ext i j
  simp [tensorMatrix_apply, map_prod]

theorem tensorPower_mul {R : Type*} [CommSemiring R] (A B : Matrix (Fin N) (Fin N) R) :
    tensorPower k (A * B) = tensorPower k A * tensorPower k B :=
  tensorMatrix_mul _ _

theorem tensorPower_one {R : Type*} [CommSemiring R] :
    tensorPower k (1 : Matrix (Fin N) (Fin N) R) = 1 :=
  tensorMatrix_one

theorem tensorPower_adjoint {R : Type*} [CommSemiring R] [StarRing R]
    (A : Matrix (Fin N) (Fin N) R) :
    (tensorPower k A)ᴴ = tensorPower k Aᴴ :=
  tensorMatrix_adjoint _

theorem tensorPower_scalar (z : ℂ) (A : Matrix (Fin N) (Fin N) ℂ) :
    tensorPower k (z • A) = z^k • tensorPower k A := by
  ext i j
  simp only [tensorMatrix_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem tensorPower_unitary {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    tensorPower k A ∈ Matrix.unitaryGroup (MultiIndex N k) ℂ := by
  have h := Matrix.mem_unitaryGroup_iff.mp hA
  change A * Aᴴ = 1 at h
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, tensorPower_adjoint,
    ← tensorPower_mul, h, tensorPower_one]

/-- Simultaneous permutation of the tensor coordinates. -/
def placePerm (σ : Equiv.Perm (Fin k)) : Equiv.Perm (MultiIndex N k) where
  toFun i t := i (σ.symm t)
  invFun i t := i (σ t)
  left_inv i := by funext t; simp
  right_inv i := by funext t; simp

theorem placePerm_apply (σ : Equiv.Perm (Fin k)) (i : MultiIndex N k) (t : Fin k) :
    placePerm σ i t = i (σ⁻¹ t) := rfl

theorem placePerm_symm_apply (σ : Equiv.Perm (Fin k)) (i : MultiIndex N k) (t : Fin k) :
    (placePerm σ).symm i t = i (σ t) := rfl

/-- The symmetric group acts by permutation of the legs. -/
def placePermHom : Equiv.Perm (Fin k) →* Equiv.Perm (MultiIndex N k) where
  toFun := placePerm
  map_one' := by apply Equiv.ext; intro i; funext t; rfl
  map_mul' σ τ := by apply Equiv.ext; intro i; funext t; rfl

/-- The actual place-permutation operator on the tensor power. -/
def placeMatrix : Equiv.Perm (Fin k) →* Matrix (MultiIndex N k) (MultiIndex N k) ℂ :=
  Matrix.permMatrixHom.comp placePermHom

theorem placeMatrix_apply (σ : Equiv.Perm (Fin k)) (i j : MultiIndex N k) :
    placeMatrix (N := N) σ i j = if i = placePerm σ j then 1 else 0 := by
  change ((placePerm σ)⁻¹).permMatrix ℂ i j = _
  by_cases h : i = placePerm σ j
  · subst i
    simp [PEquiv.toMatrix_apply]
  · have h' : (placePerm σ).symm i ≠ j := fun q => h ((placePerm σ).symm_apply_eq.mp q)
    simp [PEquiv.toMatrix_apply, h, h']

theorem placeMatrix_adjoint (σ : Equiv.Perm (Fin k)) :
    (placeMatrix (N := N) σ)ᴴ = placeMatrix (N := N) σ⁻¹ := by
  change (((placePermHom (N := N) σ)⁻¹).permMatrix ℂ)ᴴ =
    ((placePermHom (N := N) σ⁻¹)⁻¹).permMatrix ℂ
  simp only [Matrix.conjTranspose_permMatrix, map_inv, inv_inv]

theorem placeMatrix_mul_left (σ : Equiv.Perm (Fin k))
    (A : Matrix (MultiIndex N k) (MultiIndex N k) ℂ) (i j : MultiIndex N k) :
    (placeMatrix (N := N) σ * A) i j = A ((placePerm σ).symm i) j := by
  have h (l : MultiIndex N k) : i = placePerm σ l ↔ l = (placePerm σ).symm i := by
    constructor
    · intro hh; rw [hh]; simp
    · intro hh; rw [hh]; simp
  simp only [Matrix.mul_apply, placeMatrix_apply, h, ite_mul, one_mul, zero_mul]
  simp

theorem placeMatrix_mul_right (σ : Equiv.Perm (Fin k))
    (A : Matrix (MultiIndex N k) (MultiIndex N k) ℂ) (i j : MultiIndex N k) :
    (A * placeMatrix (N := N) σ) i j = A i (placePerm σ j) := by
  simp only [Matrix.mul_apply, placeMatrix_apply, mul_ite, mul_one, mul_zero]
  simp

theorem placeMatrix_conj (σ : Equiv.Perm (Fin k))
    (A : Matrix (MultiIndex N k) (MultiIndex N k) ℂ) (i j : MultiIndex N k) :
    (placeMatrix (N := N) σ * A * (placeMatrix (N := N) σ)ᴴ) i j =
      A (i ∘ σ) (j ∘ σ) := by
  rw [placeMatrix_adjoint, placeMatrix_mul_right, placeMatrix_mul_left]
  rfl

theorem placeMatrix_unitary (σ : Equiv.Perm (Fin k)) :
    placeMatrix (N := N) σ ∈ Matrix.unitaryGroup (MultiIndex N k) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, placeMatrix_adjoint, ← map_mul, mul_inv_cancel, map_one]

/-- Permutation conjugation of the leg operators. -/
theorem placeMatrix_conj_tensorMatrix (σ : Equiv.Perm (Fin k))
    (A : Fin k → Matrix (Fin N) (Fin N) ℂ) :
    placeMatrix (N := N) σ * tensorMatrix A * (placeMatrix (N := N) σ)ᴴ =
      tensorMatrix (fun t => A (σ⁻¹ t)) := by
  ext i j
  rw [placeMatrix_conj, tensorMatrix_apply, tensorMatrix_apply]
  exact Fintype.prod_equiv σ _ _ (fun t => by simp)

/-- Tensor powers and the true place-permutation action commute. -/
theorem commute_tensorPower_placeMatrix (A : Matrix (Fin N) (Fin N) ℂ)
    (σ : Equiv.Perm (Fin k)) : Commute (placeMatrix (N := N) σ) (tensorPower k A) := by
  have h := placeMatrix_conj_tensorMatrix σ (fun _ : Fin k => A)
  have hunit : (placeMatrix (N := N) σ)ᴴ * placeMatrix (N := N) σ = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (placeMatrix_unitary σ)
  have hh := congrArg (fun B : Matrix (MultiIndex N k) (MultiIndex N k) ℂ => B * placeMatrix (N := N) σ) h
  rw [Matrix.mul_assoc (placeMatrix (N := N) σ * tensorPower k A), hunit, mul_one] at hh
  exact hh

theorem continuous_tensorPower :
    Continuous (fun A : Matrix (Fin N) (Fin N) ℂ => tensorPower k A) := by
  apply continuous_matrix
  intro i j
  change Continuous (fun A : Matrix (Fin N) (Fin N) ℂ => ∏ t, A (i t) (j t))
  exact continuous_finsetProd _ fun t _ => (continuous_apply (j t)).comp (continuous_apply (i t))

end TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten
