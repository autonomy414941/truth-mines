module

public import TruthMines.Core.LinearAlgebra.Matrix.TensorPower
public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten
public import TruthMines.Core.NumberTheory.Transcendence.Shared.TensorPower
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-! # Tensor powers in their actual multi-index basis

Use Core's existing `MatrixApprox.piKronecker` and `TensorPower.tmat` in the
full tensor basis; place permutations use the existing permutation matrices.
These are the two commuting actions in the Schur–Weyl / Weingarten
calculus (Collins–Śniady, CMP 264 (2006), §2).
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators Matrix
open Finset Matrix Equiv
open TruthMines.Core.LinearAlgebra.TensorPower
namespace TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten

open TruthMines.Core.NumberTheory.Transcendence.MatrixApprox
  TruthMines.Core.NumberTheory.Transcendence.TPower

variable {N k : ℕ}

/-- Multi-indices for the canonical tensor basis of (ℂ^N)^{⊗k}. -/
abbrev MultiIndex (N k : ℕ) := Fin k → Fin N

theorem tensorPower_unitary {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    tmat (Fin k) A ∈ Matrix.unitaryGroup (MultiIndex N k) ℂ := by
  have h := Matrix.mem_unitaryGroup_iff.mp hA
  change A * Aᴴ = 1 at h
  have ha : (tmat (Fin k) A)ᴴ = tmat (Fin k) Aᴴ :=
    (piKronecker_conjTranspose (fun _ : Fin k => A)).symm
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, ha,
    ← tmat_mul, h, tmat_one]

/-- Simultaneous permutation of the tensor coordinates. -/
def placePerm (σ : Equiv.Perm (Fin k)) : Equiv.Perm (MultiIndex N k) :=
  Equiv.arrowCongr σ (Equiv.refl (Fin N))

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
    placeMatrix (N := N) σ * piKronecker A * (placeMatrix (N := N) σ)ᴴ =
      piKronecker (fun t => A (σ⁻¹ t)) := by
  ext i j
  rw [placeMatrix_conj, piKronecker_apply, piKronecker_apply]
  exact Fintype.prod_equiv σ _ _ (fun t => by simp)

/-- Tensor powers and the true place-permutation action commute. -/
theorem commute_tensorPower_placeMatrix (A : Matrix (Fin N) (Fin N) ℂ)
    (σ : Equiv.Perm (Fin k)) : Commute (placeMatrix (N := N) σ) (tmat (Fin k) A) := by
  have h := placeMatrix_conj_tensorMatrix σ (fun _ : Fin k => A)
  have hunit : (placeMatrix (N := N) σ)ᴴ * placeMatrix (N := N) σ = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (placeMatrix_unitary σ)
  have hh := congrArg (fun B : Matrix (MultiIndex N k) (MultiIndex N k) ℂ => B * placeMatrix (N := N) σ) h
  rw [Matrix.mul_assoc, hunit, mul_one] at hh
  exact hh

theorem continuous_tensorPower :
    Continuous (fun A : Matrix (Fin N) (Fin N) ℂ => tmat (Fin k) A) := by
  apply continuous_matrix
  intro i j
  change Continuous (fun A : Matrix (Fin N) (Fin N) ℂ => ∏ t, A (i t) (j t))
  exact continuous_finsetProd _ fun t _ => (continuous_apply (j t)).comp (continuous_apply (i t))

end TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten
