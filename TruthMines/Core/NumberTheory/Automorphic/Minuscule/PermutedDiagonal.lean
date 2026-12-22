/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Minuscule.LocalStabilizer
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Logic.Equiv.Sum

/-!
# Minuscule diagonals with the same rank are integrally conjugate
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Minuscule

open Matrix
open TruthMines.Core.NumberTheory.Arith

noncomputable section

variable {n : ℕ}

private theorem exists_perm_of_card_eq (I J : Finset (Fin n)) (h : I.card = J.card) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, i ∈ I ↔ σ i ∈ J := by
  classical
  let e₁ : {i : Fin n // i ∈ I} ≃ {i : Fin n // i ∈ J} :=
    Fintype.equivOfCardEq (by simpa using h)
  let eC (A : Finset (Fin n)) : (Aᶜ : Finset (Fin n)) ≃ {i : Fin n // i ∉ A} :=
    Equiv.subtypeEquivRight (fun _ => Finset.mem_compl)
  let e0 : (Iᶜ : Finset (Fin n)) ≃ (Jᶜ : Finset (Fin n)) :=
    Fintype.equivOfCardEq (by simp [h])
  let e₂ := ((eC I).symm.trans e0).trans (eC J)
  let σ := ((Equiv.sumCompl (fun i => i ∈ I)).symm.trans (Equiv.sumCongr e₁ e₂)).trans
    (Equiv.sumCompl (fun i => i ∈ J))
  refine ⟨σ,fun i => ?_⟩
  by_cases hi : i ∈ I
  · have he : σ i = (e₁ ⟨i,hi⟩).val := by simp [σ,hi]
    rw [he]
    simp [hi,(e₁ ⟨i,hi⟩).property]
  · have he : σ i = (e₂ ⟨i,hi⟩).val := by simp [σ,hi]
    rw [he]
    simp [hi,(e₂ ⟨i,hi⟩).property]

private def permutationGL (R : Type*) [Ring R] :
    Equiv.Perm (Fin n) →* GeneralLinearGroup (Fin n) R :=
  (Matrix.permMatrixHom (R := R)).toHomUnits

private theorem permutationGL_val (R : Type*) [Ring R] (σ : Equiv.Perm (Fin n)) :
    (permutationGL R σ).val = σ⁻¹.permMatrix R := rfl

variable {K : Type*} [Field K] [NumberField K]

private theorem permutationGL_mem_integral (v : FinPlace K) (σ : Equiv.Perm (Fin n)) :
    permutationGL (Place.fin v).Completion σ ∈ finitePlaceIntegralSubgroup n v := by
  refine ⟨permutationGL (Local.integers (Place.fin v).Completion) σ,?_⟩
  apply Units.ext
  change (σ⁻¹.permMatrix (Local.integers (Place.fin v).Completion)).map
    (Local.integers (Place.fin v).Completion).toSubring.subtype =
      σ⁻¹.permMatrix (Place.fin v).Completion
  ext i j
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, apply_ite]

private theorem minusculeDiagonal_conjugate (v : FinPlace K) (I J : Finset (Fin n))
    (σ : Equiv.Perm (Fin n)) (hσ : ∀ i, i ∈ I ↔ σ i ∈ J) :
    minusculeDiagonal v J = permutationGL (Place.fin v).Completion σ *
      minusculeDiagonal v I * (permutationGL (Place.fin v).Completion σ)⁻¹ := by
  have hInv : ((permutationGL (Place.fin v).Completion σ)⁻¹).val =
      σ.permMatrix (Place.fin v).Completion := by
    rw [← map_inv,permutationGL_val,inv_inv]
  apply Units.ext
  change (minusculeDiagonal v J).val = (permutationGL _ σ).val *
    (minusculeDiagonal v I).val * ((permutationGL _ σ)⁻¹).val
  rw [permutationGL_val,hInv,minusculeDiagonal_matrix,minusculeDiagonal_matrix]
  apply Matrix.toLinAlgEquiv'.injective
  apply LinearMap.ext
  intro x
  funext i
  simp only [Matrix.toLinAlgEquiv'_apply, ← Matrix.mulVec_mulVec,
    Matrix.permMatrix_mulVec, Matrix.mulVec_diagonal, Function.comp_apply]
  have hi : σ.symm i ∈ I ↔ i ∈ J := by
    simpa only [σ.apply_symm_apply] using hσ (σ.symm i)
  change (if i ∈ J then (↑v.uniformizer : (Place.fin v).Completion) else 1) * x i =
    (if σ.symm i ∈ I then (↑v.uniformizer : (Place.fin v).Completion) else 1) * x (σ (σ.symm i))
  rw [σ.apply_symm_apply i]
  by_cases hij : i ∈ J
  · rw [ite_eq_left hij,ite_eq_left (hi.mpr hij)]
  · rw [ite_eq_right hij,ite_eq_right (fun him => hij (hi.mp him))]

/-- The actual double coset depends only on the minuscule rank. -/
theorem minusculeDoubleCoset_eq_of_card_eq (v : FinPlace K) (I J : Finset (Fin n))
    (h : I.card = J.card) :
    DoubleCoset.doubleCoset (minusculeDiagonal v I)
        (finitePlaceIntegralSubgroup n v : Set (FinitePlaceGL n v))
        (finitePlaceIntegralSubgroup n v : Set (FinitePlaceGL n v)) =
      DoubleCoset.doubleCoset (minusculeDiagonal v J)
        (finitePlaceIntegralSubgroup n v : Set (FinitePlaceGL n v))
        (finitePlaceIntegralSubgroup n v : Set (FinitePlaceGL n v)) := by
  obtain ⟨σ,hσ⟩ := exists_perm_of_card_eq I J h
  have hP := permutationGL_mem_integral v σ
  symm
  apply DoubleCoset.doubleCoset_eq_of_mem
  exact DoubleCoset.mem_doubleCoset.mpr
    ⟨permutationGL _ σ,hP,(permutationGL _ σ)⁻¹,(finitePlaceIntegralSubgroup n v).inv_mem hP,
      minusculeDiagonal_conjugate v I J σ hσ⟩

end

end TruthMines.Core.NumberTheory.Automorphic.Minuscule
