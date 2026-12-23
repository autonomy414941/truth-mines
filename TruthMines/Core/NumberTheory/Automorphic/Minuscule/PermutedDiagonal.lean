/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Minuscule.LocalStabilizer
public import TruthMines.Core.NumberTheory.Automorphic.WeylGroup
import Mathlib.Logic.Equiv.Sum
import Mathlib.Logic.Equiv.Fintype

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

variable {K : Type*} [Field K] [NumberField K]

private theorem minusculeDiagonal_conjugate (v : FinPlace K) (I J : Finset (Fin n))
    (σ : Equiv.Perm (Fin n)) (hσ : ∀ i, i ∈ I ↔ σ i ∈ J) :
    minusculeDiagonal v J = weylRepresentative (Place.fin v).Completion σ *
      minusculeDiagonal v I * (weylRepresentative (Place.fin v).Completion σ)⁻¹ := by
  have hInv : ((weylRepresentative (Place.fin v).Completion σ)⁻¹).val =
      σ.permMatrix (Place.fin v).Completion := by
    rw [← map_inv,weylRepresentative_val,inv_inv]
  apply Units.ext
  change (minusculeDiagonal v J).val = (weylRepresentative _ σ).val *
    (minusculeDiagonal v I).val * ((weylRepresentative _ σ)⁻¹).val
  rw [weylRepresentative_val,hInv,minusculeDiagonal_matrix,minusculeDiagonal_matrix]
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
  obtain ⟨σ,hMap⟩ := Equiv.Perm.exists_map_finset_eq I J h
  have hσ (i : Fin n) : i ∈ I ↔ σ i ∈ J := by
    rw [← hMap, Finset.mem_map]
    constructor
    · intro hi
      exact ⟨i,hi,rfl⟩
    · rintro ⟨j,hj,he⟩
      exact (σ.injective he : j = i) ▸ hj
  have hP := weylRepresentative_mem_finitePlaceIntegralSubgroup v σ
  symm
  apply DoubleCoset.doubleCoset_eq_of_mem
  exact DoubleCoset.mem_doubleCoset.mpr
    ⟨weylRepresentative _ σ,hP,(weylRepresentative _ σ)⁻¹,(finitePlaceIntegralSubgroup n v).inv_mem hP,
      minusculeDiagonal_conjugate v I J σ hσ⟩

end

end TruthMines.Core.NumberTheory.Automorphic.Minuscule
