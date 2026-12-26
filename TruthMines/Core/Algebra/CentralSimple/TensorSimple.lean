/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.BrauerGroup.Enveloping
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import Mathlib.RingTheory.SimpleRing.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Simplicity of a tensor product from its enveloping action

For a nontrivial finite-dimensional algebra whose enveloping action
is surjective, tensoring with a simple algebra preserves simplicity.
The proof extracts a nonzero coefficient in the second algebra
from any nonzero two-sided ideal.
-/

@[expose] public noncomputable section

open scoped TensorProduct
open TensorProduct MulOpposite Module

namespace TruthMines.Core.Algebra.CentralSimple

variable (K A B : Type*) [Field K] [Ring A] [Ring B]
  [Algebra K A] [Algebra K B]

private theorem tensor_enveloping_preserves_ideal
    (I : TwoSidedIdeal (A ⊗[K] B)) (r : A ⊗[K] Aᵐᵒᵖ)
    {t : A ⊗[K] B} (ht : t ∈ I) :
    TensorProduct.map (AlgHom.mulLeftRight K A r) (LinearMap.id : B →ₗ[K] B) t ∈ I := by
  induction r using TensorProduct.inductionOn with
  | add r s hr hs =>
    simpa only [map_add, TensorProduct.map_add_left, LinearMap.add_apply] using I.add_mem hr hs
  | tmul a a' =>
    let L : Module.End K (A ⊗[K] B) :=
      (AlgHom.mulLeftRight K (A ⊗[K] B))
        ((a ⊗ₜ[K] (1 : B)) ⊗ₜ[K] op (unop a' ⊗ₜ[K] (1 : B)))
    have h : TensorProduct.map (AlgHom.mulLeftRight K A (a ⊗ₜ[K] a'))
        (LinearMap.id : B →ₗ[K] B) = L := by
      apply TensorProduct.ext'
      intro x y
      simp [L, AlgHom.mulLeftRight_apply, Algebra.TensorProduct.tmul_mul_tmul]
    rw [h]
    change AlgHom.mulLeftRight K (A ⊗[K] B) _ t ∈ I
    rw [AlgHom.mulLeftRight_apply,unop_op]
    exact I.mul_mem_right _ _ (I.mul_mem_left _ _ ht)

section Coefficients
variable [FiniteDimensional K A]

private def tensorCoefficient (i : Fin (Module.finrank K A)) :
    A ⊗[K] B →ₗ[K] B :=
  (TensorProduct.lid K B).toLinearMap.comp
    (TensorProduct.map ((Module.finBasis K A).coord i) LinearMap.id)

private theorem tensorCoefficient_tmul (i : Fin (Module.finrank K A))
    (a : A) (b : B) :
    tensorCoefficient K A B i (a ⊗ₜ[K] b) = (Module.finBasis K A).repr a i • b := by
  simp [tensorCoefficient]

private theorem tensorCoefficient_reconstruct (t : A ⊗[K] B) :
    ∑ i, (Module.finBasis K A) i ⊗ₜ[K] tensorCoefficient K A B i t = t := by
  induction t using TensorProduct.inductionOn with
  | add t s ht hs =>
    simp only [map_add,tmul_add,Finset.sum_add_distrib,ht,hs]
  | tmul a b =>
    simp_rw [tensorCoefficient_tmul, ← TensorProduct.smul_tmul]
    rw [← TensorProduct.sum_tmul, (Module.finBasis K A).sum_repr]

private theorem tensorCoefficient_one_tmul
    (i : Fin (Module.finrank K A)) (t : A ⊗[K] B) :
    TensorProduct.map ((Module.finBasis K A).coord i |>.smulRight (1 : A))
      (LinearMap.id : B →ₗ[K] B) t = (1 : A) ⊗ₜ[K] tensorCoefficient K A B i t := by
  induction t using TensorProduct.inductionOn with
  | add t s ht hs =>
    simp only [map_add,tmul_add,ht,hs]
  | tmul a b =>
    simp only [TensorProduct.map_tmul, LinearMap.smulRight_apply, Module.Basis.coord_apply,
      LinearMap.id_apply, tensorCoefficient_tmul]
    rw [TensorProduct.smul_tmul]

/-- Tensoring with a simple algebra preserves simplicity when the
first, nontrivial finite-dimensional algebra has surjective enveloping
action. -/
theorem tensor_isSimple_of_enveloping_surjective [Nontrivial A] [IsSimpleRing B]
    (h : Function.Surjective (AlgHom.mulLeftRight K A)) :
    IsSimpleRing (A ⊗[K] B) := by
  classical
  let : Nontrivial (A ⊗[K] B) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_left K A B
      (FaithfulSMul.algebraMap_injective K B)
  apply IsSimpleRing.of_eq_bot_or_eq_top
  intro I
  by_cases hI : I = ⊥
  · exact Or.inl hI
  · right
    obtain ⟨t,ht,hne⟩ := IsConcreteLE.exists_of_lt (bot_lt_iff_ne_bot.mpr hI)
    have ht' : t ≠ 0 := by simpa using hne
    obtain ⟨i,hi⟩ : ∃ i, tensorCoefficient K A B i t ≠ 0 := by
      by_contra! hall
      apply ht'
      rw [← tensorCoefficient_reconstruct K A B t]
      simp [hall]
    let g := (Module.finBasis K A).coord i |>.smulRight (1 : A)
    obtain ⟨r,hr⟩ := h g
    have hm := tensor_enveloping_preserves_ideal K A B I r ht
    rw [hr] at hm
    change TensorProduct.map ((Module.finBasis K A).coord i |>.smulRight (1 : A))
      (LinearMap.id : B →ₗ[K] B) t ∈ I at hm
    rw [tensorCoefficient_one_tmul K A B i t] at hm
    let j := (Algebra.TensorProduct.includeRight : B →ₐ[K] A ⊗[K] B)
    let J := I.comap j
    have hj : tensorCoefficient K A B i t ∈ J := by
      exact (TwoSidedIdeal.mem_comap j).2 hm
    have hone : (1 : B) ∈ J := IsSimpleRing.one_mem_of_ne_zero_mem J hi hj
    apply I.one_mem_iff.mp
    have hh := (TwoSidedIdeal.mem_comap j).1 hone
    simpa only [map_one] using hh

/-- The tensor product of a finite central simple algebra and any
simple algebra over the same field is simple, even when the second
algebra has larger center. -/
theorem centralSimple_tensor_simple [Algebra.IsCentral K A] [IsSimpleRing A]
    [IsSimpleRing B] : IsSimpleRing (A ⊗[K] B) :=
  tensor_isSimple_of_enveloping_surjective K A B
    (TruthMines.Core.Algebra.BrauerGroup.centralSimple_mulLeftRight_surjective K A)

end Coefficients

end TruthMines.Core.Algebra.CentralSimple
