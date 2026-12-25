/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.BrauerGroup.Enveloping
public import Mathlib.RingTheory.MatrixAlgebra
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Matrix
public import Mathlib.RingTheory.TwoSidedIdeal.Lattice

/-!
# Central simple and Azumaya tensor products

The canonical enveloping isomorphism over a field characterizes
finite-dimensional central simple algebras and is stable under
tensor products. No splitting field is assumed.
-/

@[expose] public noncomputable section

open scoped TensorProduct Kronecker
open TensorProduct MulOpposite Module

namespace TruthMines.Core.Algebra.BrauerGroup

section Ring

variable (K A B : Type*) [Field K] [Ring A] [Ring B] [Algebra K A] [Algebra K B]

theorem mulLeftRight_preserves_ideal (I : TwoSidedIdeal A) (r : A ⊗[K] Aᵐᵒᵖ)
    {x : A} (hx : x ∈ I) : AlgHom.mulLeftRight K A r x ∈ I := by
  induction r using TensorProduct.inductionOn with
  | tmul a b =>
    rw [AlgHom.mulLeftRight_apply]
    exact I.mul_mem_right _ _ (I.mul_mem_left _ _ hx)
  | add r s hr hs =>
    simpa only [map_add,LinearMap.add_apply] using I.add_mem hr hs

/-- Over a field, an Azumaya algebra is simple. Its enveloping action
contains every linear endomorphism, including one sending a chosen
nonzero ideal element to the unit. -/
theorem isAzumaya_isSimpleRing [IsAzumaya K A] : IsSimpleRing A := by
  classical
  let : Nontrivial A := (FaithfulSMul.algebraMap_injective K A).nontrivial
  apply IsSimpleRing.of_eq_bot_or_eq_top
  intro I
  by_cases hI : I = ⊥
  · exact Or.inl hI
  · right
    obtain ⟨x,hx,hne⟩ := IsConcreteLE.exists_of_lt (bot_lt_iff_ne_bot.mpr hI)
    have hx' : x ≠ 0 := by simpa using hne
    let b := Module.finBasis K A
    obtain ⟨i,hi⟩ : ∃ i, b.repr x i ≠ 0 := by
      by_contra! h
      apply hx'
      apply b.repr.injective
      ext j
      simp [h]
    let f : Module.End K A := (b.coord i).smulRight ((b.repr x i)⁻¹ • (1 : A))
    have hf : f x = 1 := by
      change b.repr x i • ((b.repr x i)⁻¹ • (1 : A)) = 1
      rw [smul_smul,mul_inv_cancel₀ hi,one_smul]
    obtain ⟨r,hr⟩ := IsAzumaya.bij (R := K) (A := A) |>.2 f
    apply (I.one_mem_iff).1
    rw [← hf,← hr]
    exact mulLeftRight_preserves_ideal K A I r hx

/-- Over a field, the native Azumaya condition is exactly the
finite-dimensional central simple condition. -/
theorem azumaya_iff_centralSimple :
    IsAzumaya K A ↔ Algebra.IsCentral K A ∧ IsSimpleRing A ∧ FiniteDimensional K A := by
  constructor
  · intro h
    let : IsAzumaya K A := h
    exact ⟨inferInstance,isAzumaya_isSimpleRing K A,inferInstance⟩
  · rintro ⟨hC,hS,hF⟩
    let : Algebra.IsCentral K A := hC
    let : IsSimpleRing A := hS
    let : FiniteDimensional K A := hF
    exact centralSimple_isAzumaya K A

end Ring

section EndTensor

variable (K A B : Type*) [Field K] [AddCommGroup A] [AddCommGroup B]
  [Module K A] [Module K B] [FiniteDimensional K A] [FiniteDimensional K B]

private def endTensorMatrixEquiv : (Module.End K A ⊗[K] Module.End K B) ≃ₐ[K]
    Module.End K (A ⊗[K] B) :=
  let a := Module.finBasis K A
  let b := Module.finBasis K B
  (Algebra.TensorProduct.congr (LinearMap.toMatrixAlgEquiv a)
    (LinearMap.toMatrixAlgEquiv b)).trans
    ((Matrix.kroneckerAlgEquiv _ _ K).trans
      (LinearMap.toMatrixAlgEquiv (a.tensorProduct b)).symm)

private theorem endTensorMatrixEquiv_tmul (f : Module.End K A) (g : Module.End K B) :
    endTensorMatrixEquiv K A B (f ⊗ₜ[K] g) = TensorProduct.map f g := by
  let a := Module.finBasis K A
  let b := Module.finBasis K B
  apply (LinearMap.toMatrixAlgEquiv (a.tensorProduct b)).injective
  change (LinearMap.toMatrixAlgEquiv (a.tensorProduct b))
      ((LinearMap.toMatrixAlgEquiv (a.tensorProduct b)).symm
        (Matrix.kroneckerAlgEquiv _ _ K
          ((LinearMap.toMatrixAlgEquiv a f) ⊗ₜ[K] (LinearMap.toMatrixAlgEquiv b g)))) = _
  rw [AlgEquiv.apply_symm_apply]
  exact (TensorProduct.toMatrix_map a b a b f g).symm

/-- The native tensor product map of endomorphism algebras is
bijective for finite-dimensional vector spaces over a field. -/
theorem endTensorEndAlgHom_bijective :
    Function.Bijective (Module.endTensorEndAlgHom (R := K) (S := K) (A := K)
      (M := A) (N := B)) := by
  have h : (Module.endTensorEndAlgHom (R := K) (S := K) (A := K)
      (M := A) (N := B)).toLinearMap = (endTensorMatrixEquiv K A B).toLinearMap := by
    apply TensorProduct.ext'
    intro f g
    change TensorProduct.map f g = endTensorMatrixEquiv K A B (f ⊗ₜ[K] g)
    exact (endTensorMatrixEquiv_tmul K A B f g).symm
  change Function.Bijective (Module.endTensorEndAlgHom (R := K) (S := K) (A := K)
    (M := A) (N := B)).toLinearMap
  rw [h]
  exact (endTensorMatrixEquiv K A B).bijective

/-- The native endomorphism tensor comparison as an algebra
isomorphism in finite dimension. -/
def endTensorEquiv : (Module.End K A ⊗[K] Module.End K B) ≃ₐ[K]
    Module.End K (A ⊗[K] B) :=
  AlgEquiv.ofBijective (Module.endTensorEndAlgHom (R := K) (S := K) (A := K)
    (M := A) (N := B)) (endTensorEndAlgHom_bijective K A B)

theorem endTensorEquiv_tmul (f : Module.End K A) (g : Module.End K B) :
    endTensorEquiv K A B (f ⊗ₜ[K] g) = TensorProduct.map f g := rfl

end EndTensor

section Ring

variable (K A B : Type*) [Field K] [Ring A] [Ring B] [Algebra K A] [Algebra K B]

section EnvelopingTensor

local notation "EA" => A ⊗[K] Aᵐᵒᵖ
local notation "EB" => B ⊗[K] Bᵐᵒᵖ
local notation "T" => A ⊗[K] B

private def envelopingTensorSource :
    (T ⊗[K] (Aᵐᵒᵖ ⊗[K] Bᵐᵒᵖ)) ≃ₗ[K] (T ⊗[K] Tᵐᵒᵖ) :=
  TensorProduct.congr (LinearEquiv.refl K T)
    ((TensorProduct.congr (MulOpposite.opLinearEquiv K (M := A)).symm
      (MulOpposite.opLinearEquiv K (M := B)).symm).trans (MulOpposite.opLinearEquiv K))

private theorem envelopingTensorSource_tmul (a : A) (b : B) (a' : Aᵐᵒᵖ) (b' : Bᵐᵒᵖ) :
    envelopingTensorSource K A B (a ⊗ₜ[K] b ⊗ₜ[K] (a' ⊗ₜ[K] b')) =
      (a ⊗ₜ[K] b) ⊗ₜ[K] op (unop a' ⊗ₜ[K] unop b') := rfl

variable [IsAzumaya K A] [IsAzumaya K B]

private def envelopingTensorTarget :
    (T ⊗[K] (Aᵐᵒᵖ ⊗[K] Bᵐᵒᵖ)) ≃ₗ[K] Module.End K T :=
  (TensorProduct.tensorTensorTensorComm K A B Aᵐᵒᵖ Bᵐᵒᵖ).trans
    ((TensorProduct.congr
      (AlgEquiv.ofBijective (AlgHom.mulLeftRight K A) IsAzumaya.bij).toLinearEquiv
      (AlgEquiv.ofBijective (AlgHom.mulLeftRight K B) IsAzumaya.bij).toLinearEquiv).trans
        (endTensorEquiv K A B).toLinearEquiv)

private theorem envelopingTensorTarget_tmul (a : A) (b : B) (a' : Aᵐᵒᵖ) (b' : Bᵐᵒᵖ) :
    envelopingTensorTarget K A B (a ⊗ₜ[K] b ⊗ₜ[K] (a' ⊗ₜ[K] b')) =
      TensorProduct.map (AlgHom.mulLeftRight K A (a ⊗ₜ[K] a'))
        (AlgHom.mulLeftRight K B (b ⊗ₜ[K] b')) := by
  change endTensorEquiv K A B
    ((AlgHom.mulLeftRight K A (a ⊗ₜ[K] a')) ⊗ₜ[K]
      (AlgHom.mulLeftRight K B (b ⊗ₜ[K] b'))) = _
  exact endTensorEquiv_tmul K A B _ _

private theorem envelopingTensor_comparison :
    (AlgHom.mulLeftRight K T).toLinearMap.comp (envelopingTensorSource K A B).toLinearMap =
      (envelopingTensorTarget K A B).toLinearMap := by
  apply TensorProduct.ext_fourfold'
  intro a b a' b'
  change AlgHom.mulLeftRight K T
      (envelopingTensorSource K A B (a ⊗ₜ[K] b ⊗ₜ[K] (a' ⊗ₜ[K] b'))) =
    envelopingTensorTarget K A B (a ⊗ₜ[K] b ⊗ₜ[K] (a' ⊗ₜ[K] b'))
  rw [envelopingTensorSource_tmul,envelopingTensorTarget_tmul]
  apply TensorProduct.ext'
  intro x y
  simp [Algebra.TensorProduct.tmul_mul_tmul]

/-- The tensor product of Azumaya algebras over a field is Azumaya:
the actual enveloping map factors through the two enveloping
isomorphisms and the finite-dimensional endomorphism comparison. -/
theorem isAzumaya_tensorProduct : IsAzumaya K T := by
  let : Nontrivial A := (FaithfulSMul.algebraMap_injective K A).nontrivial
  let : Nontrivial B := (FaithfulSMul.algebraMap_injective K B).nontrivial
  let : Nontrivial T := Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_left K A B (FaithfulSMul.algebraMap_injective K B)
  let : FaithfulSMul K T := inferInstance
  refine { bij := ?_ }
  have he := envelopingTensor_comparison K A B
  have h : Function.Bijective ((AlgHom.mulLeftRight K T) ∘ envelopingTensorSource K A B) := by
    change Function.Bijective ((AlgHom.mulLeftRight K T).toLinearMap.comp
      (envelopingTensorSource K A B).toLinearMap)
    rw [he]
    exact (envelopingTensorTarget K A B).bijective
  exact (Function.Bijective.of_comp_iff (AlgHom.mulLeftRight K T)
    (envelopingTensorSource K A B).bijective).1 h

end EnvelopingTensor

/-- The tensor product of two finite-dimensional central simple algebras
over a field is again central simple and finite-dimensional. -/
theorem centralSimple_tensorProduct
    [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A]
    [Algebra.IsCentral K B] [IsSimpleRing B] [FiniteDimensional K B] :
    Algebra.IsCentral K (A ⊗[K] B) ∧ IsSimpleRing (A ⊗[K] B) ∧
      FiniteDimensional K (A ⊗[K] B) := by
  let : IsAzumaya K A := centralSimple_isAzumaya K A
  let : IsAzumaya K B := centralSimple_isAzumaya K B
  exact (azumaya_iff_centralSimple K _).1 (isAzumaya_tensorProduct K A B)

end Ring

end TruthMines.Core.Algebra.BrauerGroup
