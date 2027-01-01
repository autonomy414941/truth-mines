/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.AffineFamily
public import Mathlib.RingTheory.TensorProduct.MonoidAlgebra

/-! # Flat base change for the deformation to the normal cone

Under arbitrary coefficient extension the comparison is onto, and for a flat base
change it is an algebra isomorphism.  There is no regular-embedding assumption. -/

open LaurentPolynomial AddMonoidAlgebra
open scoped TensorProduct
@[expose] public noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
universe u
variable {R : Type u} [CommRing R] (S : Type u) [CommRing S] [Algebra R S] (I : Ideal R)
local notation "Iₛ" => I.map (algebraMap R S)

def ambientTensorMap : S ⊗[R] extendedRees I →ₐ[S] LaurentPolynomial S :=
  (AddMonoidAlgebra.scalarTensorEquiv (M := ℤ) R S).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id S S) (extendedRees I).val)

private theorem ambientTensorMap_tmul (a : S) (z : extendedRees I) :
    ambientTensorMap S I (a ⊗ₜ[R] z) =
      a • AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId R S) z.val := by
  change (AddMonoidAlgebra.scalarTensorEquiv (M := ℤ) R S) (a ⊗ₜ[R] z.val) = _
  exact AddMonoidAlgebra.scalarTensorEquiv_tmul _ _

theorem ambientTensorMap_mem (x : S ⊗[R] extendedRees I) :
    ambientTensorMap S I x ∈ extendedRees Iₛ := by
  induction x using TensorProduct.inductionOn with
  | tmul a z =>
    rw [ambientTensorMap_tmul]
    apply (extendedRees Iₛ).smul_mem
    exact (map (algebraMap R S) I Iₛ le_rfl z).property
  | add x y hx hy => rw [map_add]; exact (extendedRees Iₛ).add_mem hx hy

/-- The canonical tensor comparison, over the new coefficient ring. -/
def baseChange : S ⊗[R] extendedRees I →ₐ[S] extendedRees Iₛ :=
  (ambientTensorMap S I).codRestrict _ (ambientTensorMap_mem S I)

theorem baseChange_surjective : Function.Surjective (baseChange S I) := by
  classical
  let P := (ambientTensorMap S I).range
  have single_mem (n : ℤ) (b : S) (hb : b ∈ Iₛ ^ n.toNat) :
      AddMonoidAlgebra.single n b ∈ P := by
    rw [← Ideal.map_pow] at hb
    change b ∈ Submodule.span S (algebraMap R S '' (I ^ n.toNat : Ideal R)) at hb
    induction hb using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a,ha,rfl⟩ := hx
      have hza : AddMonoidAlgebra.single n a ∈ extendedRees I := by
        intro i
        by_cases h : n = i
        · subst i; change Finsupp.single n a n ∈ _; rwa [Finsupp.single_eq_same]
        · change Finsupp.single n a i ∈ _; rw [Finsupp.single_eq_of_ne (Ne.symm h)]; exact (I^i.toNat).zero_mem
      refine ⟨(1:S) ⊗ₜ[R] ⟨_,hza⟩,?_⟩
      change ambientTensorMap S I ((1:S) ⊗ₜ[R] ⟨_,hza⟩) = _
      rw [ambientTensorMap_tmul,one_smul]
      exact AddMonoidAlgebra.mapRingHom_single _ _ _
    | zero => simpa only [AddMonoidAlgebra.single_zero] using P.zero_mem
    | add x y _ _ hx hy =>
      rw [AddMonoidAlgebra.single_add]; exact P.add_mem hx hy
    | smul a x _ hx => rw [← AddMonoidAlgebra.smul_single]; exact P.smul_mem hx a
  intro z
  have hz : z.val ∈ P := by
    rw [← AddMonoidAlgebra.sum_coeff_single z.val]
    exact P.sum_mem (fun i _ ↦ single_mem i (z.val.coeff i) (z.property i))
  obtain ⟨x,hx⟩ := hz
  exact ⟨x,Subtype.ext hx⟩

/-- Flatness suffices for injectivity, because the deformation algebra is a real
submodule of the Laurent algebra before any scalar extension. -/
theorem baseChange_injective [Module.Flat R S] : Function.Injective (baseChange S I) := by
  intro a b h
  have ha := congrArg Subtype.val h
  change (AddMonoidAlgebra.scalarTensorEquiv (M := ℤ) R S)
    (Algebra.TensorProduct.map (AlgHom.id S S) (extendedRees I).val a) =
      (AddMonoidAlgebra.scalarTensorEquiv (M := ℤ) R S)
        (Algebra.TensorProduct.map (AlgHom.id S S) (extendedRees I).val b) at ha
  have h' := (AddMonoidAlgebra.scalarTensorEquiv (M := ℤ) R S).injective ha
  apply Module.Flat.lTensor_preserves_injective_linearMap (M := S)
    (extendedRees I).val.toLinearMap Subtype.val_injective
  exact h'

/-- Deformation commutes with flat base change, with the concrete tensor comparison
as its forward map. -/
def flatBaseChange [Module.Flat R S] : S ⊗[R] extendedRees I ≃ₐ[S] extendedRees Iₛ :=
  AlgEquiv.ofBijective (baseChange S I) ⟨baseChange_injective S I,baseChange_surjective S I⟩

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
