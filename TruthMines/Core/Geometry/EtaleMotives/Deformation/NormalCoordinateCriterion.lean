/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.Deformation.NormalSymmetricAlgebra
public import Mathlib.Algebra.MvPolynomial.Equiv

/-! # Identifying the canonical normal-cone map in polynomial coordinates -/

@[expose] public noncomputable section
namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
universe u v
variable {R : Type u} {σ : Type v} [CommRing R] (I : Ideal R) (v : σ → I)
local notation "B" => R ⧸ I
local notation "V" => Ideal.Cotangent I
local notation "A" => SymmetricAlgebra B V

def symmetricCoordinates : MvPolynomial σ B →ₐ[B] A :=
  MvPolynomial.aeval (fun i ↦ SymmetricAlgebra.ι B V (I.toCotangent (v i)))

theorem symmetricCoordinates_surjective (hv : Ideal.span (Set.range fun i ↦ (v i).val) = I) :
    Function.Surjective (symmetricCoordinates I v) := by
  let P := (symmetricCoordinates I v).range
  have hgen (z : R) (hz : z ∈ Ideal.span (Set.range fun i ↦ (v i).val)) :
      ∀ (hI : z ∈ I), SymmetricAlgebra.ι B V (I.toCotangent ⟨z,hI⟩) ∈ P := by
    induction hz using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨i,rfl⟩ := ha
      exact fun _ ↦ ⟨MvPolynomial.X i,MvPolynomial.aeval_X _ _⟩
    | zero =>
      intro hz
      change SymmetricAlgebra.ι B V (I.toCotangent 0) ∈ P
      rw [map_zero,map_zero]; exact P.zero_mem
    | add a b ha hb h₁ h₂ =>
      intro _
      have ha' : a ∈ I := hv ▸ ha
      have hb' : b ∈ I := hv ▸ hb
      change SymmetricAlgebra.ι B V (I.toCotangent (⟨a,ha'⟩ + ⟨b,hb'⟩)) ∈ P
      simp only [map_add]
      exact P.add_mem (h₁ ha') (h₂ hb')
    | smul r a ha ih =>
      intro _
      have ha' : a ∈ I := hv ▸ ha
      change SymmetricAlgebra.ι B V (I.toCotangent (r • (⟨a,ha'⟩ : I))) ∈ P
      rw [map_smul,← IsScalarTower.algebraMap_smul B r, map_smul]
      exact P.smul_mem (ih ha') _
  intro z
  change z ∈ P
  induction z using SymmetricAlgebra.induction with
  | algebraMap b => exact P.algebraMap_mem b
  | ι m =>
    obtain ⟨z,rfl⟩ := I.toCotangent_surjective m
    exact hgen z.val (hv.symm ▸ z.property) z.property
  | add a b ha hb => exact P.add_mem ha hb
  | mul a b ha hb => exact P.mul_mem ha hb

/-- If actual initial forms of generators are polynomial coordinates, the intrinsic
symmetric-algebra presentation is an isomorphism, not just an abstract change of rings. -/
def normalBundleOfCoordinates (hv : Ideal.span (Set.range fun i ↦ (v i).val) = I)
    (e : MvPolynomial σ B ≃+* normalRing I)
    (hC : ∀ c, e (MvPolynomial.C c) = normalOverCenter I c)
    (hX : ∀ i, e (MvPolynomial.X i) = normalLinearInitial I (v i)) :
    SymmetricAlgebra B V ≃ₐ[B] normalRing I := by
  have he : (normalSymmetricPresentation I).toRingHom.comp (symmetricCoordinates I v).toRingHom =
      e.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro b
      change normalSymmetricPresentation I (symmetricCoordinates I v (MvPolynomial.C b)) = e _
      rw [hC,symmetricCoordinates,MvPolynomial.aeval_C,AlgHom.commutes]
      rfl
    · intro i
      change normalSymmetricPresentation I (symmetricCoordinates I v (MvPolynomial.X i)) = e _
      rw [hX,symmetricCoordinates,MvPolynomial.aeval_X]
      exact normalSymmetricPresentation_generator I (v i)
  apply AlgEquiv.ofBijective (normalSymmetricPresentation I)
  refine ⟨?_,normalSymmetricPresentation_surjective I⟩
  intro m n h
  obtain ⟨p,rfl⟩ := symmetricCoordinates_surjective I v hv m
  obtain ⟨q,rfl⟩ := symmetricCoordinates_surjective I v hv n
  exact congrArg (symmetricCoordinates I v) (e.injective (show e.toRingHom p = e.toRingHom q by
    rw [← he]; exact h))

end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation