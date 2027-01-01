/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.NormalSymmetricAlgebra
public import Mathlib.Algebra.MvPolynomial.Equiv

/-! # Identifying the canonical normal-cone map in polynomial coordinates -/

@[expose] public noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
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

theorem cotangent_span_of_generators (hv : Ideal.span (Set.range fun i ↦ (v i).val) = I) :
    Submodule.span B (Set.range fun i ↦ I.toCotangent (v i)) = ⊤ := by
  apply top_unique
  intro m _
  obtain ⟨z,rfl⟩ := I.toCotangent_surjective m
  let W := Submodule.span B (Set.range fun i ↦ I.toCotangent (v i))
  have hgen (r : R) (hr : r ∈ Ideal.span (Set.range fun i ↦ (v i).val)) :
      ∀ (hi : r ∈ I), I.toCotangent ⟨r,hi⟩ ∈ W := by
    induction hr using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨i,rfl⟩ := ha
      exact fun _ ↦ Submodule.subset_span ⟨i,rfl⟩
    | zero =>
      intro _
      change I.toCotangent 0 ∈ W
      rw [map_zero]; exact W.zero_mem
    | add a b ha hb ih₁ ih₂ =>
      intro _
      have ha' : a ∈ I := hv ▸ ha
      have hb' : b ∈ I := hv ▸ hb
      change I.toCotangent (⟨a,ha'⟩ + ⟨b,hb'⟩) ∈ W
      rw [map_add]; exact W.add_mem (ih₁ _) (ih₂ _)
    | smul r a ha ih =>
      intro _
      have ha' : a ∈ I := hv ▸ ha
      change I.toCotangent (r • (⟨a,ha'⟩ : I)) ∈ W
      rw [map_smul,← IsScalarTower.algebraMap_smul B r]
      exact W.smul_mem _ (ih ha')
  exact hgen z.val (hv.symm ▸ z.property) z.property

theorem symmetricCoordinates_surjective (hv : Ideal.span (Set.range fun i ↦ (v i).val) = I) :
    Function.Surjective (symmetricCoordinates I v) := by
  let P := (symmetricCoordinates I v).range
  let W := P.toSubmodule.comap (SymmetricAlgebra.ι B V)
  have hW : Submodule.span B (Set.range fun i ↦ I.toCotangent (v i)) ≤ W :=
    Submodule.span_le.mpr (fun _ ⟨i,hi⟩ ↦ hi ▸ (show SymmetricAlgebra.ι B V (I.toCotangent (v i)) ∈ P from
      ⟨MvPolynomial.X i,MvPolynomial.aeval_X _ _⟩))
  rw [cotangent_span_of_generators I v hv] at hW
  intro z
  change z ∈ P
  induction z using SymmetricAlgebra.induction with
  | algebraMap b => exact P.algebraMap_mem b
  | ι m => exact hW (show m ∈ (⊤ : Submodule B V) from trivial)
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

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation