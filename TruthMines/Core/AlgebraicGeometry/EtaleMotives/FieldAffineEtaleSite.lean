module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FiniteEtaleSchemes
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.FieldTheory.AbsoluteGaloisGroup

/-!
# The affine étale site of a field

Every affine étale scheme over a field is finite. The finite étale
Galois equivalence therefore identifies the objects and morphisms of
Mathlib's actual small affine étale site of the field with finite
continuous Galois sets. The affine site is already a dense subsite of
the small étale site, by Mathlib.

Reference: Stacks Project, Lemma 58.2.2 (03QR), and the finite-set equivalence
assertion of Lemma 58.6.3 (0BNE).
-/

@[expose] public section

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry
open scoped FintypeCatDiscrete

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives

universe u

variable (K : Type u) [Field K]

/-- An affine étale scheme over a field is automatically finite over it.
This includes the empty scheme. -/
theorem affineEtaleOverField_isFinite (Y : Over (Spec (.of K)))
    [IsAffine Y.left] [Etale Y.hom] : IsFinite Y.hom := by
  obtain ⟨A, ⟨e⟩⟩ := (essImage_algSpec (G := Y)).mpr inferInstance
  have hi : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget _).map e.hom))
  have he : Etale ((algSpec (.of K)).obj A).hom := by
    rw [← e.hom.w]
    infer_instance
  have he' : Etale (Spec.map (CommRingCat.ofHom (algebraMap K A.unop))) := he
  have : Algebra.Etale K A.unop := RingHom.etale_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @Etale)).mp he')
  have : Module.Finite K A.unop := Algebra.FormallyUnramified.finite_of_free K _
  have hf : IsFinite ((algSpec (.of K)).obj A).hom :=
    ((algSpec_finiteEtale_iff K A).mpr ⟨inferInstance, inferInstance⟩).1
  have hi' : IsIso e.inv.left := inferInstanceAs (IsIso ((Over.forget _).map e.inv))
  have h : IsFinite (e.inv.left ≫ ((algSpec (.of K)).obj A).hom) := inferInstance
  rwa [e.inv.w] at h

/-- The native affine étale site of the field maps to the category of finite
étale schemes. -/
def affineEtaleToFiniteScheme :
    (Spec (CommRingCat.of K)).AffineEtale ⥤ FiniteEtaleScheme K :=
  ObjectProperty.lift _ (Scheme.AffineEtale.Spec _ ⋙ Scheme.Etale.forget _) (fun X ↦ by
    let Y := (Scheme.AffineEtale.Spec _ ⋙ Scheme.Etale.forget _).obj X
    have : IsAffine Y.left := inferInstanceAs (IsAffine (Spec X.left.unop))
    have : Etale Y.hom := X.prop
    exact ⟨affineEtaleOverField_isFinite K Y, inferInstance⟩)

instance : (affineEtaleToFiniteScheme K).Full :=
  inferInstanceAs (ObjectProperty.lift _ _ _).Full

instance : (affineEtaleToFiniteScheme K).Faithful :=
  inferInstanceAs (ObjectProperty.lift _ _ _).Faithful

instance : (affineEtaleToFiniteScheme K).EssSurj where
  mem_essImage X := by
    obtain ⟨A, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := finiteEtaleSpec K) X
    let f : Spec (CommRingCat.of A.unop) ⟶ Spec (CommRingCat.of K) :=
      Spec.map (CommRingCat.ofHom (algebraMap K A.unop))
    have : Etale f := ((finiteEtaleSpec K).obj A).property.2
    exact ⟨Scheme.AffineEtale.mk f, ⟨e⟩⟩

instance : (affineEtaleToFiniteScheme K).IsEquivalence where

/-- Equivalence of the native affine étale site with the finite étale
scheme category over a field. -/
def affineEtaleFiniteSchemeEquiv :
    (Spec (CommRingCat.of K)).AffineEtale ≌ FiniteEtaleScheme K :=
  (affineEtaleToFiniteScheme K).asEquivalence

variable (Ω : Type u) [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]

/-- The native small affine étale site of a field is equivalent, on its
underlying category, to finite continuous Galois sets. -/
def affineEtaleGaloisEquiv :
    (Spec (CommRingCat.of K)).AffineEtale ≌ FiniteGaloisAction K Ω :=
  (affineEtaleFiniteSchemeEquiv K).trans (finiteEtaleSchemeGaloisEquivalence K Ω)

/-- For perfect base fields (in particular number fields and finite fields),
the algebraic closure is a separable closure. The underlying category equivalence uses
the same group type as the continuous cohomology theory, not a competing
definition; no cohomology comparison is asserted here. -/
def affineEtaleAbsoluteGaloisEquiv [PerfectField K] :
    (Spec (CommRingCat.of K)).AffineEtale ≌
      ContAction FintypeCat.{u} (Field.absoluteGaloisGroup K) :=
  affineEtaleGaloisEquiv K (AlgebraicClosure K)

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
