/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.FlatBaseChange
public import Mathlib.AlgebraicGeometry.RelativeGluing
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic

/-! # Cartesian affine charts of the deformation family -/

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
@[expose] public noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
universe u
variable {R S : Type u} [CommRing R] [CommRing S]

def toOriginal (I : Ideal R) : deformationScheme I ⟶ Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (extendedRees I)))

def morphism (f : R →+* S) (I : Ideal R) (J : Ideal S) (h : I.map f ≤ J) :
    deformationScheme J ⟶ deformationScheme I := Spec.map (CommRingCat.ofHom (map f I J h))

@[reassoc] theorem morphism_toOriginal (f : R →+* S) (I : Ideal R) (J : Ideal S)
    (h : I.map f ≤ J) :
    morphism f I J h ≫ toOriginal I = toOriginal J ≫ Spec.map (CommRingCat.ofHom f) := by
  simp only [morphism,toOriginal,← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext (RingHom.ext fun r ↦ map_constant f I J h r)

variable [Algebra R S] [Module.Flat R S] (I : Ideal R)
local notation "Iₛ" => I.map (algebraMap R S)

/-- The Cartesian comparison on affine charts after an arbitrary flat base change. -/
def affinePullbackIso : deformationScheme Iₛ ≅
    pullback (Spec.map (CommRingCat.ofHom (algebraMap R S))) (toOriginal I) :=
  Scheme.Spec.mapIso (flatBaseChange S I).toRingEquiv.toCommRingCatIso.op ≪≫
    (pullbackSpecIso R S (extendedRees I)).symm

@[reassoc (attr := simp)] theorem affinePullbackIso_fst :
    (affinePullbackIso (S := S) I).hom ≫ pullback.fst _ _ = toOriginal Iₛ := by
  change (Spec.map (CommRingCat.ofHom (flatBaseChange S I).toRingEquiv.toRingHom) ≫
    (pullbackSpecIso R S (extendedRees I)).inv) ≫ pullback.fst _ _ = _
  rw [Category.assoc,pullbackSpecIso_inv_fst]
  rw [← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext (RingHom.ext fun a ↦ (flatBaseChange S I).commutes a)

@[reassoc (attr := simp)] theorem affinePullbackIso_snd :
    (affinePullbackIso (S := S) I).hom ≫ pullback.snd _ _ =
      morphism (algebraMap R S) I Iₛ le_rfl := by
  change (Spec.map (CommRingCat.ofHom (flatBaseChange S I).toRingEquiv.toRingHom) ≫
    (pullbackSpecIso R S (extendedRees I)).inv) ≫ pullback.snd _ _ = _
  rw [Category.assoc,pullbackSpecIso_inv_snd]
  rw [← Spec.map_comp]
  congr 1
  refine CommRingCat.hom_ext (RingHom.ext fun z ↦ Subtype.ext (AddMonoidAlgebra.ext (Finsupp.ext fun i ↦ ?_)))
  change ((AddMonoidAlgebra.scalarTensorEquiv (M := ℤ) R S) ((1:S) ⊗ₜ[R] z.val)).coeff i =
    (map (algebraMap R S) I Iₛ le_rfl z).val.coeff i
  rw [AddMonoidAlgebra.scalarTensorEquiv_tmul,one_smul,AddMonoidAlgebra.coeff_mapAlgHom,map_coeff]
  rfl

theorem affineCartesian : IsPullback (toOriginal Iₛ)
    (morphism (algebraMap R S) I Iₛ le_rfl)
    (Spec.map (CommRingCat.ofHom (algebraMap R S))) (toOriginal I) :=
  IsPullback.of_iso_pullback ⟨(morphism_toOriginal _ _ _ _).symm⟩
    (affinePullbackIso I) (affinePullbackIso_fst I) (affinePullbackIso_snd I)

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
