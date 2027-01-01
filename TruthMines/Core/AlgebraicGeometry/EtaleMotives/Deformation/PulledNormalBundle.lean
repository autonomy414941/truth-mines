/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.RegularNormalGeometry
public import TruthMines.Core.Algebra.SymmetricBaseChange

/-! # The cone after an arbitrary change of base and the pulled-back normal bundle -/

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
@[expose] public noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
universe u
variable {R S : Type u} [CommRing R] [CommRing S] (I : Ideal R)

/-- Pullback of the normal linear space along a map of centres uses the scalar extension
of the old conormal module. It does not silently replace it by the new conormal module. -/
def pullbackNormalLinearSpace (T : Type u) [CommRing T] [Algebra (R ⧸ I) T] :
    pullback (Spec.map (CommRingCat.ofHom (algebraMap (R ⧸ I) T))) (affineNormalProjection I) ≅
      Spec (CommRingCat.of (SymmetricAlgebra T (T ⊗[R ⧸ I] I.Cotangent))) :=
  pullbackSpecIso (R ⧸ I) T (SymmetricAlgebra (R ⧸ I) I.Cotangent) ≪≫
    Scheme.Spec.mapIso (TruthMines.Core.Algebra.SymmetricBaseChange.scalarExtensionEquiv (R ⧸ I) T I.Cotangent).symm.toRingEquiv.toCommRingCatIso.op

def normalToAmbient : affineNormalLinearSpace I ⟶ Spec (CommRingCat.of R) :=
  affineNormalProjection I ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))

@[reassoc] theorem affineConeEmbedding_ambient :
    affineConeEmbedding I ≫ normalToAmbient I = coneInclusion I ≫ toOriginal I := by
  rw [normalToAmbient,← Category.assoc,affineConeEmbedding_over,coneInclusion,toOriginal,
    ← Spec.map_comp,← Spec.map_comp]
  apply congrArg Spec.map
  exact CommRingCat.hom_ext (RingHom.ext fun r ↦ (specialize_constant I r).symm)

variable [Algebra R S] (rs : List R) (h : RingTheory.Sequence.IsWeaklyRegular R rs)
local notation "J" => Ideal.ofList rs
local notation "f" => Spec.map (CommRingCat.ofHom (algebraMap R S))
local notation "cA" => (coneInclusion J ≫ toOriginal J)
local notation "bA" => normalToAmbient J

def regularPulledConeIso : pullback f cA ≅ pullback f bA where
  hom := pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ (affineRegularNormalIso rs h).hom)
    (by simp only [Category.assoc,affineRegularNormalIso_hom,affineConeEmbedding_ambient,pullback.condition])
  inv := pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ (affineRegularNormalIso rs h).inv) (by
    have e : (affineRegularNormalIso rs h).inv ≫ cA = bA := by
      rw [← affineConeEmbedding_ambient,← affineRegularNormalIso_hom rs h,Iso.inv_hom_id_assoc]
    simp only [Category.assoc,e,pullback.condition])
  hom_inv_id := pullback.hom_ext (by simp) (by simp [-affineRegularNormalIso_hom])
  inv_hom_id := pullback.hom_ext (by simp) (by simp [-affineRegularNormalIso_hom])

/-- Fulton §6.2's cone-to-bundle embedding after arbitrary ambient base change. Even when
the original immersion is regular, the upper cone need not be a bundle. -/
def pulledRegularBundleEmbedding :
    coneChart ((J).map (algebraMap R S)) ⟶ pullback f bA :=
  affineConeComparison (S := S) J ≫ (regularPulledConeIso (S := S) rs h).hom

instance : IsClosedImmersion (pulledRegularBundleEmbedding (S := S) rs h) := by
  unfold pulledRegularBundleEmbedding
  infer_instance

instance [Module.Flat R S] : IsIso (pulledRegularBundleEmbedding (S := S) rs h) := by
  unfold pulledRegularBundleEmbedding
  infer_instance

@[reassoc (attr := simp)] theorem pulledRegularBundleEmbedding_fst :
    pulledRegularBundleEmbedding (S := S) rs h ≫ pullback.fst _ _ =
      coneInclusion ((J).map (algebraMap R S)) ≫ toOriginal _ := by
  simp [pulledRegularBundleEmbedding,regularPulledConeIso]

@[reassoc (attr := simp)] theorem pulledRegularBundleEmbedding_snd :
    pulledRegularBundleEmbedding (S := S) rs h ≫ pullback.snd _ _ =
      coneTransition (algebraMap R S) J ((J).map (algebraMap R S)) le_rfl ≫ affineConeEmbedding J := by
  simp [pulledRegularBundleEmbedding,regularPulledConeIso]

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation