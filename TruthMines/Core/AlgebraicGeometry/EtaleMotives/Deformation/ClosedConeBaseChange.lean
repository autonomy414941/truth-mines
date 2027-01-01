/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.ConeCartesian
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.CartesianFamily

/-! # Normal cones under arbitrary change of the ambient base -/

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
@[expose] public noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u
variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] (I : Ideal R)
local notation "Iₛ" => I.map (algebraMap R S)
local notation "baseSpec" => Spec.map (CommRingCat.ofHom (algebraMap R S))
local notation "pullD" => pullback baseSpec (toOriginal I)

def deformationBaseComparison : deformationScheme Iₛ ⟶ pullD :=
  Spec.map (CommRingCat.ofHom (baseChange S I).toRingHom) ≫ (pullbackSpecIso R S (extendedRees I)).inv

instance : IsClosedImmersion (deformationBaseComparison (S := S) I) := by
  let : IsClosedImmersion (Spec.map (CommRingCat.ofHom (baseChange S I).toRingHom)) :=
    IsClosedImmersion.spec_of_surjective _ (baseChange_surjective S I)
  unfold deformationBaseComparison
  infer_instance

@[reassoc (attr := simp)]
theorem deformationBaseComparison_snd :
    deformationBaseComparison (S := S) I ≫ pullback.snd _ _ = morphism (algebraMap R S) I Iₛ le_rfl := by
  unfold deformationBaseComparison toOriginal morphism
  rw [Category.assoc,pullbackSpecIso_inv_snd,← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  refine RingHom.ext fun z ↦ Subtype.ext (AddMonoidAlgebra.ext (Finsupp.ext fun j ↦ ?_))
  change ((AddMonoidAlgebra.scalarTensorEquiv (M := ℤ) R S) ((1:S) ⊗ₜ[R] z.val)).coeff j =
    (map (algebraMap R S) I Iₛ le_rfl z).val.coeff j
  rw [AddMonoidAlgebra.scalarTensorEquiv_tmul,one_smul,AddMonoidAlgebra.coeff_mapAlgHom,map_coeff]
  rfl

@[reassoc (attr := simp)]
theorem deformationBaseComparison_fst :
    deformationBaseComparison (S := S) I ≫ pullback.fst _ _ = toOriginal Iₛ := by
  unfold deformationBaseComparison toOriginal
  rw [Category.assoc,pullbackSpecIso_inv_fst,← Spec.map_comp]
  apply congrArg Spec.map
  exact CommRingCat.hom_ext (RingHom.ext ((baseChange S I).commutes))

local notation "pullC" => pullback (pullback.snd baseSpec (toOriginal I)) (coneInclusion I)

def coneBaseComparison : coneChart Iₛ ⟶ pullC :=
  pullback.lift (coneInclusion Iₛ ≫ deformationBaseComparison (S := S) I)
    (coneTransition (algebraMap R S) I Iₛ le_rfl) (by
      rw [Category.assoc,deformationBaseComparison_snd]
      exact (coneTransitionCartesian (algebraMap R S) I Iₛ le_rfl).w)

/-- This is a pullback of the possibly strict inclusion of the new deformation space. -/
theorem coneBaseComparisonCartesian :
    IsPullback (coneInclusion Iₛ) (coneBaseComparison (S := S) I)
      (deformationBaseComparison (S := S) I) (pullback.fst (pullback.snd baseSpec (toOriginal I)) (coneInclusion I)) := by
  apply IsPullback.of_bot (t := IsPullback.of_hasPullback (pullback.snd baseSpec (toOriginal I)) (coneInclusion I))
  · rw [deformationBaseComparison_snd]
    change IsPullback (coneInclusion Iₛ) (pullback.lift _ _ _ ≫ pullback.snd _ _) _ _
    rw [pullback.lift_snd]
    exact coneTransitionCartesian (algebraMap R S) I Iₛ le_rfl
  · exact (pullback.lift_fst _ _ _).symm

instance : IsClosedImmersion (coneBaseComparison (S := S) I) :=
  MorphismProperty.of_isPullback (coneBaseComparisonCartesian (S := S) I) (inferInstance : IsClosedImmersion (deformationBaseComparison (S := S) I))


/-- The double pullback is the ordinary scalar extension of the old cone over the old ambient. -/
theorem comparisonTargetCartesian :
    IsPullback (pullback.fst (pullback.snd baseSpec (toOriginal I)) (coneInclusion I) ≫
      pullback.fst baseSpec (toOriginal I))
      (pullback.snd (pullback.snd baseSpec (toOriginal I)) (coneInclusion I))
      baseSpec (coneInclusion I ≫ toOriginal I) :=
  (((IsPullback.of_hasPullback (pullback.snd baseSpec (toOriginal I)) (coneInclusion I)).flip).paste_vert
    (IsPullback.of_hasPullback baseSpec (toOriginal I)).flip).flip

/-- The actual cone of the inverse-image ideal maps by a closed immersion to the old cone
pulled back over the ambient base. This need not be an isomorphism for nonflat base change. -/
def affineConeComparison : coneChart Iₛ ⟶ pullback baseSpec (coneInclusion I ≫ toOriginal I) :=
  coneBaseComparison (S := S) I ≫ (comparisonTargetCartesian (S := S) I).isoPullback.hom

instance : IsClosedImmersion (affineConeComparison (S := S) I) := by
  unfold affineConeComparison
  infer_instance

instance [Module.Flat R S] : IsIso (deformationBaseComparison (S := S) I) := by
  have eq : deformationBaseComparison (S := S) I = (affinePullbackIso (S := S) I).hom := by
    apply pullback.hom_ext <;> simp
  rw [eq]
  infer_instance

instance [Module.Flat R S] : IsIso (coneBaseComparison (S := S) I) :=
  (coneBaseComparisonCartesian (S := S) I).isIso_snd_of_isIso

instance [Module.Flat R S] : IsIso (affineConeComparison (S := S) I) := by
  unfold affineConeComparison
  infer_instance

@[reassoc (attr := simp)] theorem affineConeComparison_left :
    affineConeComparison (S := S) I ≫ pullback.fst _ _ = coneInclusion Iₛ ≫ toOriginal Iₛ := by
  simp [affineConeComparison,coneBaseComparison,Category.assoc]

@[reassoc (attr := simp)] theorem affineConeComparison_right :
    affineConeComparison (S := S) I ≫ pullback.snd _ _ = coneTransition (algebraMap R S) I Iₛ le_rfl := by
  simp [affineConeComparison,coneBaseComparison,Category.assoc]

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
