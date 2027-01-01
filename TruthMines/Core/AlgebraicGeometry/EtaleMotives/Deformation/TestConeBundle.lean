/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.ComposableCharts
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.RefinedConeEmbedding

/-! # The cone-to-bundle embedding for successive test morphisms
The pulled original normal bundles form a Cartesian square even when neither test morphism
is flat. The square of intrinsic cones need not itself be Cartesian. -/
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.ChangeAmbient
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {X Y Z : Scheme.{u}} (g : Z ⟶ Y) (f : Y ⟶ X) (I : X.IdealSheafData)
local notation "J" => I.comap f
local notation "L" => I.comap (g ≫ f)
local notation "K" => Scheme.IdealSheafData.comap (I.comap f) g

private theorem centerTransport {P Q : Z.IdealSheafData} (e : P = Q) :
    eqToHom (congrArg Scheme.IdealSheafData.subscheme e) ≫ Q.subschemeι = P.subschemeι := by subst Q; simp
private theorem coneTransport {P Q : Z.IdealSheafData} (e : P = Q) :
    eqToHom (congrArg globalNormalCone e) ≫ globalConeInclusion Q =
      globalConeInclusion P ≫ eqToHom (congrArg globalDeformation e) := by subst Q; simp
private theorem coneToCenterTransport {P Q : Z.IdealSheafData} (e : P = Q) :
    eqToHom (congrArg globalNormalCone e) ≫ normalConeToCenter Q =
      normalConeToCenter P ≫ eqToHom (congrArg Scheme.IdealSheafData.subscheme e) := by subst Q; simp

def testCenterMap : (L).subscheme ⟶ (J).subscheme :=
  eqToHom (congrArg Scheme.IdealSheafData.subscheme (I.comap_comp g f)) ≫ centerMap g (J)
def testConeMap : globalNormalCone (L) ⟶ globalNormalCone (J) :=
  eqToHom (congrArg globalNormalCone (I.comap_comp g f)) ≫ coneMap g (J)

@[reassoc] theorem testCenter_ambient :
    testCenterMap g f I ≫ (J).subschemeι = (L).subschemeι ≫ g := by
  rw [testCenterMap,Category.assoc,←(centerCartesian g (J)).w,←Category.assoc,centerTransport (I.comap_comp g f)]
/-- The morphism on test centres is the actual pullback of the proper map
of tests when it is proper, and is Cartesian even without properness. -/
theorem testCenter_cartesian :
    IsPullback (L).subschemeι (testCenterMap g f I) g (J).subschemeι := by
  apply isPullback_of_isClosedImmersion _ _ _ _ (testCenter_ambient g f I).symm
  simpa only [Scheme.IdealSheafData.ker_subschemeι] using (I.comap_comp g f).symm

@[reassoc] theorem testCenter_base :
    testCenterMap g f I ≫ centerMap f I = centerMap (g ≫ f) I := by
  apply (cancel_mono I.subschemeι).mp
  rw [Category.assoc,←(centerCartesian f I).w,←(centerCartesian (g ≫ f) I).w,←Category.assoc,
    testCenter_ambient,Category.assoc]

@[reassoc] theorem testCone_base :
    testConeMap g f I ≫ coneMap f I = coneMap (g ≫ f) I := by
  apply (cancel_mono (globalConeInclusion I)).mp
  simp only [testConeMap,Category.assoc,coneMap_inclusion,coneMap_inclusion_assoc]
  rw [←Category.assoc,coneTransport (I.comap_comp g f),Category.assoc,morphism_comp g f I]
  simp [morphismWithIdeal,Category.assoc]
@[reassoc] theorem testCone_center :
    testConeMap g f I ≫ normalConeToCenter (J) =
      normalConeToCenter (L) ≫ testCenterMap g f I := by
  have hc : coneMap g (J) ≫ normalConeToCenter (J) = normalConeToCenter (K) ≫ centerMap g (J) := by
    apply (cancel_mono (J).subschemeι).mp
    rw [Category.assoc,normalConeToCenter_ambient,←Category.assoc,coneMap_inclusion,Category.assoc,morphism_over,
      Category.assoc,←(centerCartesian g (J)).w]
    simp only [←Category.assoc,normalConeToCenter_ambient]
  rw [testConeMap,Category.assoc,hc,←Category.assoc,coneToCenterTransport (I.comap_comp g f),testCenterMap,Category.assoc]

variable (r : ℕ) (h : LocallyRegularSequence I r)
def bundleToOriginalCone : pulledNormalBundle f I r h ⟶ globalNormalCone I :=
  (pulledConeIsoBundle f I r h).inv ≫ pullback.snd (centerMap f I) (normalConeToCenter I)

theorem bundleToCone_cartesian : IsPullback (bundleToOriginalCone f I r h) (pulledNormalProjection f I r h)
    (normalConeToCenter I) (centerMap f I) := by
  apply (IsPullback.of_hasPullback (centerMap f I) (normalConeToCenter I)).flip.of_iso
    (pulledConeIsoBundle f I r h) (.refl _) (.refl _) (.refl _)
  · simp [bundleToOriginalCone]
  · simp [pulledConeIsoBundle_over]
  · simp
  · simp

@[reassoc] theorem refinedConeEmbedding_toOriginalCone :
    refinedConeEmbedding f I r h ≫ bundleToOriginalCone f I r h = coneMap f I := by
  simp [refinedConeEmbedding,bundleToOriginalCone,Category.assoc]

def testBundleMap : pulledNormalBundle (g ≫ f) I r h ⟶ pulledNormalBundle f I r h :=
  (bundleToCone_cartesian f I r h).lift (bundleToOriginalCone (g ≫ f) I r h)
    (pulledNormalProjection (g ≫ f) I r h ≫ testCenterMap g f I) (by
      rw [Category.assoc,testCenter_base]; exact (bundleToCone_cartesian (g ≫ f) I r h).w)

@[reassoc] theorem testBundle_toCone :
    testBundleMap g f I r h ≫ bundleToOriginalCone f I r h = bundleToOriginalCone (g ≫ f) I r h :=
  (bundleToCone_cartesian f I r h).lift_fst ..
@[reassoc] theorem testBundle_projection :
    testBundleMap g f I r h ≫ pulledNormalProjection f I r h =
    pulledNormalProjection (g ≫ f) I r h ≫ testCenterMap g f I :=
  (bundleToCone_cartesian f I r h).lift_snd ..
theorem testBundle_cartesian :
    IsPullback (testBundleMap g f I r h) (pulledNormalProjection (g ≫ f) I r h)
      (pulledNormalProjection f I r h) (testCenterMap g f I) := by
  apply IsPullback.of_right _ (testBundle_projection g f I r h) (bundleToCone_cartesian f I r h)
  rw [testBundle_toCone,testCenter_base]
  exact bundleToCone_cartesian (g ≫ f) I r h

@[reassoc] theorem testBundle_embedding :
    refinedConeEmbedding (g ≫ f) I r h ≫ testBundleMap g f I r h =
    testConeMap g f I ≫ refinedConeEmbedding f I r h := by
  apply (bundleToCone_cartesian f I r h).hom_ext
  · rw [Category.assoc,testBundle_toCone,refinedConeEmbedding_toOriginalCone,Category.assoc,
      refinedConeEmbedding_toOriginalCone,testCone_base]
  · simp only [Category.assoc,testBundle_projection,refinedConeEmbedding_over,refinedConeEmbedding_over_assoc,
      testCone_center]

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.ChangeAmbient
