/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.ProperSpecialization
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.TestConeBundle
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.RefinedGysin

/-! # Proper comparison on the geometric inverse-image centres and bundles -/
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.ChangeAmbient
@[expose] public noncomputable section
open ChowPush
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {X Y Z : Scheme.{u}} (g : Z ⟶ Y) [IsProper g] (f : Y ⟶ X) (I : X.IdealSheafData)
local notation "J" => I.comap f
local notation "L" => I.comap (g ≫ f)
attribute [local instance] coneMap_proper_of_proper

instance testCenter_proper : IsProper (testCenterMap g f I) :=
  MorphismProperty.of_isPullback (testCenter_cartesian g f I) (inferInstance : IsProper g)
instance testCone_proper : IsProper (testConeMap g f I) := by unfold testConeMap; infer_instance
instance testBundle_proper (r : ℕ) (h : LocallyRegularSequence I r) : IsProper (testBundleMap g f I r h) :=
  MorphismProperty.of_isPullback (testBundle_cartesian g f I r h).flip (inferInstance : IsProper (testCenterMap g f I))

variable {k : Type u} [Field k] (s : Y ⟶ Spec (.of k))
local notation "bY" => Scheme.IdealSheafData.subschemeι (J) ≫ s
local notation "bZ" => Scheme.IdealSheafData.subschemeι (L) ≫ g ≫ s
local notation "cY" => globalConeInclusion (J) ≫ globalToOriginal (J) ≫ s
local notation "cZ" => globalConeInclusion (L) ≫ globalToOriginal (L) ≫ g ≫ s
omit [IsProper g] in
theorem testCenter_field : testCenterMap g f I ≫ (bY) = (bZ) := by rw [←Category.assoc,testCenter_ambient,Category.assoc]
omit [IsProper g] in
theorem testCone_field : testConeMap g f I ≫ (cY) = (cZ) := by
  have a (T : Scheme.{u}) (P : T.IdealSheafData) :
      globalConeInclusion P ≫ globalToOriginal P = normalConeToCenter P ≫ P.subschemeι := (normalConeToCenter_ambient P).symm
  rw [←Category.assoc (globalConeInclusion (J)),a,Category.assoc,
    ←Category.assoc (testConeMap g f I),testCone_center,Category.assoc,testCenter_field,
    ←Category.assoc (globalConeInclusion (L)),a,Category.assoc]
omit [IsProper g] in
theorem testBundle_field (r : ℕ) (h : LocallyRegularSequence I r) :
    testBundleMap g f I r h ≫ pulledNormalProjection f I r h ≫ (bY) =
      pulledNormalProjection (g ≫ f) I r h ≫ (bZ) := by
  rw [←Category.assoc,testBundle_projection,Category.assoc,testCenter_field]

variable [_root_.AlgebraicGeometry.IsNoetherian Y] [_root_.AlgebraicGeometry.IsNoetherian Z] [LocallyOfFiniteType s]
private theorem specialize_proper_represented (B : Z.IdealSheafData) (hB : B = (J).comap g)
    (t : globalNormalCone B ⟶ globalNormalCone (J)) [IsProper t]
    (ht : t ≫ (cY) = globalConeInclusion B ≫ globalToOriginal B ≫ g ≫ s)
    (h : t = eqToHom (congrArg globalNormalCone hB) ≫ coneMap g (J))
    (n : ℤ) (a : ChowGroup (.ofField (g ≫ s)) n) :
    properChowPushOver t (cY) _ ht n (specializationToNormalCone (g ≫ s) B n a) =
    specializationToNormalCone s (J) n (properChowPush g s n a) := by
  subst t
  subst B
  simpa only [eqToHom_refl,Category.id_comp] using specializationToNormalCone_proper g s (J) n a

theorem testCone_specialization (n : ℤ) (a : ChowGroup (.ofField (g ≫ s)) n) :
    properChowPushOver (testConeMap g f I) (cY) (cZ) (testCone_field g f I s) n
      (specializationToNormalCone (g ≫ s) (L) n a) =
    specializationToNormalCone s (J) n (properChowPush g s n a) :=
  specialize_proper_represented g f I s (L) (I.comap_comp g f) (testConeMap g f I)
    (testCone_field g f I s) rfl n a

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.ChangeAmbient
