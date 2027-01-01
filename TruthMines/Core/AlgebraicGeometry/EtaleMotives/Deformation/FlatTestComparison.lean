/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.TestConeBundle
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.GlobalConeBaseChange
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FieldExtensionSchemeDimension

/-! # Cartesian base change of the tested normal cone and its bundle embedding -/
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.ChangeAmbient
@[expose] public noncomputable section
open ChowPush
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {X Y Z : Scheme.{u}} (g : Z ⟶ Y) [Flat g] (f : Y ⟶ X) (I : X.IdealSheafData)
local notation "J" => I.comap f
local notation "L" => I.comap (g ≫ f)

private theorem coneCartesian_untransported (P : Y.IdealSheafData) :
    IsPullback (normalConeToCenter (P.comap g)) (coneMap g P) (centerMap g P) (normalConeToCenter P) := by
  apply IsPullback.of_iso_pullback _ (asIso (coneCenterComparison g P)) (coneCenterComparison_center g P) (coneCenterComparison_cone g P)
  constructor
  rw [←coneCenterComparison_center g P,←coneCenterComparison_cone g P]
  simp only [Category.assoc,pullback.condition]

private theorem coneCartesian_with_ideal (P : Y.IdealSheafData) (Q : Z.IdealSheafData) (h : Q = P.comap g) :
    IsPullback (normalConeToCenter Q) (eqToHom (congrArg globalNormalCone h) ≫ coneMap g P)
      (eqToHom (congrArg Scheme.IdealSheafData.subscheme h) ≫ centerMap g P) (normalConeToCenter P) := by
  subst Q
  simpa only [eqToHom_refl,Category.id_comp] using coneCartesian_untransported g P

/-- A flat map of arbitrary tests pulls back the actual intrinsic cone over their centres. -/
theorem testCone_cartesian_of_flat : IsPullback (normalConeToCenter (L)) (testConeMap g f I)
    (testCenterMap g f I) (normalConeToCenter (J)) :=
  coneCartesian_with_ideal g (J) (L) (I.comap_comp g f)

/-- The closed normal-cone embedding into the pulled normal bundle is preserved by a flat
map of tests; this is not asserted for an arbitrary, nonflat change of test. -/
theorem testEmbedding_cartesian_of_flat (r : ℕ) (h : LocallyRegularSequence I r) :
    IsPullback (refinedConeEmbedding (g ≫ f) I r h) (testConeMap g f I)
      (testBundleMap g f I r h) (refinedConeEmbedding f I r h) := by
  apply IsPullback.of_right _ (testBundle_embedding g f I r h) (testBundle_cartesian g f I r h).flip
  rw [refinedConeEmbedding_over,refinedConeEmbedding_over]
  exact testCone_cartesian_of_flat g f I

theorem testCenter_flat : Flat (testCenterMap g f I) :=
  MorphismProperty.of_isPullback (testCenter_cartesian g f I) (inferInstance : Flat g)
theorem testCenter_lft [LocallyOfFiniteType g] : LocallyOfFiniteType (testCenterMap g f I) :=
  MorphismProperty.of_isPullback (testCenter_cartesian g f I) (inferInstance : LocallyOfFiniteType g)
theorem testCenter_qc [QuasiCompact g] : QuasiCompact (testCenterMap g f I) :=
  MorphismProperty.of_isPullback (testCenter_cartesian g f I) (inferInstance : QuasiCompact g)
attribute [local instance] testCenter_flat testCenter_lft testCenter_qc
theorem testCone_flat : Flat (testConeMap g f I) :=
  MorphismProperty.of_isPullback (testCone_cartesian_of_flat g f I) (testCenter_flat g f I)
theorem testCone_lft [LocallyOfFiniteType g] : LocallyOfFiniteType (testConeMap g f I) :=
  MorphismProperty.of_isPullback (testCone_cartesian_of_flat g f I) (testCenter_lft g f I)
theorem testCone_qc [QuasiCompact g] : QuasiCompact (testConeMap g f I) :=
  MorphismProperty.of_isPullback (testCone_cartesian_of_flat g f I) (testCenter_qc g f I)
attribute [local instance] testCone_flat testCone_lft testCone_qc
theorem testBundle_flat (r : ℕ) (h : LocallyRegularSequence I r) : Flat (testBundleMap g f I r h) :=
  MorphismProperty.of_isPullback (testBundle_cartesian g f I r h).flip (testCenter_flat g f I)
theorem testBundle_lft [LocallyOfFiniteType g] (r : ℕ) (h : LocallyRegularSequence I r) : LocallyOfFiniteType (testBundleMap g f I r h) :=
  MorphismProperty.of_isPullback (testBundle_cartesian g f I r h).flip (testCenter_lft g f I)
theorem testBundle_qc [QuasiCompact g] (r : ℕ) (h : LocallyRegularSequence I r) : QuasiCompact (testBundleMap g f I r h) :=
  MorphismProperty.of_isPullback (testBundle_cartesian g f I r h).flip (testCenter_qc g f I)
attribute [local instance] testBundle_flat testBundle_lft testBundle_qc
variable [LocallyOfFiniteType g] {d : ℕ} (hd : FibersOfPureDimension g d)
include hd
theorem testCenter_pure : FibersOfPureDimension (testCenterMap g f I) d :=
  pureDimension_of_cartesian (testCenter_cartesian g f I) hd
theorem testCone_pure : FibersOfPureDimension (testConeMap g f I) d :=
  pureDimension_of_cartesian (testCone_cartesian_of_flat g f I) (testCenter_pure g f I hd)
theorem testBundle_pure (r : ℕ) (h : LocallyRegularSequence I r) : FibersOfPureDimension (testBundleMap g f I r h) d :=
  pureDimension_of_cartesian (testBundle_cartesian g f I r h).flip (testCenter_pure g f I hd)
end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.ChangeAmbient
