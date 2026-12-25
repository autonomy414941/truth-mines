/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.VectorZeroRegular
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.VectorZeroBaseChange
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.RegularTestCone
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.ProperRefinedGysin
public import TruthMines.Core.Geometry.EtaleMotives.ProjectiveChowProjection

/-! # Zero-section Gysin on integral subbundles
Identify the actual centre of the test, with its scheme structure, and evaluate
the refined class on the total space over each integral base cycle. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.ZeroSection
open Projectivization VectorTotalSpace ChowPush
@[expose] public noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] NormalDeformation.centerNoetherian NormalDeformation.bundleNoetherian
variable {k : Type u} [Field k] {B W A T : Scheme.{u}}

/-- Identify the source of a closed immersion with the subscheme of its kernel ideal. -/
def centerIso (z : W ⟶ T) [IsClosedImmersion z] (J : T.IdealSheafData) (e : J = z.ker) :
    W ≅ J.subscheme := by
  subst J
  exact asIso z.toImage

@[reassoc (attr := simp)]
theorem centerIso_over (z : W ⟶ T) [IsClosedImmersion z] (J : T.IdealSheafData) (e : J = z.ker) :
    (centerIso z J e).hom ≫ J.subschemeι = z := by
  subst J; exact z.toImage_imageι

/-- The kernel description in a Cartesian test does not require the test to be flat. -/
theorem ker_from_square (z : W ⟶ T) (u : W ⟶ B) (t : T ⟶ A) (i : B ⟶ A)
    [IsClosedImmersion i] (sq : IsPullback z u t i) : i.ker.comap t = z.ker := by
  rw [←Scheme.IdealSheafData.ker_fst_of_isClosedImmersion,←sq.isoPullback_hom_fst,
    Scheme.Hom.ker_comp_of_isIso]

variable (E : B.Modules) (r : ℕ) (h : HasLocalFrames E r)
variable (F : W.Modules) (hF : HasLocalFrames F r)
variable (t : (total F r hF) ⟶ total E r h)
variable (hw : (Scheme.IdealSheafData.comap ((Scheme.Hom.ker (affineZero E r h))) t) = ((affineZero F r hF)).ker)
variable [IsIntegral W] [AlgebraicGeometry.IsNoetherian W]
variable (v : ((total F r hF)) ⟶ Spec (.of k)) [LocallyOfFiniteType v] [QuasiCompact v] [IsSeparated v]

include hw in
/-- Refined zero-section Gysin on the total space of an integral test bundle whose
scheme-theoretic zero section is the test centre. -/
theorem gysin_total_fundamental (p : ℤ)
    (hy : fundamentalCycle ((total F r hF)) ∈ degreeCycles (.ofField v) (p+r)) :
    ∃ hc : fundamentalCycle ((Scheme.IdealSheafData.comap ((Scheme.Hom.ker (affineZero E r h))) t)).subscheme ∈ degreeCycles (.ofField (((Scheme.IdealSheafData.comap ((Scheme.Hom.ker (affineZero E r h))) t)).subschemeι ≫ v)) p,
      refinedGysin t ((Scheme.Hom.ker (affineZero E r h))) r (affineZero_regularSequence E r h) v p
        (QuotientAddGroup.mk (⟨fundamentalCycle ((total F r hF)),hy⟩ :
          degreeCycles (.ofField v) (p+r))) =
          QuotientAddGroup.mk (⟨fundamentalCycle ((Scheme.IdealSheafData.comap ((Scheme.Hom.ker (affineZero E r h))) t)).subscheme,hc⟩ :
            degreeCycles (.ofField (((Scheme.IdealSheafData.comap ((Scheme.Hom.ker (affineZero E r h))) t)).subschemeι ≫ v)) p) := by
  have it := totalIntegral F r hF
  have nw : Nonempty ((Scheme.IdealSheafData.comap ((Scheme.Hom.ker (affineZero E r h))) t)).subscheme :=
    Nonempty.map ((centerIso ((affineZero F r hF)) ((Scheme.IdealSheafData.comap ((Scheme.Hom.ker (affineZero E r h))) t)) hw)).hom inferInstance
  have ic := isIntegral_of_isOpenImmersion ((centerIso ((affineZero F r hF)) ((Scheme.IdealSheafData.comap ((Scheme.Hom.ker (affineZero E r h))) t)) hw)).inv
  have hj : LocallyRegularSequence ((Scheme.IdealSheafData.comap ((Scheme.Hom.ker (affineZero E r h))) t)) r := by rw [hw]; exact affineZero_regularSequence F r hF
  have hi := coneEmbedding_iso_of_regular_test t ((Scheme.Hom.ker (affineZero E r h))) r (affineZero_regularSequence E r h)
    (((Scheme.IdealSheafData.comap ((Scheme.Hom.ker (affineZero E r h))) t)).subschemeι ≫ v) hj
  exact refinedGysin_fundamental_of_integral t ((Scheme.Hom.ker (affineZero E r h))) r (affineZero_regularSequence E r h) v p hy
end
end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.ZeroSection
