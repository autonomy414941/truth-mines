/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.GlobalCenterFamily
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.GenericTrivialization

/-! # The centre family is the actual product with the affine line -/

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
@[expose] public noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u
variable {X : Scheme.{u}} (I : X.IdealSheafData)
local instance : Quiver.IsThin (gluing I).cover.I₀ := inferInstanceAs (Quiver.IsThin X.affineOpens)

theorem globalCenterProjection_ambient :
    globalCenterProjection I ≫ I.subschemeι = globalCenterInclusion I ≫ globalToOriginal I := by
  apply (centerGluing I).cover.hom_ext
  intro U
  rw [chart_globalCenterProjection_assoc,← (centerChartCartesian I U).w_assoc,
    ← (chartIsPullback I U).w]
  change (polynomialProjection _ ≫ I.subschemeCover.f U) ≫ I.subschemeι =
    centerInclusion _ ≫ (toOriginal _ ≫ U.2.isoSpec.inv) ≫ U.1.ι
  rw [Category.assoc,I.subschemeCover_map_subschemeι,← Category.assoc,
    ← centerOriginalProjection]
  simp [Category.assoc]

theorem centerOverCenterChart (U : X.affineOpens) :
    IsPullback (polynomialProjection _) ((centerGluing I).cover.f U) (I.subschemeCover.f U)
      (globalCenterProjection I) := by
  apply IsPullback.of_right (t := closedCenterCartesian I U)
  · rw [globalCenterProjection_ambient,← centerOriginalProjection]
    exact (centerChartCartesian I U).paste_horiz (chartIsPullback I U)
  · exact (chart_globalCenterProjection I U).symm

variable {k : Type u} [CommRing k] (s : X ⟶ Spec (CommRingCat.of k))

def centerScalar (U : X.affineOpens) : k →+* (Γ(X,U.1) ⧸ I.ideal U) :=
  (Ideal.Quotient.mk _).comp (scalarRestriction s U)

theorem centerScalar_spec (U : X.affineOpens) :
    Spec.map (CommRingCat.ofHom (centerScalar I s U)) =
      I.subschemeCover.f U ≫ I.subschemeι ≫ s := by
  change Spec.map (CommRingCat.ofHom (scalarRestriction s U) ≫ CommRingCat.ofHom (Ideal.Quotient.mk _)) = _
  rw [Spec.map_comp,scalarRestriction_spec,← Category.assoc (I.subschemeCover.f U),
    I.subschemeCover_map_subschemeι]
  simp only [Scheme.IdealSheafData.glueDataObjι,Category.assoc]

theorem centerChart_time (U : X.affineOpens) :
    centerInclusion (I.ideal U) ≫ chartTime s I U = polynomialTransition (centerScalar I s U) := by
  let _ := (scalarRestriction s U).toAlgebra
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]; apply congrArg Spec.map
  apply CommRingCat.hom_ext; apply Polynomial.ringHom_ext
  · intro a
    change centerPolynomial _ (baseParameter k _ (Polynomial.C a)) = Polynomial.map _ (Polynomial.C a)
    rw [baseParameter_C,centerPolynomial_constant,Polynomial.map_C]; rfl
  · change centerPolynomial _ (baseParameter k _ Polynomial.X) = Polynomial.map _ Polynomial.X
    rw [baseParameter_X,centerPolynomial_parameter,Polynomial.map_X]

def globalCenterTime : globalCenterFamily I ⟶ polynomialScheme k :=
  globalCenterInclusion I ≫ globalTime s I

@[reassoc (attr := simp)] theorem chart_globalCenterTime (U : X.affineOpens) :
    (centerGluing I).cover.f U ≫ globalCenterTime I s = polynomialTransition (centerScalar I s U) := by
  rw [globalCenterTime,← (centerChartCartesian I U).w_assoc,chart_globalTime,centerChart_time]

/-- Over every affine base, the closed centre in the deformation is the full product with the affine line. -/
theorem centerProductCartesian :
    IsPullback (globalCenterProjection I) (globalCenterTime I s) (I.subschemeι ≫ s)
      (polynomialProjection k) := by
  apply Scheme.isPullback_of_openCover _ _ _ _ I.subschemeCover.openCover
  intro U
  let H := (centerOverCenterChart I U).flip
  apply (polynomialCartesian (centerScalar I s U)).of_iso H.isoPullback (.refl _) (.refl _) (.refl _)
  · simp [Scheme.Cover.pullbackHom]
  · rw [Iso.refl_hom,Category.comp_id]
    change polynomialTransition (centerScalar I s U) = H.isoPullback.hom ≫
      pullback.fst _ _ ≫ globalCenterTime I s
    rw [← Category.assoc,H.isoPullback_hom_fst,chart_globalCenterTime]
  · simpa only [Iso.refl_hom,Category.comp_id,Category.id_comp,Scheme.AffineOpenCover.openCover_f]
      using centerScalar_spec I s U
  · simp

def centerProductIso : globalCenterFamily I ≅ pullback (I.subschemeι ≫ s) (polynomialProjection k) :=
  (centerProductCartesian I s).isoPullback

/-- The closed immersion from the actual product of the closed subscheme and the affine line. -/
def centerProductInclusion : pullback (I.subschemeι ≫ s) (polynomialProjection k) ⟶ globalDeformation I :=
  (centerProductIso I s).inv ≫ globalCenterInclusion I

instance : IsClosedImmersion (centerProductInclusion I s) := by
  unfold centerProductInclusion
  infer_instance

@[reassoc (attr := simp)]
theorem centerProductInclusion_time :
    centerProductInclusion I s ≫ globalTime s I = pullback.snd _ _ := by
  rw [centerProductInclusion,Category.assoc]
  exact (centerProductCartesian I s).isoPullback_inv_snd

@[reassoc (attr := simp)]
theorem centerProductInclusion_ambient :
    centerProductInclusion I s ≫ globalToOriginal I = pullback.fst _ _ ≫ I.subschemeι := by
  rw [centerProductInclusion,Category.assoc,← globalCenterProjection_ambient,← Category.assoc]
  exact congrArg (fun m ↦ m ≫ I.subschemeι) (centerProductCartesian I s).isoPullback_inv_fst

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
