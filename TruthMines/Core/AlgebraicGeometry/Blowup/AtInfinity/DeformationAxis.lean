/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity.AxisAffineIdeal
public import TruthMines.Core.AlgebraicGeometry.Blowup.Functorial
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.RelativeCoordinate

/-! # The extended deformation maps to the zero-time blowup

On each intrinsic affine chart of the deformation the pullback of the
centre is generated precisely by the regular deformation parameter. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry
open TruthMines.Core.AlgebraicGeometry.EtaleMotives
open ChowPush.ProjectiveLine NormalDeformation
open scoped Polynomial nonZeroDivisors
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
universe u
variable {X : Scheme.{u}} (I : X.IdealSheafData)

/-- The existing global time morphism is given by its actual polynomial on every chart. -/
theorem relativeTime_on_affine (U : X.affineOpens) :
    (gluing I).cover.f U ≫ relativeTime I =
      Spec.map (CommRingCat.ofHom (polynomialTime (I.ideal U))) ≫
        (nativeAffineIso (Γ(X,U.val)) PUnit.{u+1}).inv ≫
          AffineSpace.map PUnit.{u+1} U.property.fromSpec := by
  let h := CommRingCat.ofHom (polynomialTime (I.ideal U))
  let A := CommRingCat.of Γ(X,U.val)
  apply AffineSpace.hom_ext
  · rw [Category.assoc,relativeTime_over,Category.assoc,Category.assoc,AffineSpace.map_over,
      ← Category.assoc _ (𝔸(PUnit.{u+1}; Spec A) ↘ Spec A),nativeAffineIso_inv_over,
      ← Category.assoc,← Spec.map_comp,← CommRingCat.ofHom_comp]
    have H : (polynomialTime (I.ideal U)).comp Polynomial.C = algebraMap A (extendedRees (I.ideal U)) :=
      RingHom.ext (polynomialTime_C (I.ideal U))
    rw [H]
    exact (chartIsPullback I U).w.symm.trans (Category.assoc ..)
  · rintro ⟨⟩
    simp only [Scheme.Hom.comp_appTop,CommRingCat.comp_apply,relativeTime_coord,
      AffineSpace.map_appTop_coord,nativeAffineIso_inv_coord]
    have ht := timeSection_chart I U
    have hc := congr($(Scheme.ΓSpecIso_inv_naturality h).hom Polynomial.X)
    change _ = (Spec.map h).appTop ((Scheme.ΓSpecIso (.of (Polynomial A))).inv Polynomial.X)
    refine Eq.trans ?_ hc
    apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _).hom).injective
    change (Scheme.ΓSpecIso _).hom (((gluing I).cover.f U).appTop (timeSection I)) =
      (Scheme.ΓSpecIso _).hom ((Scheme.ΓSpecIso _).inv (h Polynomial.X))
    rw [ht,Iso.inv_hom_id_apply]
    exact (polynomialTime_X (I.ideal U)).symm

private theorem affineIdeal_eq_centerOnSpec {A : CommRingCat.{u}} {Y : Scheme.{u}}
    (K : Y.IdealSheafData) (f : Spec A ⟶ Y) : affineIdeal (K.comap f) = centerOnSpec K f := by
  change ((K.comap f).ideal ⟨⊤,isAffineOpen_top _⟩).comap (Scheme.ΓSpecIso A).inv.hom =
    ((K.comap f).ideal ⟨⊤,isAffineOpen_top _⟩).map (Scheme.ΓSpecIso A).hom.hom
  exact Ideal.comap_symm (Scheme.ΓSpecIso A).commRingCatIsoToRingEquiv

abbrev ambientTimeChart (U : X.affineOpens) : Spec (.of (Polynomial Γ(X,U.val))) ⟶ 𝔸(PUnit.{u+1}; X) :=
  (nativeAffineIso Γ(X,U.val) PUnit.{u+1}).inv ≫ AffineSpace.map PUnit.{u+1} U.property.fromSpec

instance ambientTimeChart_open (U : X.affineOpens) : IsOpenImmersion (ambientTimeChart U) := by
  let : IsOpenImmersion (AffineSpace.map PUnit.{u+1} U.property.fromSpec) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion)
      (AffineSpace.isPullback_map (n := PUnit.{u+1}) U.property.fromSpec).flip inferInstance
  dsimp only [ambientTimeChart]
  infer_instance

theorem ambientTimeChart_center (U : X.affineOpens) :
    centerOnSpec (I.map (axisZero X)) (ambientTimeChart U) = center (I.ideal U) := by
  rw [← affineIdeal_eq_centerOnSpec,affine_axis_ideal_over I U.property.fromSpec,
    affineIdeal_eq_centerOnSpec,centerOnSpec_fromSpec]

/-- Exact equation of the pullback of the global centre on a deformation chart. -/
theorem inverseCenter_on_chart (U : X.affineOpens) :
    centerOnSpec ((I.map (axisZero X)).comap (relativeTime I)) ((gluing I).cover.f U) =
      Ideal.span {NormalDeformation.parameter (I.ideal U)} := by
  rw [centerOnSpec_comap,relativeTime_on_affine,centerOnSpec_comp]
  change (centerOnSpec (I.map (axisZero X)) (ambientTimeChart U)).map _ = _
  rw [ambientTimeChart_center,Spec.preimage_map]
  exact center_map_polynomialTime _

/-- On the global deformation, the scheme-theoretic inverse-image ideal
of the zero-time centre is an effective Cartier ideal, for every base and ideal. -/
theorem inverseCenter_effective :
    IsEffectiveCartierIdeal ((I.map (axisZero X)).comap (relativeTime I)) := by
  let V : Scheme.AffineOpenCover.{u} (globalDeformation I) :=
    { I₀ := X.affineOpens
      X := fun U ↦ CommRingCat.of (extendedRees (I.ideal U))
      f := fun U ↦ (gluing I).cover.f U
      idx := (gluing I).cover.idx
      covers := (gluing I).cover.covers
      map_prop := (gluing I).cover.map_prop }
  exact ⟨V, fun U ↦ ⟨NormalDeformation.parameter (I.ideal U),
    isRegular_iff_mem_nonZeroDivisors.mp (parameter_regular (I.ideal U)), inverseCenter_on_chart I U⟩⟩

/-- The intrinsic deformation family has its canonical map into the actual blowup. -/
def toZeroTimeBlowup : globalDeformation I ⟶ scheme (I.map (axisZero X)) :=
  (lift_unique _ _ (inverseCenter_effective I)).choose

@[reassoc (attr := simp)]
theorem toZeroTimeBlowup_over :
    toZeroTimeBlowup I ≫ projection (I.map (axisZero X)) = relativeTime I :=
  (lift_unique _ _ (inverseCenter_effective I)).choose_spec.1

end TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
end
