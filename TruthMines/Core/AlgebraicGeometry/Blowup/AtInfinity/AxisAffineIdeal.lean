/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity.AxisAffine
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.VectorZeroRegular

/-! # Affine equations of the relative zero-time centre

For any affine test scheme the actual inverse-image ideal is precisely
the old ideal extended by the polynomial constants, plus the time variable.
This also applies on every affine open of an arbitrary base scheme. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry Polynomial
open TruthMines.Core.AlgebraicGeometry.EtaleMotives
open ChowPush.ProjectiveLine NormalDeformation
open scoped Polynomial
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
universe u
variable {R : CommRingCat.{u}}

theorem affine_axis_ideal (I : (Spec R).IdealSheafData) :
    affineIdeal ((I.map (axisZero (Spec R))).comap (nativeAffineIso R PUnit.{u+1}).inv) =
      center (affineIdeal I) := by
  let e := nativeAffineIso R PUnit.{u+1}
  let a := affineCenterIso I
  let p := Spec.map (CommRingCat.ofHom (evalClosed (affineIdeal I)))
  have hw : p ≫ e.inv = a.hom ≫ I.subschemeι ≫ axisZero (Spec R) := by
    apply (cancel_mono e.hom).mp
    rw [Category.assoc,Iso.inv_hom_id,Category.comp_id,Category.assoc,Category.assoc,
      axisZero_affine,← Category.assoc a.hom,affineCenterIso_over]
    change Spec.map (CommRingCat.ofHom _) = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp]
    rfl
  have sq : IsPullback p a.hom e.inv (I.subschemeι ≫ axisZero (Spec R)) :=
    IsPullback.of_vert_isIso ⟨hw⟩
  change affineIdeal ((I.subschemeι ≫ axisZero (Spec R)).ker.comap e.inv) = _
  rw [ker_comap_open_square _ _ _ _ sq,ZeroSection.affineIdeal_specMap,center_eq_ker]
  rfl

theorem affine_axis_ideal_over {X : Scheme.{u}} (I : X.IdealSheafData) (u : Spec R ⟶ X) :
    affineIdeal ((I.map (axisZero X)).comap ((nativeAffineIso R PUnit.{u+1}).inv ≫
      AffineSpace.map PUnit.{u+1} u)) = center (affineIdeal (I.comap u)) := by
  rw [Scheme.IdealSheafData.comap_comp,axisCenter_baseChange]
  exact affine_axis_ideal (I.comap u)

end TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
end
