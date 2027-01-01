/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.GlobalSectionIdealPullback

/-! # Pullback of quasi-coherent ideals on affine charts
For an arbitrary morphism of schemes this computes the pullback ideal by extension
of scalars on any nested pair of affine open neighborhoods. -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u
variable {X Y : Scheme.{u}}
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem ideal_move_open (I : X.IdealSheafData) {U V : X.Opens}
    (e : V = U) (hu : IsAffineOpen U) (hv : IsAffineOpen V) :
    (I.ideal ⟨U,hu⟩).map (X.presheaf.map (eqToHom e).op).hom = I.ideal ⟨V,hv⟩ := by
  subst V
  simp

theorem ideal_restrict_affine (I : X.IdealSheafData) (U : X.affineOpens) :
    I.comap U.val.ι = Scheme.IdealSheafData.ofIdealTop ((I.ideal U).map U.val.topIso.inv.hom) := by
  let : IsAffine U.val.toScheme := U.prop
  let e := Scheme.IdealSheafData.equivOfIsAffine (X:=U.val.toScheme)
  change _ = e.symm _
  apply e.injective
  change e (I.comap U.val.ι) = e (e.symm _)
  rw [e.apply_symm_apply]
  change (I.comap U.val.ι).ideal ⟨⊤,isAffineOpen_top _⟩ = _
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion,Scheme.Opens.ι_appIso]
  change (I.ideal ⟨U.val.ι ''ᵁ ⊤,_⟩).comap (RingHom.id _) = _
  rw [Ideal.comap_id,Scheme.Opens.topIso_inv]
  exact (ideal_move_open I U.val.ι_image_top U.prop _).symm

theorem ideal_comap_chart (f : X ⟶ Y) (I : Y.IdealSheafData)
    (U : Y.affineOpens) (V : X.affineOpens) (h : V.val ≤ f ⁻¹ᵁ U.val) :
    (I.comap f).ideal V = (I.ideal U).map (f.appLE U.val V.val h).hom := by
  let g := f.resLE U.val V.val h
  let : IsAffine V.val.toScheme := V.prop
  let : IsAffine U.val.toScheme := U.prop
  let : QuasiCompact g := inferInstance
  have e : ((I.comap f).comap V.val.ι) = (I.comap U.val.ι).comap g := by
    rw [←Scheme.IdealSheafData.comap_comp,←Scheme.IdealSheafData.comap_comp]
    exact congrArg I.comap (f.resLE_comp_ι h).symm
  rw [ideal_restrict_affine _ V,ideal_restrict_affine _ U,globalIdeal_comap] at e
  have ee := (Scheme.IdealSheafData.equivOfIsAffine (X:=V.val.toScheme)).symm.injective e
  have eg := congrArg (Ideal.map V.val.topIso.hom.hom) ee
  simp only [Ideal.map_map] at eg
  have h1 : V.val.topIso.hom.hom.comp V.val.topIso.inv.hom = RingHom.id _ := by
    ext a
    exact Iso.inv_hom_id_apply V.val.topIso a
  have h2 : V.val.topIso.hom.hom.comp (g.appTop.hom.comp U.val.topIso.inv.hom) = (f.appLE U.val V.val h).hom := by
    ext a
    change V.val.topIso.hom ((f.resLE U.val V.val h).app ⊤ (U.val.topIso.inv a)) = _
    rw [Scheme.Hom.resLE_app_top]
    change V.val.topIso.hom (V.val.topIso.inv (f.appLE U.val V.val h (U.val.topIso.hom (U.val.topIso.inv a)))) = _
    rw [Iso.inv_hom_id_apply,Iso.inv_hom_id_apply]
  simpa only [h1,Ideal.map_id,h2] using eg

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
