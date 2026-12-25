/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.VectorSectionZeroIdeal
public import TruthMines.Core.Geometry.EtaleMotives.ClosedStalkMultiplicity

/-! # Extension of the actual local defining ideal of a closed subscheme

The identity at an ambient stalk holds even for a non-flat base change.
It allows regularity to be transported with the correct local ideal. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
namespace TruthMines.Core.Geometry.EtaleMotives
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

/-- The defining ideal extended to the ambient local ring. The formula
is independent of the affine neighborhood and applies outside the closed
subscheme too (where the result is the unit ideal). -/
def definingIdealAt (I : X.IdealSheafData) (x : X) : Ideal (X.presheaf.stalk x) :=
  ⨆ (U : X.affineOpens) (hx : x ∈ U.val), (I.ideal U).map (X.presheaf.germ U x hx).hom

private theorem definingIdeal_restrict (I : X.IdealSheafData) {U V : X.affineOpens}
    (h : V ≤ U) {x : X} (hx : x ∈ V.val) :
    (I.ideal V).map (X.presheaf.germ V x hx).hom =
    (I.ideal U).map (X.presheaf.germ U x (h hx)).hom := by
  rw [← I.map_ideal h,Ideal.map_map]
  congr 1
  ext b
  exact X.presheaf.germ_res_apply (homOfLE (show V.val ≤ U.val from h)) x hx b

theorem definingIdealAt_chart (I : X.IdealSheafData) (U : X.affineOpens) {x : X} (hx : x ∈ U.val) :
    definingIdealAt I x = (I.ideal U).map (X.presheaf.germ U x hx).hom := by
  apply le_antisymm
  · refine iSup_le fun V ↦ iSup_le fun hv ↦ ?_
    obtain ⟨W,hW,hw,hl⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens (show x ∈ U.val ⊓ V.val from ⟨hx,hv⟩)
    let A : X.affineOpens := ⟨W,hW⟩
    exact (definingIdeal_restrict (V:=A) (U:=V) I (show W ≤ V.val from hl.trans inf_le_right) hw).symm.le.trans
      (definingIdeal_restrict (V:=A) (U:=U) I (show W ≤ U.val from hl.trans inf_le_left) hw).le
  · exact le_iSup_of_le U (le_iSup_of_le hx le_rfl)

theorem definingIdealAt_comap (f : X ⟶ Y) (I : Y.IdealSheafData) (x : X) :
    definingIdealAt (I.comap f) x = (definingIdealAt I (f x)).map (f.stalkMap x).hom := by
  obtain ⟨U,hU,hu,_⟩ := Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens (Opens.mem_top (f x))
  obtain ⟨V,hV,hv,hl⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens (show x ∈ f ⁻¹ᵁ U from hu)
  rw [definingIdealAt_chart (I.comap f) ⟨V,hV⟩ hv,definingIdealAt_chart I ⟨U,hU⟩ hu,
    ideal_comap_chart f I ⟨U,hU⟩ ⟨V,hV⟩ hl,Ideal.map_map,Ideal.map_map]
  congr 1
  ext a
  change X.presheaf.germ V x hv (f.appLE U V hl a) = f.stalkMap x (Y.presheaf.germ U (f x) hu a)
  rw [Scheme.Hom.germ_stalkMap_apply]
  exact X.presheaf.germ_res_apply (homOfLE hl) x hv _

theorem definingIdealAt_closed (i : Y ⟶ X) [IsClosedImmersion i] (y : Y) :
    definingIdealAt i.ker (i y) = RingHom.ker (i.stalkMap y).hom := by
  obtain ⟨U,hU,hu,_⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens (Opens.mem_top (i y))
  rw [definingIdealAt_chart i.ker ⟨U,hU⟩ hu,closed_stalk_kernel i y U hU hu]

theorem definingIdealAt_subscheme (I : X.IdealSheafData) (z : I.subscheme) :
    definingIdealAt I (I.subschemeι z) = RingHom.ker (I.subschemeι.stalkMap z).hom := by
  simpa only [I.ker_subschemeι] using definingIdealAt_closed I.subschemeι z

namespace VectorSection
open Projectivization
variable [AlgebraicGeometry.IsNoetherian X]

theorem zeroIdeal_affine {E : X.Modules} {r : ℕ} (hE : HasLocalFrames E r) (s : Γ(E,⊤))
    (V : X.affineOpens) (e : OpenVectorFrame E V.val r) :
    (zeroIdeal hE s).ideal V = evaluationIdeal (sectionValue s V.val) := by
  let : IsAffine V.val.toScheme := V.prop
  have he := (ideal_restrict_affine (zeroIdeal hE s) V).symm.trans (zeroIdeal_on_frame hE s V.val e)
  have eq := (Scheme.IdealSheafData.equivOfIsAffine (X:=V.val.toScheme)).symm.injective he
  have hh := congrArg (Ideal.map V.val.topIso.hom.hom) eq
  have iden : V.val.topIso.hom.hom.comp V.val.topIso.inv.hom = RingHom.id _ := by
    ext a; exact Iso.inv_hom_id_apply V.val.topIso a
  simpa only [Ideal.map_map,iden,Ideal.map_id] using hh

end VectorSection

end TruthMines.Core.Geometry.EtaleMotives
