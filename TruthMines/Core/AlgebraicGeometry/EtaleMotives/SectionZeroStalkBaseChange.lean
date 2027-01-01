/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.AffineIdealSheafPullback
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorSectionZeroIdeal
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ClosedStalkMultiplicity

/-! # Extension of the actual local defining ideal of a closed subscheme

The identity at an ambient stalk holds even for a non-flat base change.
It allows regularity to be transported with the correct local ideal. -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u
variable {X Y : Scheme.{u}}
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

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
variable [_root_.AlgebraicGeometry.IsNoetherian X]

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

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
