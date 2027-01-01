/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.GlobalRegularCone
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.GlobalConeBaseChange
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorTotalSpaceBaseChange

/-! # The normal cone of the inverse image of a regular immersion
For an arbitrary test morphism the new cone is a closed subscheme of the
pullback of the original normal bundle. A flat test morphism suffices for this comparison to be an isomorphism. -/
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
open Projectivization
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {X Y : Scheme.{u}} (f : Y ⟶ X) (I : X.IdealSheafData) (c : ℕ)
  (h : LocallyRegularSequence I c)
local notation "uZ" => ChangeAmbient.centerMap f I
abbrev pulledConormal := (Scheme.Modules.pullback (uZ)).obj (conormalModule I)
abbrev pulledFrames := HasLocalFrames.pullback (uZ) (he I c h)
abbrev pulledNormalBundle := VectorTotalSpace.total (pulledConormal f I) c (pulledFrames f I c h)
abbrev pulledNormalProjection := VectorTotalSpace.projection (pulledConormal f I) c (pulledFrames f I c h)

def pulledConeIsoBundle : ChangeAmbient.coneCenterTarget f I ≅ pulledNormalBundle f I c h := by
  let e := regularConeIso I c h
  let t := pullback.map (uZ) (normalConeToCenter I) (uZ) (bundleProjection I c h)
    (𝟙 _) e.hom (𝟙 _) (by simp) (by simpa [e,regularConeIso] using (regularConeMap_over I c h).symm)
  exact asIso t ≪≫ (VectorTotalSpace.ChangeBase.isPullback (f:=uZ) (he I c h)).flip.isoPullback.symm

@[reassoc (attr := simp)] theorem pulledConeIsoBundle_over :
    (pulledConeIsoBundle f I c h).hom ≫ pulledNormalProjection f I c h =
      pullback.fst (uZ) (normalConeToCenter I) := by
  unfold pulledConeIsoBundle
  change (_ ≫ _) ≫ _ = _
  rw [Category.assoc,Iso.symm_hom,(VectorTotalSpace.ChangeBase.isPullback (f:=uZ) (he I c h)).flip.isoPullback_inv_fst]
  exact (pullback.lift_fst ..).trans (Category.comp_id _)


/-- The scheme-theoretic cone embedding defining refined Gysin. -/
def refinedConeEmbedding : globalNormalCone (I.comap f) ⟶ pulledNormalBundle f I c h :=
  ChangeAmbient.coneCenterComparison f I ≫ (pulledConeIsoBundle f I c h).hom

instance : IsClosedImmersion (refinedConeEmbedding f I c h) := by
  unfold refinedConeEmbedding; infer_instance

instance [Flat f] : IsIso (refinedConeEmbedding f I c h) := by
  unfold refinedConeEmbedding; infer_instance

@[reassoc (attr := simp)] theorem refinedConeEmbedding_over :
    refinedConeEmbedding f I c h ≫ pulledNormalProjection f I c h =
      normalConeToCenter (I.comap f) := by
  unfold refinedConeEmbedding
  rw [Category.assoc,pulledConeIsoBundle_over,ChangeAmbient.coneCenterComparison_center]
end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
