/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity.AffineConeInFamily
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.GlobalRegularCone
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.RestrictedVectorFrame
/-! # The completed normal cone is covered by framed ambient affines
The indexing order is inclusion of *ambient* affine opens. Containment of
their traces on the centre need not imply containment of the ambient opens.
The common refinement below is therefore chosen around the ambient image
of the point of the scheme-theoretic overlap. -/
open TruthMines.Core.AlgebraicGeometry.AffineOpenRestriction (affineRestriction)
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry TopologicalSpace.Opens
open TruthMines.Core.AlgebraicGeometry.EtaleMotives TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation Projectivization
namespace TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre
universe u
variable {X : Scheme.{u}} (I : X.IdealSheafData) (c : ℕ)
abbrev FramedAmbient := {U : X.affineOpens // Nonempty (OpenVectorFrame (conormalModule I) (centerOpen I U) c)}
variable (h : LocallyRegularSequence I c)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "T" => exceptional (I.map (infinitySection X))
/-- All framed charts, not just a single choice of regular generators. -/
abbrev regularCompletionCover : (T).OpenCover where
  I₀ := FramedAmbient I c
  X U := completedConeProj (I.ideal U.val)
  f U := completedConeChart I U.val
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x ↦ ?_,fun U ↦ inferInstanceAs (IsOpenImmersion (completedConeChart I U.val))⟩
    obtain ⟨U,hU,b,_⟩ := goodChart_at I c h (exceptionalToOldCenter I x)
    exact ⟨⟨U,b⟩,(Set.ext_iff.mp (completionChart_range I U) x).mpr hU⟩

instance : Preorder (regularCompletionCover I c h).I₀ := inferInstanceAs (Preorder (FramedAmbient I c))

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
instance : (regularCompletionCover I c h).LocallyDirected where
  trans {U V} j := completedConeMap (affineRestriction (show U.val ≤ V.val from leOfHom j)).hom
    (I.ideal V.val) (I.ideal U.val) (I.map_ideal (show U.val ≤ V.val from leOfHom j))
  trans_id U := by
    apply (cancel_mono (completedConeChart I U.val)).mp
    rw [completedConeChart_restrict]
    exact (Category.id_comp (completedConeChart I U.val)).symm
  trans_comp {U V W} j l := by
    apply (cancel_mono (completedConeChart I W.val)).mp
    simp only [Category.assoc,completedConeChart_restrict]
  w {U V} j := completedConeChart_restrict I _
  directed {U V} p := by
    let u := completedConeChart I U.val
    let v := completedConeChart I V.val
    let e : pullback u v ⟶ T := pullback.fst u v ≫ u
    let x := exceptionalBaseMap I (e p)
    have hU : x ∈ U.val.val := (Set.ext_iff.mp (completionChart_range I U.val) (e p)).mp
      ⟨(pullback.fst u v : pullback u v ⟶ _) p,rfl⟩
    have hV : x ∈ V.val.val := (Set.ext_iff.mp (completionChart_range I V.val) (e p)).mp
      ⟨(pullback.snd u v : pullback u v ⟶ _) p,
        (congrArg (fun z : pullback u v ⟶ T ↦ z p) (pullback.condition (f := u) (g := v))).symm⟩
    obtain ⟨O,hO,ho,le⟩ := isBasis_iff_nbhd.mp X.isBasis_affineOpens
      (show x ∈ U.val.val ⊓ V.val.val from ⟨hU,hV⟩)
    let W : X.affineOpens := ⟨O,hO⟩
    have i : W ≤ U.val := le.trans inf_le_left
    have j : W ≤ V.val := le.trans inf_le_right
    let F : FramedAmbient I c := ⟨W,⟨restrictVectorFrame U.property.some
      ((TopologicalSpace.Opens.map I.subschemeι.base).monotone i)⟩⟩
    obtain ⟨w,ew⟩ := (Set.ext_iff.mp (completionChart_range I W) (e p)).mpr ho
    refine ⟨F,homOfLE i,homOfLE j,w,?_⟩
    let l := completedConeMap (affineRestriction i).hom (I.ideal U.val) (I.ideal W) (I.map_ideal i)
    let r := completedConeMap (affineRestriction j).hom (I.ideal V.val) (I.ideal W) (I.map_ideal j)
    have lu : l ≫ u = completedConeChart I W := completedConeChart_restrict I i
    have rv : r ≫ v = completedConeChart I W := completedConeChart_restrict I j
    let m : completedConeProj (I.ideal W) ⟶ pullback u v := pullback.lift l r (lu.trans rv.symm)
    have mf : m ≫ pullback.fst u v = l := pullback.lift_fst ..
    have me : m ≫ e = completedConeChart I W :=
      (Category.assoc m (pullback.fst u v) u).symm.trans ((congrArg (· ≫ u) mf).trans lu)
    apply e.isOpenEmbedding.injective
    change e (m w) = e p
    exact (Scheme.Hom.comp_apply m e w).symm.trans
      ((congrArg (fun z : completedConeProj (I.ideal W) ⟶ T ↦ z w) me).trans ew)
  property_trans {U V} j := by
    let i : U.val ≤ V.val := leOfHom j
    let f := completedConeMap (affineRestriction i).hom (I.ideal V.val) (I.ideal U.val) (I.map_ideal i)
    have : IsOpenImmersion (f ≫ completedConeChart I V.val) := by
      rw [show f ≫ _ = _ from completedConeChart_restrict I i]
      infer_instance
    exact IsOpenImmersion.of_comp f (completedConeChart I V.val)
end TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre
end
