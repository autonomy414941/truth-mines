/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre.AugmentedRegularChart
/-! # The geometric regular comparison commutes with restriction of charts
The two chosen frames need not agree. The ordinary cone comparison and vector
bundle charts already form actual Cartesian squares; both sides below restrict
the same global morphism to the same affine open. -/
open TruthMines.Core.AlgebraicGeometry.AffineOpenRestriction (affineRestriction)
open TruthMines.Core.AlgebraicGeometry.VectorBundle.SymmetricChart (chartGraded)
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial Opposite
open TruthMines.Core.AlgebraicGeometry.EtaleMotives TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
open Projectivization Projectivization.Relative
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre
universe u
variable {X : Scheme.{u}} (I : X.IdealSheafData) (c : ℕ) (h : LocallyRegularSequence I c)
local instance : Quiver.IsThin (gluing I).cover.I₀ := inferInstanceAs (Quiver.IsThin X.affineOpens)
variable {U V : X.affineOpens} (a : U ≤ V)
  (b : OpenVectorFrame (conormalModule I) (centerOpen I U) c)
  (d : OpenVectorFrame (conormalModule I) (centerOpen I V) c)
include a in
theorem centerFramed_le : frameU I c U b ≤ frameU I c V d :=
  (TopologicalSpace.Opens.map I.subschemeι.base).monotone a

/-- The homogeneous, point-independent ring equality underlying descent. -/
theorem regularChart_restrict :
    (normalMap (affineRestriction a).hom (I.ideal V) (I.ideal U) (I.map_ideal a).le).comp
        (comparisonRing I c h V d).hom =
      (comparisonRing I c h U b).hom.comp
        (chartGraded (conormalModule I) c (centerFramed_le I c a b d)).toRingHom := by
  let j := (ambientBundleChart I c h V d)
  let f := normalMap (affineRestriction a).hom (I.ideal V) (I.ideal U) (I.map_ideal a).le
  let g := (chartGraded (conormalModule I) c (centerFramed_le I c a b d)).toRingHom
  let qU := comparisonRing I c h U b
  let qV := comparisonRing I c h V d
  have t : Spec.map (CommRingCat.ofHom f) ≫ Spec.map qV =
        Spec.map qU ≫ Spec.map (CommRingCat.ofHom g) := by
    apply (cancel_mono j).mp
    have cs := (coneGluing I).cover.trans_map (show U ⟶ V from homOfLE a)
    let transition : frameU I c U b ⟶ frameU I c V d := homOfLE (centerFramed_le I c a b d)
    have vs := (VectorTotalSpace.gluing (conormalModule I) c (he I c h)).cover.trans_map transition
    change Spec.map (CommRingCat.ofHom f) ≫ coneIn I V = coneIn I U at cs
    change Spec.map (CommRingCat.ofHom g) ≫ j = ambientBundleChart I c h U b at vs
    rw [Category.assoc,Category.assoc,vs,(coneMap_cartesian I c h V d).w,
      ←Category.assoc,cs,(coneMap_cartesian I c h U b).w]
  rw [←Spec.map_comp,←Spec.map_comp] at t
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective t)

end TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre
end
