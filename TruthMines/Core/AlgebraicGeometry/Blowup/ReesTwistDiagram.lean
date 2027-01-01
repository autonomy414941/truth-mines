/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.ExceptionalRestriction
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.GradedTwistDiagram

/-! # The intrinsic twists of the relative Rees spectrum

The diagram is formed from the entire affine-open category of the base.
Its transition on twists is induced by the actual coefficient restriction on
polynomials in the Rees rings, not by a desired exceptional line isomorphism.
-/
open TruthMines.Core.AlgebraicGeometry.AffineOpenRestriction (affineRestriction)
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TruthMines.Core.AlgebraicGeometry.EtaleMotives
namespace TruthMines.Core.AlgebraicGeometry.Blowup
universe u
variable {X : Scheme.{u}} (I : X.IdealSheafData)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The base chart with its concrete projective spectrum as its source. -/
def reesChartIn (U : X.affineOpens) : overAffine (I.ideal U) ⟶ scheme I := (relativeReesData I).cover.f U

instance (U : X.affineOpens) : IsOpenImmersion (reesChartIn I U) :=
  inferInstanceAs (IsOpenImmersion ((relativeReesData I).cover.f U))

abbrev reesRestrict {U V : X.affineOpens} (a : U ≤ V) :=
  mapReesPieces (affineRestriction a).hom (I.ideal V) (I.ideal U) (I.map_ideal a).le

theorem reesRestrict_id (U : X.affineOpens) :
    reesRestrict I (le_refl U) = GradedRingHom.id (reesPiece (I.ideal U)) := by
  apply DFunLike.ext
  intro p
  apply Subtype.ext
  change Polynomial.map (affineRestriction (le_refl U)).hom p.val = p.val
  have h : affineRestriction (le_refl U) = 𝟙 Γ(X,U.val) := X.presheaf.map_id _
  rw [h]; exact Polynomial.map_id ..

theorem reesRestrict_comp {U V W : X.affineOpens} (a : U ≤ V) (b : V ≤ W) :
    reesRestrict I (a.trans b) = (reesRestrict I a).comp (reesRestrict I b) := by
  apply DFunLike.ext
  intro p
  apply Subtype.ext
  change Polynomial.map (affineRestriction (a.trans b)).hom p.val =
    Polynomial.map (affineRestriction a).hom (Polynomial.map (affineRestriction b).hom p.val)
  have h : affineRestriction (a.trans b) = affineRestriction b ≫ affineRestriction a :=
    X.presheaf.map_comp (homOfLE (show V.val ≤ W.val from b)).op (homOfLE (show U.val ≤ V.val from a)).op
  rw [h,Polynomial.map_map]; rfl

theorem reesRestrict_over {U V : X.affineOpens} (a : U ≤ V) :
    Proj.map (reesRestrict I a) (mapReesPieces_irrelevant _ _ _ (I.map_ideal a)) ≫
      reesChartIn I V = reesChartIn I U := by
  rw [reesProjMap_eq_compareTo]
  exact (relativeReesData I).cover.trans_map (show U ⟶ V from homOfLE a)

/-- Actual maps on homogeneous twisting modules, including every affine refinement. -/
def reesTwistDiagram (n : ℕ) : X.affineOpensᵒᵖ ⥤ (scheme I).Modules :=
  ProjTwist.chartDiagram (fun U : X.affineOpens ↦ reesAlgebra (I.ideal U))
    (fun U ↦ Submodule Γ(X,U.val) (reesAlgebra (I.ideal U))) (fun U ↦ reesPiece (I.ideal U))
    (fun h ↦ reesRestrict I h) (fun h ↦ mapReesPieces_irrelevant _ _ _ (I.map_ideal h))
    (reesChartIn I) (fun h ↦ reesRestrict_over I h)
    (reesRestrict_id I) (fun a b ↦ reesRestrict_comp I a b) n

/-- The relative homogeneous twist, independently of any identification with a divisor. -/
def reesTwist (n : ℕ) : (scheme I).Modules := limit (reesTwistDiagram I n)
end TruthMines.Core.AlgebraicGeometry.Blowup
