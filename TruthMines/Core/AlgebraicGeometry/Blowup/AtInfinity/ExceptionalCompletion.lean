/- SPDX-License-Identifier: MIT -/
module
public import Mathlib.AlgebraicGeometry.Cover.Directed
public import TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity.CompletedConeRestriction
public import TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity.CompletionChartPreimage

/-! # The exceptional divisor at infinity is the relative projective completion

Stacks Project, §42.53(5)--(7). The graded algebra of the relative
projective spectrum is the conormal algebra with one polynomial variable
of degree one. The diagram below uses its coefficient maps on every affine
open, rather than maps transported from the exceptional divisor. The
isomorphism identifies the boundary hyperplane and the entire open cone.
No finiteness or separatedness of the input scheme is needed. -/
open TruthMines.Core.AlgebraicGeometry.AffineOpenRestriction (affineRestriction)
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry
open TruthMines.Core.AlgebraicGeometry.EtaleMotives NormalDeformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
namespace TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
universe u
variable {X : Scheme.{u}} (I : X.IdealSheafData)

/-- The diagram of genuine local Proj((gr I)[S]) with polynomial
coefficient maps, fixing the variable S, on all chart inclusions. -/
def completedConeDiagram : X.affineOpens ⥤ Scheme.{u} where
  obj U := completedConeProj (I.ideal U)
  map {U V} a := completedConeMap (affineRestriction (leOfHom a)).hom
    (I.ideal V) (I.ideal U) (I.map_ideal (leOfHom a))
  map_id U := by
    apply (cancel_mono (completedConeChart I U)).mp
    rw [completedConeChart_restrict,Category.id_comp]
  map_comp {U V W} a b := by
    apply (cancel_mono (completedConeChart I W)).mp
    rw [Category.assoc,completedConeChart_restrict,completedConeChart_restrict,completedConeChart_restrict]

def completionAtlasIso :
    completedConeDiagram I ≅ Scheme.Cover.functorOfLocallyDirected (completionAmbientCover I) :=
  NatIso.ofComponents (completionChartAsPreimage I) (by
    intro U V a
    apply (cancel_mono ((completionAmbientCover I).f V)).mp
    rw [Category.assoc,completionChartAsPreimage_hom_fac,Category.assoc]
    change _ = (completionChartAsPreimage I U).hom ≫
      Scheme.Cover.trans (completionAmbientCover I) a ≫ (completionAmbientCover I).f V
    rw [Scheme.Cover.trans_map]
    exact (completedConeChart_restrict I (leOfHom a)).trans (completionChartAsPreimage_hom_fac I U).symm)

/-- The scheme-theoretic exceptional divisor as a cocone over the
completed graded conormal algebra of the *original* centre. -/
def completionCocone : Cocone (completedConeDiagram I) :=
  (Cocone.precompose (completionAtlasIso I).hom).obj (Scheme.Cover.coconeOfLocallyDirected (completionAmbientCover I))

theorem completionCocone_ι (U : X.affineOpens) :
    (completionCocone I).ι.app U = completedConeChart I U :=
  completionChartAsPreimage_hom_fac I U

/-- Universal property in schemes, not just an identification on
underlying topological spaces or on the individual affine charts. -/
def completionIsColimit : IsColimit (completionCocone I) :=
  (IsColimit.precomposeHomEquiv (completionAtlasIso I) _).symm
    (Scheme.OpenCover.isColimitCoconeOfLocallyDirected (completionAmbientCover I))

instance : HasColimit (completedConeDiagram I) :=
  HasColimit.mk ⟨completionCocone I,completionIsColimit I⟩

/-- The genuine relative projective completion of the old conormal
algebra is the exceptional divisor of the projective blowup family. -/
def exceptionalCompletionIso :
    colimit (completedConeDiagram I) ≅ exceptional (I.map (infinitySection X)) :=
  (colimit.isColimit _).coconePointUniqueUpToIso (completionIsColimit I)

@[reassoc (attr := simp)] theorem ι_exceptionalCompletionIso (U : X.affineOpens) :
    colimit.ι (completedConeDiagram I) U ≫ (exceptionalCompletionIso I).hom =
      completedConeChart I U :=
  (IsColimit.comp_coconePointUniqueUpToIso_hom _ _ U).trans (completionCocone_ι I U)

end TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
end
