/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre.RegularProjectiveCompletion
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.RelativeTautologicalSections
public import TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre.CompletedTimeCoordinates
/-! # Positive polarization in a genuine regular projective bundle chart
The scalar quotient coordinate is transported to the actual polynomial
parameter, with coefficient one even over nonreduced affine rings. -/
open TruthMines.Core.AlgebraicGeometry.VectorBundle.SymmetricChart (sectionRing sectionModule)
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TruthMines.Core.AlgebraicGeometry.EtaleMotives
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization
open TruthMines.Core.Algebra.SymmetricGrading
open Projectivization.Relative
open TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
namespace TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre
universe u
variable {X : Scheme.{u}} (I : X.IdealSheafData) (c : ℕ) (h : LocallyRegularSequence I c)
  (U : FramedAmbient I c)
set_option quotPrecheck false
local notation "E" => conormalModule I
local notation "A" => VectorTotalSpace.augmented E
local notation "b" => U.property.some
local notation "K" => I.ideal U.val
local notation "V" => VectorTotalSpace.augmentOpen E c (frameU I c U.val b)
local notation "f" => completedRegularGraded I c h U.val b
local notation "e" => (regularCompletionChartIso I c h U).hom
local notation "eps" => VectorTotalSpace.augmentedSections E (centerOpen I U.val)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] completionRing

def regularSymmetricTwist : (Scheme.Modules.pullback e).obj
    (ProjTwist.moduleSheaf (gradedPiece (sectionRing A (c+1) V) (sectionModule A (c+1) V)) 1) ≅
      completedTwist K :=
  @symmetricQuotientTwistIso (sectionRing A (c+1) V) (sectionModule A (c+1) V) _ _ _
    (Polynomial (normalRing K)) (Submodule (Γ(X,U.val.val) ⧸ K) (Polynomial (normalRing K)))
    (completionRing K) _ _ (completionComponent K) _ f (completedRegular_bijective I c h U.val b).2 1

theorem regularTimePolynomial :
    f (SymmetricAlgebra.ι (sectionRing A (c+1) V) (sectionModule A (c+1) V) ((eps).symm (0,1))) =
    (Polynomial.X : Polynomial (normalRing K)) := by
  rw [completedRegular_generator,LinearEquiv.apply_symm_apply]
  simp

theorem regularSymmetricTwist_time :
    (regularSymmetricTwist I c h U).hom.app ⊤
      (pullModuleSection e _ ⊤ (ProjTwist.polynomialSection _ 1 (op ⊤)
        (Relative.degreeOne A (c+1) V ((eps).symm (0,1))))) = completedTimeSection K := by
  let v := Relative.degreeOne A (c+1) V ((eps).symm (0,1))
  have eq := @ProjTwist.mapPullback_section _ (Polynomial (normalRing K))
    (Submodule (sectionRing A (c+1) V) (SymmetricAlgebra (sectionRing A (c+1) V) (sectionModule A (c+1) V)))
    (Submodule (Γ(X,U.val.val) ⧸ K) (Polynomial (normalRing K))) _ (completionRing K) _ _ _ _
    (gradedPiece (sectionRing A (c+1) V) (sectionModule A (c+1) V)) (completionComponent K) _ _ f
    (ProjectiveSpace.quotient_irrelevant f (completedRegular_bijective I c h U.val b).2) 1 ⊤ v
  refine eq.trans ?_
  apply congrArg (ProjTwist.polynomialSection (completionComponent K) 1 (op ⊤))
  exact Subtype.ext (regularTimePolynomial I c h U)
end TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre
end
