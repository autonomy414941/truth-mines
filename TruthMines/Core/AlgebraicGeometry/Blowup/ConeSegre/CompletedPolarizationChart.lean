/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre.CompletedInfinitySection
/-! # The twisting-line comparison for a completed affine cone
The graded isomorphism identifies the two positive twists. Its action on
the distinguished section is used in the marked gluing argument. -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TruthMines.Core.AlgebraicGeometry.EtaleMotives TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
open TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
namespace TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre
universe u
variable {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens)
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "K" => I.ideal U
local notation "L" => center K
local notation "e" => (projectiveCompletionIso K).inv
attribute [local instance] completionRing

def completionCoordinateTwist :
    (Scheme.Modules.pullback e).obj (ProjTwist.moduleSheaf (normalHomogeneous L) 1) ≅
      ProjTwist.moduleSheaf (completionComponent K) 1 :=
  @quotientTwistIso (normalRing L) (Polynomial (normalRing K))
    (Submodule (Polynomial (Γ(X,U.val)) ⧸ L) (normalRing L)) (Submodule (Γ(X,U.val) ⧸ K) (Polynomial (normalRing K)))
    (Ideal.Quotient.commRing _) (completionRing K) _ _ _ _ (normalHomogeneous L) (completionComponent K)
    (normalGrading L) _ (normalToCompletion K) (conormalCompletionEquiv K).symm.surjective 1 L
    (fun b : L ↦ ⟨initialFormMap L (parameter L b),(initialFormMap L).map_mem (parameter_mem L b)⟩)
    (completedLinear_cover K)

end TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre
end
