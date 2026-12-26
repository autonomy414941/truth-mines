/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre.CompletedInfinitySection
public import TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre.SegreMoment
/-! # The intrinsic positive blowup line on each completed-cone chart
The diagram uses the actual kernel of the exceptional immersion, including
for coordinate affines that are not literally the scheme's chosen fromSpec
presentation. It does not identify line bundles merely by their fibres. -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TruthMines.Core.Geometry.EtaleMotives TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
open TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
namespace TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre
universe u
variable {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens)
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "J" => I.map (infinitySection X)
local notation "K" => I.ideal U
local notation "L" => center K
local notation "B" => infinityReesChart I U
local notation "Z" => exceptionalEmbedding L
local notation "D" => divisorInBlowup J
local notation "e" => (projectiveCompletionIso K).inv
attribute [local instance] completionRing

theorem chartKernel : (D).ker.comap B = (Z).ker :=
  ker_comap_open_square D Z (exceptionalOnInfinityChart I U) B (exceptionalOnInfinityChart_square I U)

/-- Open pullback of the Rees line on the blowup of projective time. -/
def reesLine_timeChart :
    (Scheme.Modules.pullback B).obj (reesTwist J 1) ≅ ProjTwist.moduleSheaf (reesPiece L) 1 :=
  (Scheme.Modules.pullback B).mapIso (exceptionalIdealLineIso J) ≪≫
    openPulledIdealIso (D).ker B ≪≫ eqToIso (congrArg ambientIdealModule (chartKernel I U)) ≪≫
    ambientIdealIsKernel Z ≪≫ (exceptionalIdealIso L).symm

def completionCoordinateTwist :
    (Scheme.Modules.pullback e).obj (ProjTwist.moduleSheaf (normalHomogeneous L) 1) ≅
      ProjTwist.moduleSheaf (completionComponent K) 1 :=
  @quotientTwistIso (normalRing L) (Polynomial (normalRing K))
    (Submodule (Polynomial (Γ(X,U.val)) ⧸ L) (normalRing L)) (Submodule (Γ(X,U.val) ⧸ K) (Polynomial (normalRing K)))
    (Ideal.Quotient.commRing _) (completionRing K) _ _ _ _ (normalHomogeneous L) (completionComponent K)
    (normalGrading L) _ (normalToCompletion K) (conormalCompletionEquiv K).symm.surjective 1 L
    (fun b : L ↦ ⟨initialFormMap L (parameter L b),(initialFormMap L).map_mem (parameter_mem L b)⟩)
    (completedLinear_cover K)

/-- The line in the Segre definition restricts to the actual positive
homogeneous twist on Proj((gr I)[S]). -/
def intrinsicCompletionTwist :
    (Scheme.Modules.pullback (completedConeChart I U)).obj (completionHyperplane I) ≅
      ProjTwist.moduleSheaf (completionComponent K) 1 := by
  let h : completedConeChart I U ≫ D = (e ≫ Z) ≫ B := by
    simp only [completedConeChart,Category.assoc,exceptionalOnInfinityChart_over]
  exact (Scheme.Modules.pullbackComp (completedConeChart I U) D).app _ ≪≫
    (Scheme.Modules.pullbackCongr h).app _ ≪≫
    ((Scheme.Modules.pullbackComp (e ≫ Z) B).app _).symm ≪≫
    (Scheme.Modules.pullback (e ≫ Z)).mapIso (reesLine_timeChart I U) ≪≫
    ((Scheme.Modules.pullbackComp e Z).app _).symm ≪≫
    (Scheme.Modules.pullback e).mapIso (reesTwistOnExceptional L 1) ≪≫
    completionCoordinateTwist I U
end TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre
end
