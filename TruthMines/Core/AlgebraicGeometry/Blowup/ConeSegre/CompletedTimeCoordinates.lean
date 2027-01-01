/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre.CompletedInfinitySection
public import TruthMines.Core.AlgebraicGeometry.Blowup.ExceptionalIdealLine

/-! # Normalization of the time section under the exceptional quotient

The genuine Rees section lifts the base parameter; after restriction to
the exceptional divisor its initial form goes to the polynomial variable
with coefficient one in the independent grading on (gr I)[S]. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite _root_.AlgebraicGeometry
open TruthMines.Core.AlgebraicGeometry.EtaleMotives TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
namespace TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
universe u
variable {R : Type u} [CommRing R] (I : Ideal R)
local notation "L" => center I
attribute [local instance] completionRing
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def reesTimeSection : Γ(ProjTwist.moduleSheaf (reesPiece L) 1,⊤) :=
  ProjTwist.polynomialSection (reesPiece L) 1 (op ⊤)
    ⟨parameter L (timeGenerator I),parameter_mem L (timeGenerator I)⟩

/-- The Rees line section includes into functions as the actual coordinate. -/
theorem reesTimeSection_to_function :
    (positiveTwistToStructure L).app ⊤ (reesTimeSection I) =
      regularScalar L (Polynomial.X : Polynomial R) ⊤ :=
  positiveTwistToStructure_generator L (timeGenerator I) ⊤

def normalTimeSection : Γ(ProjTwist.moduleSheaf (normalHomogeneous L) 1,⊤) :=
  ProjTwist.polynomialSection (normalHomogeneous L) 1 (op ⊤)
    ((initialFormMap L).gradedAddHom 1 ⟨parameter L (timeGenerator I),parameter_mem L _⟩)

theorem reesTimeSection_to_normal :
    (reesTwistOnExceptional L 1).hom.app ⊤
      (pullModuleSection (exceptionalEmbedding L) _ ⊤ (reesTimeSection I)) = normalTimeSection I :=
  @ProjTwist.mapPullback_section (reesAlgebra L) (normalRing L) (Submodule (Polynomial R) (reesAlgebra L))
    (Submodule (Polynomial R ⧸ L) (normalRing L)) _ (Ideal.Quotient.commRing _) _ _ _ _
    (reesPiece L) (normalHomogeneous L) (reesGrading L) (normalGrading L)
    (initialFormMap L) _ 1 ⊤ ⟨parameter L (timeGenerator I),parameter_mem _ _⟩

theorem completion_irrelevant :
    HomogeneousIdeal.irrelevant (completionComponent I) ≤
      (HomogeneousIdeal.irrelevant (normalHomogeneous L)).map (normalToCompletion I) := by
  exact @ProjectiveSpace.quotient_irrelevant (normalRing L) (Polynomial (normalRing I))
    (Submodule (Polynomial R ⧸ L) (normalRing L)) (Submodule (R ⧸ I) (Polynomial (normalRing I)))
    (Ideal.Quotient.commRing _) (completionRing I) _ _ _ _ (normalHomogeneous L)
    (completionComponent I) (normalGrading L) _ (normalToCompletion I) (conormalCompletionEquiv I).symm.surjective

abbrev completionTwistMap :=
  @ProjTwist.mapPullback (normalRing L) (Polynomial (normalRing I))
    (Submodule (Polynomial R ⧸ L) (normalRing L)) (Submodule (R ⧸ I) (Polynomial (normalRing I)))
    (Ideal.Quotient.commRing _) (completionRing I) _ _ _ _ (normalHomogeneous L)
    (completionComponent I) (normalGrading L) _ (normalToCompletion I)
    (completion_irrelevant I) 1

theorem normalTimeSection_to_completed :
    Scheme.Modules.Hom.app (X := completedConeProj I) (completionTwistMap I) ⊤
      (pullModuleSection (projectiveCompletionIso I).inv _ ⊤ (normalTimeSection I)) = completedTimeSection I := by
  let g := (normalToCompletion I)
  have z := @ProjTwist.mapPullback_section (normalRing L) (Polynomial (normalRing I))
    (Submodule (Polynomial R ⧸ L) (normalRing L)) (Submodule (R ⧸ I) (Polynomial (normalRing I)))
    (Ideal.Quotient.commRing _) (completionRing I) _ _ _ _ (normalHomogeneous L)
    (completionComponent I) (normalGrading L) _ (normalToCompletion I) (completion_irrelevant I) 1 ⊤
    ((initialFormMap L).gradedAddHom 1 ⟨parameter L (timeGenerator I),parameter_mem L _⟩)
  refine z.trans ?_
  apply congrArg (ProjTwist.polynomialSection (completionComponent I) 1 (op ⊤))
  apply Subtype.ext
  change (conormalCompletionEquiv I).symm (normalLinearInitial L (timeGenerator I)) = Polynomial.X
  exact (conormalCompletionEquiv I).symm_apply_eq.mpr (completion_time_initial I).symm

end TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
end
