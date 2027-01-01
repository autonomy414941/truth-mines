/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity.CompletionHyperplane
public import TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity.DeformationCover

/-! # The open affine cone inside the completed normal cone

Removing the hyperplane at infinity gives Spec of the *entire* normal
algebra, not the punctured cone. This identifies the actual scheme
structure including its vertex and all multiplicities. -/

@[expose] public noncomputable section
open Polynomial CategoryTheory _root_.AlgebraicGeometry
open scoped Polynomial
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
namespace TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
attribute [local instance] completionRing
open TruthMines.Core.AlgebraicGeometry.EtaleMotives
open NormalDeformation
universe u
variable {R : Type u} [CommRing R] (I : Ideal R)
local notation "Jt" => center I
local notation "tJ" => timeGenerator I

theorem blowupChartEquiv_chartScalar (a : I) (r : R) :
    blowupChartEquiv I a (chartScalar I a r) = algebraMap R _ r := by
  apply Subtype.ext
  exact (blowupChartEquiv_monomial_val I a 0 r (by simp) _).trans (by simp)

def vertexChartEquiv : normalChart Jt tJ ≃+* normalRing I :=
  (exceptionalChartQuotient Jt tJ).symm.trans
    ((scalarQuotCongr ((blowupChartEquiv Jt tJ).trans (timeChartEquiv I))
      (chartScalar Jt tJ (timeGenerator I).val) (NormalDeformation.parameter I)
      ((congrArg (timeChartEquiv I) (blowupChartEquiv_chartScalar Jt tJ (timeGenerator I).val)).trans
        (comparison_time I))).trans (normalConeSpecialFiber I).symm)

theorem vertex_preimage :
    (projectiveCompletionIso I).hom ⁻¹ᵁ (Proj.basicOpen (completionComponent I) X) =
    Proj.basicOpen (normalHomogeneous Jt) (initialFormMap Jt (parameter Jt tJ)) := by
  change Proj.basicOpen _ (conormalCompletionEquiv I X) = _
  exact congrArg (Proj.basicOpen (normalHomogeneous Jt)) (completion_time_initial I)

/-- The familiar affine cone, including its zero section, is literally
the complement of the hyperplane in the projective completion. -/
def affineConeOpenIso :
    (Proj.basicOpen (completionComponent I) X).toScheme ≅ Spec (.of (normalRing I)) :=
  (asIso ((projectiveCompletionIso I).hom ∣_ (Proj.basicOpen (completionComponent I) X))).symm ≪≫
    Scheme.isoOfEq _ (vertex_preimage I) ≪≫
    Proj.basicOpenIsoSpec (normalHomogeneous Jt) _
      ((initialFormMap Jt).map_mem (parameter_mem Jt tJ)) zero_lt_one ≪≫
    (Scheme.Spec.mapIso (vertexChartEquiv I).toCommRingCatIso.op).symm

end TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
