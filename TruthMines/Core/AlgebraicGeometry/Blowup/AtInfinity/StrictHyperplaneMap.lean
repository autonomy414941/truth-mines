/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity.StrictRees
public import TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity.NormalGenerators
public import TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity.CompletionHyperplane

/-! # The strict exceptional inclusion is the actual hyperplane S=0

The coefficient map of the closed strict transform acts on the original
conormal algebra by the identity and sends the extra degree-one direction
to zero. Thus it is precisely the hyperplane embedding, as a morphism
of projective schemes rather than merely as a set of points. -/
@[expose] public noncomputable section
open CategoryTheory _root_.AlgebraicGeometry Polynomial
open TruthMines.Core.AlgebraicGeometry.EtaleMotives NormalDeformation
open scoped Polynomial
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
attribute [local instance] completionRing
universe u
variable {R : Type u} [CommRing R] (I : Ideal R)
local notation "φ" => evalRingHom (0 : R)
private abbrev evaluateNormal := normalMap φ (center I) I (center_map_eval I).le

private theorem eval_mem (a : center I) : φ a.val ∈ I :=
  (center_map_eval I).le (Ideal.mem_map_of_mem φ a.property)

private theorem eval_initial (a : center I) :
    evaluateNormal I (normalLinearInitial (center I) a) =
      normalLinearInitial I ⟨φ a.val,eval_mem I a⟩ :=
  normalMap_initial φ (center I) I (center_map_eval I).le a

private theorem eval_constant_component (v : normalRing I) :
    evaluateNormal I (conormalCompletionEquiv I (C v)) = v := by
  let l := (evaluateNormal I).comp ((conormalCompletionEquiv I).toRingHom.comp C)
  refine DFunLike.congr_fun (f := l) (g := RingHom.id _) ?_ v
  refine @normal_hom_ext R _ (normalRing I) (Ideal.Quotient.commRing _) I l _ ?_ ?_
  · intro r
    change evaluateNormal I (conormalCompletionEquiv I (C (algebraMap R (normalRing I) r))) = _
    rw [completion_base,evaluateNormal,normalMap_base]
    change algebraMap R (normalRing I) ((C r).eval 0) = _
    rw [eval_C]; rfl
  · intro a
    change evaluateNormal I (conormalCompletionEquiv I (C (normalLinearInitial I a))) = _
    rw [completion_constant_initial,eval_initial]
    apply congrArg (normalLinearInitial I)
    exact Subtype.ext (eval_C ..)

private theorem eval_new_coordinate :
    evaluateNormal I (conormalCompletionEquiv I X) = 0 := by
  rw [completion_time_initial,eval_initial]
  have h : (⟨φ (timeGenerator I).val,eval_mem I (timeGenerator I)⟩ : I) = 0 := Subtype.ext (Polynomial.eval_X (x := (0 : R)))
  rw [h,map_zero]

theorem gradedStrictHyperplane :
    (mapNormalPieces φ (center I) I (center_map_eval I).le).comp (completionToNormal I) =
      cutGraded I := by
  apply GradedRingHom.toRingHom_injective
  apply Polynomial.ringHom_ext
  · intro r
    exact (eval_constant_component I r).trans (cutTime_C I r).symm
  · exact (eval_new_coordinate I).trans (cutTime_X I).symm

@[reassoc] theorem strictNormal_isHyperplane :
    projectivizedNormalMap φ (center I) I (center_map_eval I) ≫ (projectiveCompletionIso I).hom =
      hyperplaneInclusion I := by
  change Proj.map _ _ ≫ Proj.map _ _ = Proj.map _ _
  simp only [←Proj.map_comp,gradedStrictHyperplane]

end TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
end
