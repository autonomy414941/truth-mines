/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity.StrictHyperplaneMap

/-! # Change of coefficients on the completed graded normal algebra

The restriction on the polynomial completion is the coefficientwise map
on the old normal cone, fixing the added variable. This is verified on
all degrees, not inferred from an abstract isomorphism of the charts. -/
@[expose] public noncomputable section
open CategoryTheory _root_.AlgebraicGeometry Polynomial
open TruthMines.Core.AlgebraicGeometry.EtaleMotives NormalDeformation
open scoped Polynomial
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
namespace TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
universe u
variable {R A : Type u} [CommRing R] [CommRing A]
variable (f : R →+* A) (I : Ideal R) (K : Ideal A) (e : I.map f = K)

include e in
theorem polynomialCenter_map : (center I).map (mapRingHom f) = center K := by
  rw [center,center,Ideal.map_sup,Ideal.map_map,Polynomial.mapRingHom_comp_C,
    ←Ideal.map_map, e, Ideal.map_span,Set.image_singleton]
  change _ ⊔ Ideal.span {(X : R[X]).map f} = _
  rw [Polynomial.map_X]

abbrev timeNormalMap := normalMap (mapRingHom f) (center I) (center K) (polynomialCenter_map f I K e).le

private theorem coefficient_square_const (v : normalRing I) :
    timeNormalMap f I K e (conormalCompletionEquiv I (C v)) =
      conormalCompletionEquiv K (C (normalMap f I K e.le v)) := by
  let l := (timeNormalMap f I K e).comp ((conormalCompletionEquiv I).toRingHom.comp C)
  let r := (conormalCompletionEquiv K).toRingHom.comp (C.comp (normalMap f I K e.le))
  refine DFunLike.congr_fun (f := l) (g := r) ?_ v
  refine @normal_hom_ext R _ (normalRing (center K)) (Ideal.Quotient.commRing _) I l r ?_ ?_
  · intro x
    change timeNormalMap f I K e (conormalCompletionEquiv I (C (algebraMap R (normalRing I) x))) = _
    rw [completion_base,timeNormalMap,normalMap_base]
    change algebraMap A[X] _ ((C x).map f) = conormalCompletionEquiv K (C (normalMap f I K e.le _))
    rw [map_C,normalMap_base,completion_base]
  · intro a
    change timeNormalMap f I K e (conormalCompletionEquiv I (C (normalLinearInitial I a))) =
      conormalCompletionEquiv K (C (normalMap f I K e.le (normalLinearInitial I a)))
    rw [completion_constant_initial,timeNormalMap,normalMap_initial,normalMap_initial,completion_constant_initial]
    apply congrArg (normalLinearInitial (center K))
    exact Subtype.ext (map_C ..)

theorem completion_coefficient_map (p : (normalRing I)[X]) :
    timeNormalMap f I K e (conormalCompletionEquiv I p) =
      conormalCompletionEquiv K (p.map (normalMap f I K e.le)) := by
  let l := (timeNormalMap f I K e).comp (conormalCompletionEquiv I).toRingHom
  let r := (conormalCompletionEquiv K).toRingHom.comp (mapRingHom (normalMap f I K e.le))
  refine DFunLike.congr_fun (f := l) (g := r) ?_ p
  apply Polynomial.ringHom_ext
  · intro v
    exact (coefficient_square_const f I K e v).trans
      (congrArg (conormalCompletionEquiv K) (Polynomial.map_C ..)).symm
  · change timeNormalMap f I K e (conormalCompletionEquiv I X) =
      conormalCompletionEquiv K (X.map (normalMap f I K e.le))
    rw [Polynomial.map_X,completion_time_initial,completion_time_initial,timeNormalMap,normalMap_initial]
    apply congrArg (normalLinearInitial (center K))
    exact Subtype.ext (Polynomial.map_X ..)

end TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
end
