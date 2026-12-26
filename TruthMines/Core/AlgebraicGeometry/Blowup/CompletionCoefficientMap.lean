/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.StrictHyperplaneMap

/-! # Change of coefficients on the completed graded normal algebra

The restriction on the polynomial completion is the coefficientwise map
on the old normal cone, fixing the added variable. This is verified on
all degrees, not inferred from an abstract isomorphism of the charts. -/
@[expose] public noncomputable section
open CategoryTheory _root_.AlgebraicGeometry Polynomial
open TruthMines.Core.Geometry.EtaleMotives NormalDeformation
open scoped Polynomial
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
namespace TruthMines.Core.AlgebraicGeometry.Blowup.TimeChart
universe u
variable {R A : Type u} [CommRing R] [CommRing A]
variable (f : R →+* A) (I : Ideal R) (K : Ideal A) (e : I.map f = K)
attribute [local instance] completionRing

include e in
theorem polynomialCenter_map : (center I).map (mapRingHom f) = center K := by
  rw [center,center,Ideal.map_sup,Ideal.map_map,Polynomial.mapRingHom_comp_C,
    ←Ideal.map_map, e, Ideal.map_span,Set.image_singleton]
  change _ ⊔ Ideal.span {(X : R[X]).map f} = _
  rw [Polynomial.map_X]

private theorem normalMap_base {B T : Type u} [CommRing B] [CommRing T]
    (g : B →+* T) (L : Ideal B) (M : Ideal T) (h : L.map g ≤ M) (b : B) :
    normalMap g L M h (algebraMap B (normalRing L) b) = algebraMap T (normalRing M) (g b) := by
  rw [←specialize_constant,normalMap_specialize,map_constant,specialize_constant]

private theorem normalMap_initial {B T : Type u} [CommRing B] [CommRing T]
    (g : B →+* T) (L : Ideal B) (M : Ideal T) (h : L.map g ≤ M) (a : L) :
    normalMap g L M h (normalLinearInitial L a) =
      normalLinearInitial M ⟨g a.val,h (Ideal.mem_map_of_mem g a.property)⟩ := by
  rw [normalLinearInitial_eq,normalMap_monomial,normalLinearInitial_eq]
  rfl

private theorem normal_hom_ext {B : Type u} [CommRing B] (I : Ideal R) (g h : normalRing I →+* B)
    (h₀ : ∀ r : R, g (algebraMap R (normalRing I) r) = h (algebraMap R (normalRing I) r))
    (h₁ : ∀ a : I, g (normalLinearInitial I a) = h (normalLinearInitial I a)) : g = h := by
  apply RingHom.ext
  intro v
  obtain ⟨w,rfl⟩ := normalSymmetricPresentation_surjective I v
  let t := (normalSymmetricPresentation I).toRingHom
  change (g.comp t) w = (h.comp t) w
  induction w using SymmetricAlgebra.induction with
  | algebraMap r =>
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective r
    exact ((congrArg g ((normalSymmetricPresentation I).commutes _)).trans (h₀ r)).trans
      (congrArg h ((normalSymmetricPresentation I).commutes _)).symm
  | ι x =>
    obtain ⟨a,rfl⟩ := I.toCotangent_surjective x
    exact ((congrArg g (normalSymmetricPresentation_generator I a)).trans (h₁ a)).trans
      (congrArg h (normalSymmetricPresentation_generator I a)).symm
  | add a b ha hb =>
    exact ((g.comp t).map_add a b).trans ((congrArg₂ (· + ·) ha hb).trans ((h.comp t).map_add a b).symm)
  | mul a b ha hb =>
    exact ((g.comp t).map_mul a b).trans ((congrArg₂ (· * ·) ha hb).trans ((h.comp t).map_mul a b).symm)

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

end TruthMines.Core.AlgebraicGeometry.Blowup.TimeChart
end
