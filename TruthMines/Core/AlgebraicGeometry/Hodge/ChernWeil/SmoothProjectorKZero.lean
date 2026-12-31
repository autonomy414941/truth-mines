module

public import TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.TotalCharacter
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Tactic.Ring

/-!
# Grothendieck ring and Chern character of smooth projectors

Use the finite smooth idempotent presentation: isomorphic images are
identified, block sum gives addition, tensor gives multiplication,
and the trivial line gives the unit. The universal property characterizes
the Grothendieck ring and gives the unital geometric Chern-character map.
-/

@[expose] public section

namespace TruthMines.Core.AlgebraicGeometry.Hodge

open scoped ContDiff Manifold
open SmoothFormMatrix Matrix MvPolynomial
noncomputable section

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [FiniteDimensional ℝ E]

/-- A finite smooth idempotent in standard finite coordinates. -/
structure SmoothProjectorRep (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [FiniteDimensional ℝ E] where
  size : ℕ
  mat : Matrix (Fin size) (Fin size) (SmoothForm E M 0)
  idem : wedge mat mat = mat

namespace SmoothProjectorRep

def directSum (p q : SmoothProjectorRep E M) : SmoothProjectorRep E M :=
  let e := finSumFinEquiv (m := p.size) (n := q.size)
  ⟨p.size + q.size, Matrix.reindex e e (fromBlocks p.mat 0 0 q.mat),
    wedge_projector_reindex e (wedge_projector_blockDiagonal p.idem q.idem)⟩

def tensor (p q : SmoothProjectorRep E M) : SmoothProjectorRep E M :=
  let e := finProdFinEquiv (m := p.size) (n := q.size)
  ⟨p.size * q.size, Matrix.reindex e e (wedgeKronecker p.mat q.mat),
    wedge_projector_reindex e (wedgeKronecker_projector p.idem q.idem)⟩

def trivialLine : SmoothProjectorRep E M :=
  ⟨1, trivialLineProjector, trivialLineProjector_isProjector⟩

@[no_expose] def zero : SmoothProjectorRep E M :=
  ⟨0, 0, by
    apply ofHomogeneous_injective
    change ofHomogeneous (wedge (0 : Matrix (Fin 0) (Fin 0) (SmoothForm E M 0)) 0) = ofHomogeneous 0
    rw [ofHomogeneous_wedge, ofHomogeneous_zero, mul_zero]⟩

/-- Rectangular smooth matrices are inverse on the two image bundles. -/
def Equivalent (p q : SmoothProjectorRep E M) : Prop :=
  ∃ (u : Matrix (Fin q.size) (Fin p.size) (SmoothForm E M 0))
    (v : Matrix (Fin p.size) (Fin q.size) (SmoothForm E M 0)),
    wedge u p.mat = u ∧ wedge q.mat u = u ∧ wedge p.mat v = v ∧ wedge v q.mat = v ∧
      wedge u v = q.mat ∧ wedge v u = p.mat

section Character

variable [IsManifold 𝓘(ℝ, E) ∞ M]

def cch (p : SmoothProjectorRep E M) : EvenSmoothDeRham E M :=
  projectorTotalChernCharacter p.mat p.idem

theorem cch_directSum (p q : SmoothProjectorRep E M) : (p.directSum q).cch = p.cch + q.cch := by
  unfold cch directSum
  rw [projectorTotalChernCharacter_reindex _ (wedge_projector_blockDiagonal p.idem q.idem),
    projectorTotalChernCharacter_blockDiagonal]

theorem cch_tensor (p q : SmoothProjectorRep E M) : (p.tensor q).cch = p.cch * q.cch := by
  unfold cch tensor
  rw [projectorTotalChernCharacter_reindex _ (wedgeKronecker_projector p.idem q.idem),
    projectorTotalChernCharacter_kronecker]

theorem cch_equivalent {p q : SmoothProjectorRep E M} (h : p.Equivalent q) : p.cch = q.cch := by
  rcases h with ⟨u, v, hup, hqu, hpv, hvq, huv, hvu⟩
  exact projectorTotalChernCharacter_of_isomorphic_images p.idem q.idem u v hup hqu hpv hvq huv hvu

theorem cch_zero : (zero (E := E) (M := M)).cch = 0 := projectorTotalChernCharacter_zero _

theorem cch_trivialLine : (trivialLine (E := E) (M := M)).cch = 1 :=
  projectorTotalChernCharacter_trivialLine

end Character

local notation "Rep" => SmoothProjectorRep E M
local notation "P" => MvPolynomial (SmoothProjectorRep E M) ℤ

/-- These are the isomorphism, direct-sum, tensor and unit relations in the
standard smooth-idempotent presentation of the Grothendieck ring. -/
inductive GrothendieckRelation : P → Prop where
  | equiv (p q : Rep) (h : p.Equivalent q) : GrothendieckRelation (X p - X q)
  | sum (p q : Rep) : GrothendieckRelation (X (p.directSum q) - (X p + X q))
  | prod (p q : Rep) : GrothendieckRelation (X (p.tensor q) - X p * X q)
  | zero : GrothendieckRelation (X (zero (E := E) (M := M)))
  | one : GrothendieckRelation (X (trivialLine (E := E) (M := M)) - 1)

@[no_expose] def grothendieckIdeal : Ideal P := Ideal.span {w | GrothendieckRelation w}

/-- Every defining relation lies in the Grothendieck ideal. -/
theorem GrothendieckRelation.mem_ideal {w : P} (h : GrothendieckRelation w) :
    w ∈ grothendieckIdeal (E := E) (M := M) := by
  unfold grothendieckIdeal
  exact Ideal.subset_span h

/-- Grothendieck ring in the finite smooth idempotent model. -/
abbrev GrothendieckRing := P ⧸ grothendieckIdeal (E := E) (M := M)

/-- The positive class of a smooth idempotent in the Grothendieck ring. -/
def toGrothendieckClass (p : Rep) : GrothendieckRing (E := E) (M := M) :=
  Ideal.Quotient.mk _ (X p)


/-- A block sum represents the sum of the positive Grothendieck classes. -/
theorem toGrothendieckClass_directSum (p q : SmoothProjectorRep E M) :
    (p.directSum q).toGrothendieckClass = p.toGrothendieckClass + q.toGrothendieckClass := by
  apply sub_eq_zero.mp
  unfold toGrothendieckClass
  rw [← map_add, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
  exact (GrothendieckRelation.sum p q).mem_ideal

/-- A tensor of projectors represents the product of their positive
Grothendieck classes. -/
theorem toGrothendieckClass_tensor (p q : SmoothProjectorRep E M) :
    (p.tensor q).toGrothendieckClass = p.toGrothendieckClass * q.toGrothendieckClass := by
  apply sub_eq_zero.mp
  unfold toGrothendieckClass
  rw [← map_mul, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
  exact (GrothendieckRelation.prod p q).mem_ideal


/-- The zero projector represents the zero class. -/
theorem toGrothendieckClass_zero :
    (zero (E := E) (M := M)).toGrothendieckClass = 0 := by
  rw [toGrothendieckClass, Ideal.Quotient.eq_zero_iff_mem]
  exact (GrothendieckRelation.zero (E := E) (M := M)).mem_ideal

/-- The trivial line represents the unit class. -/
theorem toGrothendieckClass_trivialLine :
    (trivialLine (E := E) (M := M)).toGrothendieckClass = 1 := by
  apply sub_eq_zero.mp
  unfold toGrothendieckClass
  rw [← map_one (Ideal.Quotient.mk (grothendieckIdeal (E := E) (M := M))), ← map_sub,
    Ideal.Quotient.eq_zero_iff_mem]
  exact (GrothendieckRelation.one (E := E) (M := M)).mem_ideal

private def projectorDifferenceSubring : Subring (GrothendieckRing (E := E) (M := M)) where
  carrier := {z | ∃ p q : Rep, z = p.toGrothendieckClass - q.toGrothendieckClass}
  zero_mem' := ⟨zero, zero, (sub_self _).symm⟩
  one_mem' := ⟨trivialLine, zero, by rw [toGrothendieckClass_trivialLine, toGrothendieckClass_zero, sub_zero]⟩
  add_mem' := by
    rintro _ _ ⟨p, q, rfl⟩ ⟨r, s, rfl⟩
    refine ⟨p.directSum r, q.directSum s, ?_⟩
    rw [toGrothendieckClass_directSum, toGrothendieckClass_directSum]
    ring
  neg_mem' := by
    rintro _ ⟨p, q, rfl⟩
    exact ⟨q, p, neg_sub ..⟩
  mul_mem' := by
    rintro _ _ ⟨p, q, rfl⟩ ⟨r, s, rfl⟩
    refine ⟨(p.tensor r).directSum (q.tensor s), (p.tensor s).directSum (q.tensor r), ?_⟩
    simp only [toGrothendieckClass_directSum, toGrothendieckClass_tensor]
    ring

/-- Every virtual class in the ring presentation is a difference of
two genuine projector classes, not a new kind of projective object. -/
theorem exists_projector_difference (z : GrothendieckRing (E := E) (M := M)) :
    ∃ p q : Rep, z = p.toGrothendieckClass - q.toGrothendieckClass := by
  let S := projectorDifferenceSubring (E := E) (M := M)
  let mk := Ideal.Quotient.mk (grothendieckIdeal (E := E) (M := M))
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
  change mk w ∈ S
  induction w using MvPolynomial.induction_on with
  | C a =>
      rw [show C a = (a : P) from map_intCast C a, map_intCast]
      exact intCast_mem S a
  | add p q hp hq =>
      rw [map_add]
      exact S.add_mem hp hq
  | mul_X p q hp =>
      rw [map_mul]
      refine S.mul_mem hp ⟨q, zero, ?_⟩
      change q.toGrothendieckClass = q.toGrothendieckClass - zero.toGrothendieckClass
      rw [toGrothendieckClass_zero, sub_zero]

variable {A : Type*} [CommRing A]

/-- A function on finite representatives respects the class operations. -/
structure RespectsGrothendieck (f : Rep → A) : Prop where
  equiv : ∀ p q, p.Equivalent q → f p = f q
  sum : ∀ p q, f (p.directSum q) = f p + f q
  prod : ∀ p q, f (p.tensor q) = f p * f q
  zero : f (zero (E := E) (M := M)) = 0
  one : f (trivialLine (E := E) (M := M)) = 1

private theorem eval_eq_zero_of_relations (f : Rep → A) (hf : RespectsGrothendieck f)
    (w : P) (hw : w ∈ grothendieckIdeal (E := E) (M := M)) :
    eval₂Hom (Int.castRingHom A) f w = 0 := by
  have hk : grothendieckIdeal (E := E) (M := M) ≤ RingHom.ker (eval₂Hom (Int.castRingHom A) f) := by
    apply Ideal.span_le.mpr
    intro q hq
    apply RingHom.mem_ker.mpr
    change GrothendieckRelation q at hq
    cases hq with
    | equiv p q h => simp only [map_sub, eval₂Hom_X', hf.equiv p q h, sub_self]
    | sum p q => simp only [map_sub, map_add, eval₂Hom_X', hf.sum, sub_self]
    | prod p q => simp only [map_sub, map_mul, eval₂Hom_X', hf.prod, sub_self]
    | zero => simpa only [eval₂Hom_X'] using hf.zero
    | one => simp only [map_sub, map_one, eval₂Hom_X', hf.one, sub_self]
  exact hk hw

/-- The universal extension from representatives to the Grothendieck ring. -/
@[no_expose] def liftGrothendieck (f : Rep → A) (hf : RespectsGrothendieck f) :
    GrothendieckRing (E := E) (M := M) →+* A :=
  Ideal.Quotient.lift _ (eval₂Hom (Int.castRingHom A) f) (eval_eq_zero_of_relations f hf)

/-- The universal extension takes the prescribed value on each positive class. -/
theorem liftGrothendieck_class (f : Rep → A) (hf : RespectsGrothendieck f) (p : Rep) :
    liftGrothendieck f hf (toGrothendieckClass p) = f p := by
  rw [liftGrothendieck, toGrothendieckClass, Ideal.Quotient.lift_mk, eval₂Hom_X']

/-- Values on genuine projector classes determine a ring map from the
Grothendieck ring uniquely. -/
theorem grothendieck_hom_ext (f g : GrothendieckRing (E := E) (M := M) →+* A)
    (h : ∀ p : Rep, f (toGrothendieckClass p) = g (toGrothendieckClass p)) : f = g := by
  have hh : f.comp (Ideal.Quotient.mk _) = g.comp (Ideal.Quotient.mk (grothendieckIdeal (E := E) (M := M))) := by
    apply MvPolynomial.ringHom_ext'
    · exact Subsingleton.elim _ _
    · exact h
  apply RingHom.ext
  intro x
  obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective (I := grothendieckIdeal (E := E) (M := M)) x
  rw [← hw]
  exact congrArg (fun (hh : P →+* A) => hh w) hh

variable [IsManifold 𝓘(ℝ, E) ∞ M]

/-- The unital Chern character on the Grothendieck ring of the genuine
smooth projector presentations. -/
@[no_expose] def grothendieckChernCharacter :
    GrothendieckRing (E := E) (M := M) →+* EvenSmoothDeRham E M :=
  liftGrothendieck cch ⟨fun _ _ => cch_equivalent, cch_directSum, cch_tensor, cch_zero, cch_trivialLine⟩

/-- Its value on a genuine projector class is the total differential-form character. -/
theorem grothendieckChernCharacter_class (p : Rep) :
    grothendieckChernCharacter (toGrothendieckClass p) = p.cch :=
  liftGrothendieck_class _ _ _

end SmoothProjectorRep
end
end TruthMines.Core.AlgebraicGeometry.Hodge
