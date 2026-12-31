module

public import TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.Pair
public import TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.Transgression
import Mathlib.Tactic.NoncommRing

/-!
# Changing the connection

Perturb a curved derivation by the graded commutator with a
one-form. Integrability modulo a differential ideal is required only
when passing to a pair. In particular we can first take the image of
a parallel projector and then test integrability on that image.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.CurvedAlgebra

variable {K R : Type*} [Field K] [Ring R] [Algebra K R] (A : CurvedAlgebra K R)

/-- A homogeneous two-sided differential ideal. -/
structure DifferentialIdeal where
  sub : Submodule K R
  homogeneous : ∀ i, ∀ x ∈ sub, GradedAlgebra.proj A.degree i x ∈ sub
  stable : ∀ x ∈ sub, A.D x ∈ sub
  left : ∀ a, ∀ x ∈ sub, a * x ∈ sub
  right : ∀ a, ∀ x ∈ sub, x * a ∈ sub

variable {A}

theorem DifferentialIdeal.sign (I : A.DifferentialIdeal) {x : R} (hx : x ∈ I.sub) :
    A.s x ∈ I.sub := A.sign_mem_of_homogeneous I.homogeneous hx

/-- A two-sided ideal containing the curvature is in particular
a Lie ideal containing the curvature. -/
def DifferentialIdeal.toPair (I : A.DifferentialIdeal) (h : A.F ∈ I.sub) : Pair K R where
  toCurvedAlgebra := A
  I := I.sub
  homogeneous := I.homogeneous
  stable := I.stable
  lie n x _ y hy := by
    apply I.sub.sub_mem (I.left x y hy)
    apply I.right
    split
    · exact hy
    · exact I.sign hy
  contains := h

variable (A)

/-- The covariant derivative on endomorphisms. -/
def covariant (a : R) : R →ₗ[K] R :=
  A.D + LinearMap.mulLeft K a - (LinearMap.mulRight K a).comp A.s.toLinearMap

theorem covariant_apply (a x : R) :
    A.covariant a x = A.D x + a * x - A.s x * a := rfl

/-- Connection change by an arbitrary degree-one element. -/
def connect {a : R} (ha : a ∈ A.degree 1) : CurvedAlgebra K R where
  degree := A.degree
  grading := A.grading
  D := A.covariant a
  F := twist A.D.toAddMonoidHom A.F a
  leibniz x y := by
    change A.covariant a (x * y) = A.covariant a x * y + A.s x * A.covariant a y
    simp only [covariant_apply, A.diff_mul, map_mul]
    noncomm_ring
  square x := by
    have h : A.D (A.s x) = -A.s (A.D x) := A.curved.odd x
    have h' : A.s (A.s x) = x := A.curved.involutive x
    simp only [covariant_apply, twist, map_add, map_sub, A.diff_mul, A.diff_square, h, h',
      LinearMap.toAddMonoidHom_coe, map_mul, A.sign_one ha]
    noncomm_ring
  curvature_closed := by
    rw [covariant_apply]
    have h : A.s.toRingHom a = -a := A.sign_one ha
    exact (show A.D (twist A.D.toAddMonoidHom A.F a) + a * twist A.D.toAddMonoidHom A.F a -
        A.s (twist A.D.toAddMonoidHom A.F a) * a = 0 from by
      have h₁ := A.curved.twist_bianchi h
      have h₂ := A.curved.twist_even h
      change A.D _ = _ at h₁
      change A.s _ = _ at h₂
      rw [h₁, h₂, sub_add_cancel, sub_self])
  raises n x hx := by
    rw [covariant_apply]
    have hs : A.s x ∈ A.degree n := by
      rw [A.parity n _ hx]
      split
      · exact hx
      · exact (A.degree n).neg_mem hx
    refine (A.degree _).sub_mem ((A.degree _).add_mem (A.raises n _ hx) ?_)
      (SetLike.mul_mem_graded hs ha)
    rw [add_comm]
    exact SetLike.mul_mem_graded ha hx
  curvature := (A.degree 2).add_mem ((A.degree 2).add_mem A.curvature
    (A.raises _ _ ha)) (SetLike.mul_mem_graded ha ha)

variable {A}

/-- Connection change preserves every two-sided differential ideal. -/
def DifferentialIdeal.connect (I : A.DifferentialIdeal) {a : R} (ha : a ∈ A.degree 1) :
    (A.connect ha).DifferentialIdeal where
  sub := I.sub
  homogeneous := I.homogeneous
  stable x hx := I.sub.sub_mem (I.sub.add_mem (I.stable x hx) (I.left a x hx))
    (I.right a _ (I.sign hx))
  left := I.left
  right := I.right

end TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.CurvedAlgebra
