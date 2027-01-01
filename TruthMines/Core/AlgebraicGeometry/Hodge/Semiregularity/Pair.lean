module

public import TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.Grading
public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.NormNum

/-!
# Curved differential graded pairs

Bandiera, Lepri and Manetti, *L∞ liftings of semiregularity maps via
Chern–Simons classes*, Definitions 2.1–2.2. The grading is a direct
sum indexed by ℤ. The subspace I is a Lie ideal. No associative ideal
condition is imposed on it.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity

open DirectSum

/-- For homogeneous x of degree n, this is the graded commutator
of x with an arbitrary (possibly inhomogeneous) y. -/
def bracket {R : Type*} [Ring R] (s : R →+* R) (n : ℤ) (x y : R) :=
  x * y - (if Even n then y else s y) * x

/-- A curved differential graded algebra. The sign in the Leibniz rule
comes from the grading. -/
structure CurvedAlgebra (K R : Type*) [Field K] [Ring R] [Algebra K R] where
  degree : ℤ → Submodule K R
  grading : GradedAlgebra degree
  D : R →ₗ[K] R
  F : R
  leibniz : ∀ x y, D (x * y) = D x * y + gradedSign degree x * D y
  square : ∀ x, D (D x) = F * x - x * F
  curvature_closed : D F = 0
  raises : ∀ n, ∀ x ∈ degree n, D x ∈ degree (n+1)
  curvature : F ∈ degree 2

attribute [instance] CurvedAlgebra.grading

/-- A curved DG-pair, in which the graded Lie ideal contains the curvature. -/
structure Pair (K R : Type*) [Field K] [Ring R] [Algebra K R] extends CurvedAlgebra K R where
  I : Submodule K R
  homogeneous : ∀ n, ∀ x ∈ I, GradedAlgebra.proj degree n x ∈ I
  stable : ∀ x ∈ I, D x ∈ I
  lie : ∀ n, ∀ x ∈ degree n, ∀ y ∈ I, bracket (gradedSign degree).toRingHom n x y ∈ I
  contains : F ∈ I

namespace CurvedAlgebra

variable {K R : Type*} [Field K] [Ring R] [Algebra K R] (P : CurvedAlgebra K R)

/-- Parity on the underlying graded algebra. -/
abbrev s : R →ₐ[K] R := gradedSign P.degree

theorem parity (n : ℤ) (x : R) (hx : x ∈ P.degree n) :
    P.s x = if Even n then x else -x := gradedSign_apply P.degree hx

theorem sign_one {x : R} (hx : x ∈ P.degree 1) : P.s x = -x := by
  simpa using P.parity 1 x hx

theorem sign_two {x : R} (hx : x ∈ P.degree 2) : P.s x = x := by
  simpa using P.parity 2 x hx

theorem curved : IsCurved P.s.toRingHom P.D.toAddMonoidHom P.F where
  involutive := gradedSign_involutive P.degree
  odd := gradedSign_odd P.degree P.D P.raises
  leibniz := P.leibniz
  square := P.square
  even := P.sign_two P.curvature
  bianchi := P.curvature_closed

theorem diff_mul (x y : R) : P.D (x*y) = P.D x * y + P.s x * P.D y :=
  P.curved.leibniz _ _

theorem diff_square (x : R) : P.D (P.D x) = P.F * x - x * P.F :=
  P.curved.square _

theorem diff_proj (x : R) (i : ℤ) :
    P.D (GradedAlgebra.proj P.degree i x) = GradedAlgebra.proj P.degree (i+1) (P.D x) := by
  induction x using DirectSum.Decomposition.inductionOn P.degree with
  | zero => simp
  | @homogeneous j x =>
    by_cases h : j = i
    · subst j
      rw [GradedAlgebra.proj_apply, decompose_of_mem_same _ x.property,
        GradedAlgebra.proj_apply, decompose_of_mem_same _ (P.raises _ _ x.property)]
    · rw [GradedAlgebra.proj_apply, decompose_of_mem_ne _ x.property h,
        GradedAlgebra.proj_apply, decompose_of_mem_ne _ (P.raises _ _ x.property)
          (fun e => h (add_right_cancel e)), map_zero]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

theorem sign_mem_of_homogeneous {I : Submodule K R}
    (hi : ∀ i, ∀ x ∈ I, GradedAlgebra.proj P.degree i x ∈ I) {z : R} (hz : z ∈ I) : P.s z ∈ I := by
  classical
  rw [← sum_support_decompose P.degree z, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  have h : (decompose P.degree z i : R) ∈ I := hi i z hz
  rw [P.parity i _ (decompose P.degree z i).property]
  split
  · exact h
  · exact I.neg_mem h

end CurvedAlgebra

namespace Pair

variable {K R : Type*} [Field K] [Ring R] [Algebra K R] (P : Pair K R)

/-- The span of graded commutators. -/
def commutators : Submodule K R :=
  Submodule.span K {z | ∃ n, ∃ x ∈ P.degree n, ∃ y, z = bracket P.s.toRingHom n x y}

/-- The subspace divided out in the target of the k-th semiregularity map. -/
def truncation (k : ℕ) : Submodule K R :=
  P.commutators ⊔ P.I ^ (k+1) * ⊤

theorem curve_power (k : ℕ) : P.F ^ k ∈ P.degree (2*(k : ℤ)) := by
  simpa only [nsmul_eq_mul, mul_comm] using SetLike.pow_mem_graded k P.curvature

theorem diff_curve_power (k : ℕ) : P.D (P.F ^ k) = 0 := by
  have h : P.D P.F = 0 := P.curved.bianchi
  induction k with
  | zero =>
    rw [pow_zero]
    have e := P.diff_mul 1 1
    simp only [mul_one, map_one, one_mul] at e
    exact (add_left_cancel (e.symm.trans (add_zero _).symm))
  | succ k ih => rw [pow_succ, P.diff_mul, h, ih, zero_mul, mul_zero, add_zero]

theorem diff_curve_mul (k : ℕ) (z : R) :
    P.D (P.F ^ k * z) = P.F ^ k * P.D z := by
  rw [P.diff_mul, P.diff_curve_power, zero_mul, zero_add, map_pow,
    P.sign_two P.curvature]

theorem curve_mul_mem {z : R} (hz : z ∈ P.I) (k : ℕ) :
    P.F ^ k * z ∈ P.truncation k := by
  have h := Submodule.mul_mem_mul (P.I.pow_mem_pow P.contains k) hz
  rw [← pow_succ] at h
  have h' := Submodule.mul_mem_mul h (show (1 : R) ∈ (⊤ : Submodule K R) from Submodule.mem_top)
  rw [mul_one] at h'
  exact Submodule.mem_sup_right h'

end Pair
end TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity
