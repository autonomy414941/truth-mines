module

public import TruthMines.Results.JacobianDoubleGap.Scale

/-!
# Integral Taylor identities with a remainder of controlled degree
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianDoubleGap

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive

noncomputable section

variable {K : Type*} [Field K]

variable [CharZero K] {z w : RatY K}

/-- Expand to first order with a controlled quadratic remainder. -/
theorem Scale.linear (v : Scale K) (hz : v.ok 1 z) (hw : v.ok 1 w)
    (p : Polynomial K) :
    ∃ R, v.ok (p.natDegree-2) R ∧
      ev w p = ev z p + ev z p.derivative*(w-z) + (w-z)^2*R := by
  induction p using Polynomial.recOnHorner with
  | M0 =>
    refine ⟨0,v.zero _,?_⟩
    simp
  | MC p c _ _ ih =>
    obtain ⟨R,hr,he⟩ := ih
    refine ⟨R,by rw [add_comm p,Polynomial.natDegree_C_add];exact hr,?_⟩
    simp only [map_add,ev_C,Polynomial.derivative_C,map_zero]
    linear_combination he
  | MX p hp ih =>
    obtain ⟨R,hr,he⟩ := ih
    refine ⟨w*R+ev z p.derivative,?_,?_⟩
    · rw [Polynomial.natDegree_mul_X hp,Nat.cast_succ]
      exact v.add (v.grow (v.mul hw hr) (by omega)) (v.grow (v.d_eval hz p) (by omega))
    rw [map_mul,map_mul,ev_X,ev_X,Polynomial.derivative_mul,Polynomial.derivative_X,
      mul_one,map_add,map_mul,ev_X]
    linear_combination w*he

/-- The same expansion scaled by 2, retaining the quadratic term. -/
theorem Scale.quadratic (v : Scale K) (hz : v.ok 1 z) (hw : v.ok 1 w)
    (p : Polynomial K) :
    ∃ R, v.ok (p.natDegree-3) R ∧
      2*ev w p = 2*ev z p + 2*ev z p.derivative*(w-z) +
        ev z p.derivative.derivative*(w-z)^2 + (w-z)^3*R := by
  induction p using Polynomial.recOnHorner with
  | M0 =>
    refine ⟨0,v.zero _,?_⟩
    simp
  | MC p c _ _ ih =>
    obtain ⟨R,hr,he⟩ := ih
    refine ⟨R,by rw [add_comm p,Polynomial.natDegree_C_add];exact hr,?_⟩
    simp only [map_add,ev_C,Polynomial.derivative_C,map_zero]
    linear_combination he
  | MX p hp ih =>
    obtain ⟨R,hr,he⟩ := ih
    refine ⟨w*R+ev z p.derivative.derivative,?_,?_⟩
    · rw [Polynomial.natDegree_mul_X hp,Nat.cast_succ]
      exact v.add (v.grow (v.mul hw hr) (by omega)) (v.grow (v.dd_eval hz p) (by omega))
    simp only [Polynomial.derivative_mul,Polynomial.derivative_X,mul_one,map_add,map_mul,ev_X]
    linear_combination w*he

/-- Keep the cubic term to distinguish a genuine layer from the
cancellation forced by the first derivative quotient. -/
theorem Scale.third (v : Scale K) (hz : v.ok 1 z) (hw : v.ok 1 w)
    (p : Polynomial K) :
    ∃ R, v.ok (p.natDegree-4) R ∧
      6*ev w p = 6*ev z p + 6*ev z p.derivative*(w-z) +
        3*ev z p.derivative.derivative*(w-z)^2 +
        ev z p.derivative.derivative.derivative*(w-z)^3 + (w-z)^4*R := by
  induction p using Polynomial.recOnHorner with
  | M0 =>
    refine ⟨0,v.zero _,?_⟩
    simp
  | MC p c _ _ ih =>
    obtain ⟨R,hr,he⟩ := ih
    refine ⟨R,by rw [add_comm p,Polynomial.natDegree_C_add];exact hr,?_⟩
    simp only [map_add,ev_C,Polynomial.derivative_C,map_zero]
    linear_combination he
  | MX p hp ih =>
    obtain ⟨R,hr,he⟩ := ih
    refine ⟨w*R+ev z p.derivative.derivative.derivative,?_,?_⟩
    · rw [Polynomial.natDegree_mul_X hp,Nat.cast_succ]
      exact v.add (v.grow (v.mul hw hr) (by omega)) (v.grow (v.ddd_eval hz p) (by omega))
    simp only [Polynomial.derivative_mul,Polynomial.derivative_X,mul_one,map_add,map_mul,ev_X]
    linear_combination w*he

end
end TruthMines.JacobianDoubleGap
