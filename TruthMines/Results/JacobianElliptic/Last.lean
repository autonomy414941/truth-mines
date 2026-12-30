module

public import TruthMines.Results.JacobianElliptic.Jets

/-!
# The last derivative is nonzero and its predecessor has just one root
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianElliptic

open JacobianConjecture JacobianIntermediate TruthMines.Core.Algebra.PlanarJacobian

noncomputable section

variable {K : Type*} [Field K]

variable {P Q F G E H Z T : MvPolynomial (Fin 2) K}
variable {r s d j w i l u v : ℤ} {z c : K} {A B : Polynomial K}
variable {f : MvPolynomial (Fin 2) K →+* LaurentPolyY K}
variable {m n g : ℕ} {a b x y t : Plane K}
variable {D : Contact P Q} {L : Pole P Q}

open Polynomial

variable [CharZero K]

theorem iterated_degree (A : Polynomial K) (n : ℕ) :
    (derivative^[n] A).natDegree=A.natDegree-n := by
  induction n with
  | zero => rw [Function.iterate_zero_apply,Nat.sub_zero]
  | succ n ih =>
    rw [Function.iterate_succ_apply',natDegree_derivative,ih]
    omega

theorem last_derivative (ha : 0<A.natDegree) (z : K) :
    (derivative^[A.natDegree] A).eval z≠0 := by
  have h : (derivative^[A.natDegree] A)≠0 := by
    rw [← Nat.sub_add_cancel ha,Function.iterate_succ_apply']
    intro e
    have h₁ := derivative_eq_zero.mp e
    rw [iterated_degree] at h₁
    omega
  obtain ⟨a,he⟩ := natDegree_eq_zero.mp
    (show (derivative^[A.natDegree] A).natDegree=0 by rw [iterated_degree,Nat.sub_self])
  rw [← he,eval_C]
  exact C_ne_zero.mp (he.trans_ne h)

omit [CharZero K] in
theorem linear_zero (ha : A.natDegree=1) (h : A.eval 0=0) (hz : A.eval z=0) : z=0 := by
  have hn : A≠0 := by intro e;rw [e,natDegree_zero] at ha;contradiction
  have hd : A.degree=1 := by rw [degree_eq_natDegree hn,ha,Nat.cast_one]
  have he := eq_X_add_C_of_degree_eq_one hd
  rw [coeff_zero_eq_eval_zero,h,map_zero,add_zero] at he
  rw [he,eval_mul,eval_C,eval_X] at hz
  exact (mul_eq_zero.mp hz).resolve_left (leadingCoeff_ne_zero.mpr hn)

theorem Contact.last_dvd [IsAlgClosed K] (D : Contact P Q)
    (f : Model P (baseAt P A) (baseAt P B) x y (inc T)) (hz : (D.init P).IsRoot z) :
    D.index T z ∣ (((D.init P).natDegree:ℤ)-1)*D.wt P := by
  obtain ⟨L,p⟩ := D.follow hz
  exact D.jet_dvd p f _ (last_derivative D.varying z)

end
end TruthMines.JacobianElliptic
