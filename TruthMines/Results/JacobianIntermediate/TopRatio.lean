module

public import TruthMines.Results.JacobianIntermediate.Arrival

/-!
# The leading-degree identity at a face of nonnegative Jacobian excess
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianIntermediate

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive
open JacobianDoubleGap (Sharp sharp_exact sharp_one)

noncomputable section

variable {K : Type*} [Field K]

variable {r s u v d j l a e i M N : ℤ} {k m n b : ℕ}
variable {P Q F G E R W T Y : LaurentPolyY K} {z c : K}

open Polynomial

private theorem degrees [CharZero K] {A B : K[X]} (ha : A≠0) (hb : B≠0)
    (hn : 0<A.natDegree) (he : 0<e)
    (h : Polynomial.C (d:K)*A*derivative B-Polynomial.C (e:K)*derivative A*B=
      Polynomial.C c) :
    d*B.natDegree=e*A.natDegree ∨ A.natDegree=1 ∧ B.natDegree=0 := by
  by_cases hx : B.natDegree=0
  · right
    have hc : Polynomial.C (e:K)≠0 := C_ne_zero.mpr (by exact_mod_cast he.ne')
    have hd : derivative A≠0 := fun h => hn.ne' (derivative_eq_zero.mp h)
    rw [derivative_eq_zero.mpr hx,mul_zero,zero_sub] at h
    have ht := congrArg natDegree h
    rw [natDegree_C,natDegree_neg,natDegree_mul (mul_ne_zero hc hd) hb,
      natDegree_mul hc hd,natDegree_C,natDegree_derivative] at ht
    omega
  left
  have h₁ : A.natDegree+(derivative B).natDegree=(derivative A).natDegree+B.natDegree := by
    rw [natDegree_derivative,natDegree_derivative]
    omega
  have hc := congrArg (fun p : K[X] => p.coeff (A.natDegree+(derivative B).natDegree)) h
  rw [Polynomial.coeff_sub,Polynomial.coeff_C,ite_eq_right (by omega),mul_assoc,Polynomial.coeff_C_mul,
    coeff_mul_degree_add_degree,h₁,mul_assoc (Polynomial.C (e:K)),Polynomial.coeff_C_mul,
    coeff_mul_degree_add_degree,leadingCoeff_derivative,leadingCoeff_derivative] at hc
  have h₂ := mul_ne_zero (leadingCoeff_ne_zero.mpr ha) (leadingCoeff_ne_zero.mpr hb)
  have h₃ : (d:K)*B.natDegree=(e:K)*A.natDegree := by
    apply mul_right_cancel₀ h₂
    linear_combination hc
  exact_mod_cast h₃

theorem top_ratio [CharZero K] (hj : Pair 2 3 P Q)
    (hp : Sharp r s d P) (hq : Sharp r s e Q)
    (hn : 0 < (face r s d P).natDegree) (he : 0<e) :
    d*(face r s e Q).natDegree=e*(face r s d P).natDegree ∨
    (face r s d P).natDegree=1 ∧ (face r s e Q).natDegree=0 := by
  have ht : r+s ≤ d+e := by
    obtain ⟨p,hp',q,hq',h₁,h₂⟩ := hj.origin
    have h₂' : (p.2:ℤ)+q.2=1 := by exact_mod_cast h₂
    have h₃ := add_le_add (hp.lim _ hp') (hq.lim _ hq')
    unfold weight at h₃
    linarith only [h₃,congrArg (r*·) h₁,congrArg (s*·) h₂']
  have hw := hp.lim.face_bracket hq.lim
  obtain ⟨a,_,h⟩ := hj.unit
  rw [h] at hw
  rcases ht.eq_or_lt with h₀|h₀
  · rw [sub_eq_zero.mpr h₀.symm,face_C,← map_mul] at hw
    exact degrees hp.top hq.top hn he hw.symm
  rw [(bound_C r s a).face_zero (by omega),mul_zero] at hw
  exact degrees (c:=0) hp.top hq.top hn he (by rw [map_zero];exact hw.symm)

end
end TruthMines.JacobianIntermediate
