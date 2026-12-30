module

public import TruthMines.Results.JacobianDoubleGap.Last
public import TruthMines.Results.JacobianDoubleGap.Orders
public import TruthMines.Results.JacobianConsecutive.Orbit

/-!
# Leading shape and denominator at the positive stop
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianDoubleGap

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive

noncomputable section

variable {K : Type*} [Field K]

variable {m b k n : ℕ} {r s u v d D i w j : ℤ}
variable {P Q H V F G R T Y Z : LaurentPolyY K}
variable {B I J : Polynomial K} {z : K} {x y : RatY K}

variable [CharZero K]

/-- With the full horizontal index the face has at most two terms.
Both are present since the bracket of the two leading faces is constant. -/
theorem Terminal.shape {L : ℤ} (h : Terminal m r s u v d D L) (hr : r=m)
    (hg : r.gcd s=1) (hi : r*i+s=d)
    (hp : Bound r s (m*d) P) (hq : Bound r s (2*(m*d)+d) Q)
    (dp : (face r s (m*d) P).natDegree=m) (hj : Pair m (2*m+1) P Q) :
    ∃ c t, c≠0 ∧ t≠0 ∧ face r s (m*d) P=Polynomial.C c*Polynomial.X^m+Polynomial.C t := by
  subst r
  have hm := h.hm
  have wi : (m:ℤ)*(m*i)+s*m=m*d := by linear_combination (m:ℤ)*hi
  have hx : P.coeff (m*i,m)≠0 := by
    have hn : face m s (m*d) P ≠ 0 := by
      intro hz;rw [hz,Polynomial.natDegree_zero] at dp;omega
    have he := Polynomial.leadingCoeff_ne_zero.mpr hn
    rw [← Polynomial.coeff_natDegree,dp,coeff_face h.hr.ne' wi] at he
    exact he
  have fp := terminal_shape (by omega : 2≤m) (j:=0) (by decide) hg dp wi
  rw [pow_zero,mul_one] at fp
  refine ⟨_,_,hx,?_,fp⟩
  intro hz
  obtain ⟨c,hc,he⟩ := hj.unit
  have top := hp.face_bracket hq
  rw [show (m:ℤ)*d+(2*(m*d)+d)-(m+s)=0 by linarith [h.sum],
    he,face_C,fp,hz,map_zero,add_zero] at top
  have hh := congrArg (Polynomial.eval (0:K)) top
  have hn : m≠0 := by omega
  have hn' : m-1≠0 := by omega
  simp only [Polynomial.derivative_C_mul,Polynomial.derivative_pow,Polynomial.eval_mul,
    Polynomial.eval_sub,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,
    Nat.add_zero,Int.cast_natCast,zero_pow hn,zero_pow hn',mul_zero,zero_mul,sub_zero] at hh
  exact mul_ne_zero (by exact_mod_cast hn : (m:K)≠0) hc hh

theorem Terminal.denominator {L : ℤ} (h : Terminal m r s u v d D L)
    (hp : Bound r s (m*d) P) (hp' : Bound u v (m*D) P)
    (dp : (face r s (m*d) P).natDegree=m) :
    Pivot r s u v (m*d-s) (m*D-v) (m-1) (pderivY P) := by
  have hm := h.hm
  apply Pivot.of_degree h.hr (dy_limit hp) (dy_limit hp')
  · rw [face_dy hp,Polynomial.derivative_ne_zero,dp];omega
  · rw [face_dy hp,Polynomial.natDegree_derivative,dp];omega
  linear_combination (m:ℤ)*h.slope

end
end TruthMines.JacobianDoubleGap
