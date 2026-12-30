module

public import TruthMines.Results.JacobianConsecutive.Normal
public import TruthMines.Results.JacobianConsecutive.Orbit
public import TruthMines.Results.JacobianConsecutive.Transfer


/-!
# The full-index terminal calculation
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianConsecutive

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn

noncomputable section

variable {K : Type*} [Field K]

variable {m : ℕ} {r s u v d D L k : ℤ} {P Q Z : LaurentPolyY K} {a : ℕ → K}

variable {I : ℤ} {x y b t : K} {H : LaurentPolyY K}

private theorem start_jet (h : Pole m r s u v d D L I a P Q)
    (hb : b ≠ 0) (ht : t ≠ 0)
    (fp : face r s (m*d) P = Polynomial.C x * Polynomial.X^m + Polynomial.C t)
    (fq : face r s ((m+1)*d) Q = Polynomial.C y * Polynomial.X^(m+1) +
      Polynomial.C (t*b) * Polynomial.X)
    (hx : x=grad a m * b^m) (hy : y-x*b+a (m+1)*b^(m+1)=0) :
    Jet m r s u v d D L 1 a P Q (monom I 1 b) := by
  have hz : Bound r s d (monom I 1 b) :=
    (bound_monom _ _ _ _ _).weaken (by rw [Nat.cast_one,mul_one,h.hi])
  have hz' : Bound u v D (monom I 1 b) :=
    (bound_monom _ _ _ _ _).weaken (by rw [Nat.cast_one,mul_one,h.hi'])
  have fz : face r s d (monom I 1 b) = Polynomial.C b * Polynomial.X := by
    simpa only [Nat.cast_one,mul_one,h.hi,pow_one] using face_monom r s I 1 b
  apply h.start hz hz' ⟨b,hb,fz⟩
  · refine ⟨t,ht,?_⟩
    rw [err,face_sub,fp,val_top hz h.hd,fz,hx,map_mul,map_pow,mul_pow]
    ring
  have bs : Bound r s ((m+1)*d) (work m a P Q (monom I 1 b)) :=
    (h.hq.sub ((h.hp.mul hz).weaken (by linarith))).add
      ((val_bound hz h.hd.le (m+1) a).weaken (by push_cast; linarith))
  apply bs.drop h.hr.ne'
  have hh := h.hp.face_mul hz
  rw [show (m:ℤ)*d+d=(m+1)*d by ring] at hh
  have hv := val_top hz h.hd (m+1) a
  rw [Nat.cast_succ] at hv
  have hy' := congrArg (Polynomial.C : K →+* Polynomial K) hy
  rw [map_add,map_sub,map_mul,map_mul,map_pow,map_zero] at hy'
  rw [work,face_add,face_sub,hh,hv,fz,fp,fq,map_mul,mul_pow]
  linear_combination Polynomial.X^(m+1) * hy'

variable [CharZero K]

theorem Window.close (h : Window m r s u v d D L)
    (hi : r*I+s=d) (hi' : u*I+v=D)
    (hp : Bound r s (m*d) P) (hp' : Bound u v (m*D) P)
    (hq : Bound r s ((m+1)*d) Q) (hq' : Bound u v ((m+1)*D) Q)
    (hg : Int.gcd r s = 1) (hr : r = m)
    (dp : (face r s (m*d) P).natDegree = m)
    (dq : (face r s ((m+1)*d) Q).natDegree = m+1)
    (hj : ∃ c : K, c ≠ 0 ∧ laurentBracket P Q = C c)
    (ho : Fitted m u v D a P Q) (hl : Low m 1 u v D (defect P Q H)) :
    Tight m u v D (defect P Q H) ∧ Bound r s 0 (work m a P Q H) := by
  subst r
  have hm := h.hm
  let x := P.coeff (m*I,m)
  let y := Q.coeff ((m+1)*I,m+1)
  have wi : (m:ℤ)*(m*I)+s*m=m*d := by linear_combination (m:ℤ)*hi
  have wj : (m:ℤ)*((m+1)*I)+s*(↑(m+1:ℕ))=(m+1)*d := by
    push_cast; linear_combination ((m:ℤ)+1)*hi
  have hx : x ≠ 0 := by
    have hn : face m s (m*d) P ≠ 0 := by
      intro hz; rw [hz,Polynomial.natDegree_zero] at dp; omega
    have he := Polynomial.leadingCoeff_ne_zero.mpr hn
    rw [← Polynomial.coeff_natDegree,dp,coeff_face h.hr.ne' wi] at he
    exact he
  have hy : y ≠ 0 := by
    have hn : face m s ((m+1)*d) Q ≠ 0 := by
      intro hz; rw [hz,Polynomial.natDegree_zero] at dq; omega
    have he := Polynomial.leadingCoeff_ne_zero.mpr hn
    rw [← Polynomial.coeff_natDegree,dq,coeff_face h.hr.ne' wj] at he
    exact he
  obtain ⟨b,hb,be,gn,eq⟩ := normalize (by omega) h.hr h.hu h.hs h.hd h.hD hi hi'
    hp hp' hq hq' hx hy rfl rfl ho
  have ha : a (m+1) ≠ 0 := by
    intro hn; rw [grad,hn,mul_zero,zero_mul] at gn; exact hx gn
  have fp := terminal_shape h.hm (j:=0) (by decide) hg dp wi
  have fq := terminal_shape h.hm (j:=1) le_rfl hg dq wj
  rw [pow_zero,mul_one] at fp
  rw [pow_one] at fq
  obtain ⟨c,hc,hJ⟩ := hj
  have top := hp.face_bracket hq
  rw [show (m:ℤ)*d+(m+1)*d-(↑m+s) = 0 by linarith [h.terminal],
    hJ,face_C,fp,fq] at top
  obtain ⟨ht,hf⟩ := terminal_constants h.hm h.hd h.hr hc hx be top
  have hdeg : ((face m s (m*d-s) (pderivY P)).natDegree:ℤ) = m-1 := by
    rw [face_dy hp,Polynomial.natDegree_derivative,dp,Nat.cast_sub (by omega),Nat.cast_one]
  have hpol : Pole m m s u v d D L I a P Q :=
    ⟨h,hi,hi',hp,hp',hq,hq',hdeg,ho,ha,c,hJ⟩
  rw [hf] at fq
  exact hpol.bound_work (start_jet hpol hb ht fp fq gn eq) hl

end
end TruthMines.JacobianConsecutive
