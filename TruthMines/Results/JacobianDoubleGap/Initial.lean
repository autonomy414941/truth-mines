module

public import TruthMines.Results.JacobianDoubleGap.Align
public import TruthMines.Results.JacobianDoubleGap.Feedback

/-!
# The initial monomial at a last edge
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianDoubleGap

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive

noncomputable section

variable {K : Type*} [Field K]

variable {m : ℕ} {r s u v d D L a b k w o : ℤ}
variable {P Q F G Z H S R A B E : LaurentPolyY K} {I J : Polynomial K}
variable {t z i j l n e f : ℤ} {T Y U V : LaurentPolyY K} {x y : RatY K}

/-- The slope x has a presentation F/T with a shared denominator vertex.
The coordinate i gives the shared monomial before taking the m-th power. -/
structure AtPole (m : ℕ) (r s u v d D L i a b l : ℤ) (I J : Polynomial K)
    (P Q T F : LaurentPolyY K) (x : RatY K) : Prop extends Terminal m r s u v d D L where
  vi : r*i+s=d
  vi' : u*i+v=D
  hp : Bound r s (m*d) P
  hp' : Bound u v (m*D) P
  hq : Bound r s (2*(m*d)+d) Q
  fp : ∃ c t, c≠0 ∧ t≠0 ∧
    face r s (m*d) P=Polynomial.C c*Polynomial.X^m+Polynomial.C t
  jac : ∃ c, laurentBracket P Q=C c
  pt : Pivot r s u v a b l T
  defx : inc T*x=inc F
  hx : Dual T r s u v d D 1 x
  hi : I.natDegree=m+1
  hj : J.natDegree≤2*m+1
  hg : (extra I J).natDegree ≤ m-2
  ha : Small u v (-D) (residual I (inc P) x)
  fit : Small u v 0 (highForm I J (inc P) (inc Q) x)

variable [CharZero K]

theorem AtPole.degree (h : AtPole m r s u v d D L i a b l I J P Q T F x) :
    I.derivative.natDegree=m := by rw [Polynomial.natDegree_derivative,h.hi];omega

theorem AtPole.basic (h : AtPole m r s u v d D L i a b l I J P Q T F x) :
    ∃ Z c, Bound r s d Z ∧ Bound u v D Z ∧ face r s d Z=Polynomial.C c*Polynomial.X ∧
      Cap r s (d+a) l (F-Z*T) := by
  let M := monom i 1 (1:K)
  have hw : r*i+s*(↑(1:ℕ):ℤ)=d := by simpa using h.vi
  have ho : u*i+v*(↑(1:ℕ):ℤ)=D := by simpa using h.vi'
  have ht : Pivot r s u v d D 1 M :=
    ⟨(bound_monom _ _ _ _ _).weaken hw.le,(bound_monom _ _ _ _ _).weaken ho.le,
      (i,1),by simp [M,Finsupp.mem_support_iff,coeff_monom],hw,ho,by simp⟩
  have hf : Bound u v (D+b) F :=
    (h.hx.prev.clear h.hu.ne' (h.pt.back h.hu.ne') h.defx).weaken (by omega)
  obtain ⟨c,hc⟩ := (ht.mul h.pt h.hr h.hs).remove h.hr h.hs hf
  refine ⟨C c*M,c,ht.lim.scale _,ht.prev.scale _,?_,?_⟩
  · rw [ht.lim.face_scale,show face r s d M=Polynomial.X by
      rw [← hw,face_monom,map_one,one_mul,pow_one]]
  rw [mul_assoc]
  rwa [show (1:ℤ)+l-1=l by omega] at hc

theorem AtPole.start (h : AtPole m r s u v d D L i a b l I J P Q T F x) :
    ∃ Z, Bound r s d Z ∧ Bound u v D Z ∧
      (∃ c, c≠0 ∧ face r s d Z=Polynomial.C c*Polynomial.X) ∧
      (∃ t, t≠0 ∧ face r s (m*d) (diff I P Z)=Polynomial.C t) ∧
      Cap r s (d+a) l (F-Z*T) := by
  obtain ⟨Z,c,hz,hz',fz,hn⟩ := h.basic
  have hh : inc T*(x-inc Z)=inc (F-Z*T) := by
    rw [mul_sub,h.defx,map_sub,map_mul,mul_comm (inc T)]
  have hd := h.initial_band h.pt h.hx hz hz' hh hn h.hp h.degree h.ha
  have hm : m≠0 := by have := h.hm;omega
  obtain ⟨p,t,hp,ht,fp⟩ := h.fp
  have hx : (face r s (m*d) (diff I P Z)).coeff m = 0 := by
    by_contra h'
    obtain ⟨q,hq,hw⟩ := point_of_face_coeff h'
    have ho : u*q+v*m=m*D := by
      apply mul_left_cancel₀ h.hr.ne'
      linear_combination u*hw-(m:ℤ)*h.slope
    exact h' (by rw [coeff_face h.hr.ne' hw];exact hd.vanish (by omega) (by omega) (by omega))
  have he : face r s (m*d) (diff I P Z) =
      Polynomial.C p*Polynomial.X^m+Polynomial.C t -
      Polynomial.C (I.derivative.coeff m*c^m)*Polynomial.X^m := by
    rw [diff,face_sub,fp,subAt_val _ h.degree.le,val_top hz h.hd,fz,mul_pow,
      ← map_pow,← mul_assoc,← map_mul]
  rw [he,Polynomial.coeff_sub,Polynomial.coeff_add,Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_C_mul_X_pow,Polynomial.coeff_C] at hx
  simp only [hm,↓reduceIte,add_zero,sub_eq_zero] at hx
  refine ⟨Z,hz,hz',⟨c,?_,fz⟩,⟨t,ht,?_⟩,hn⟩
  · intro hc
    rw [hc,zero_pow hm,mul_zero] at hx
    exact hp hx
  rw [he,hx]
  ring

end
end TruthMines.JacobianDoubleGap
