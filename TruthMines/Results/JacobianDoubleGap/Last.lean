module

public import TruthMines.Results.JacobianDoubleGap.Strict

/-!
# The positive stop has height one and full horizontal index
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

private theorem endpoint (h : Entry m b u v D i P Q)
    (w : Edge r s d b m (2*m+1) P Q) (he : r*i+s*b=d) (hd : 0<d)
    (ht : ((m:ℤ)+↑(2*m+1:ℕ))*d=r+s) :
    b=1 ∧ r ∣ (m:ℤ)*d := by
  have ht' : (3*m+1)*d=r+s := by push_cast at ht;linarith
  have h₁ : r*((b:ℤ)-i)=((3*m+1)*b-1)*d := by linear_combination -he-(b:ℤ)*ht'
  have hb : (1:ℤ)≤b := by have := h.pos;omega
  have hm : (3:ℤ)≤m := by exact_mod_cast h.hm
  have h₂ : ((b:ℤ)+2)*(m-1)<2*((3*m+1)*b-1) := by
    linarith [mul_le_mul_of_nonneg_right hb (Int.natCast_nonneg m)]
  have h₃ : ((b:ℤ)+2)*d<r := by
    apply lt_of_mul_lt_mul_right _ (show (0:ℤ)≤m-1 by omega)
    linarith [mul_lt_mul_of_pos_right h₂ hd,mul_le_mul_of_nonneg_left h.budget w.hr.le]
  rcases w.limit.2 ht with hc|hc
  · refine ⟨?_,hc⟩
    obtain ⟨x,hx⟩ := hc
    have hy : r ∣ ((b:ℤ)-1)*d := by
      refine ⟨(b:ℤ)-i-3*b*x,?_⟩
      linear_combination -h₁-3*(b:ℤ)*hx
    by_contra hn
    have hz := Int.le_of_dvd (mul_pos (show (0:ℤ)<b-1 by omega) hd) hy
    linarith
  push_cast at hc
  obtain ⟨x,hx⟩ := hc
  have hy : r ∣ ((b:ℤ)+2)*d := by
    refine ⟨3*b*x-2*((b:ℤ)-i),?_⟩
    linear_combination 2*h₁+3*(b:ℤ)*hx
  exact (h₃.not_ge (Int.le_of_dvd (mul_pos (by omega) hd) hy)).elim

theorem Entry.last (h : Entry m b u v D i P Q)
    (w : Edge r s d b m (2*m+1) P Q) (hs : u*s<v*r)
    (he : r*i+s*b=d) (hd : 0<d) (ht : ((m:ℤ)+↑(2*m+1:ℕ))*d=r+s) :
    b=1 ∧ r=m ∧ Terminal m r s u v d D (u*d) := by
  obtain ⟨hb,l,hl⟩ := endpoint h w he hd ht
  subst b
  rw [Nat.cast_one,mul_one] at he
  push_cast at ht
  have hm : (0:ℤ)<m := by have := h.hm;omega
  have hl' : 0<l := pos_of_mul_pos_right (hl ▸ mul_pos hm hd : 0<r*l) w.hr.le
  have hj : 3*l=1-i := by apply mul_left_cancel₀ w.hr.ne';linarith
  have hc : IsCoprime (m:ℤ) l := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast]
    apply h.cop _ (by omega)
    omega
  have hr : r=m := by
    apply Int.dvd_antisymm w.hr.le hm.le
    · apply (Int.isCoprime_iff_gcd_eq_one.mpr w.hg).dvd_of_dvd_mul_right
      refine ⟨(3*m+1)*l-m,?_⟩
      linear_combination (3*(m:ℤ)+1)*hl-(m:ℤ)*ht
    exact hc.dvd_of_dvd_mul_right ⟨d,hl.symm⟩
  rw [hr] at hl
  have hld := mul_left_cancel₀ hm.ne' hl
  have hw := h.ht
  rw [Nat.cast_one,mul_one] at hw
  have hi : u+v=D+3*(u*d) := by rw [hld];linarith [congrArg (u*·) hj]
  refine ⟨rfl,hr,h.hm,w.hr,h.hu,hd,h.hd,by rwa [mul_comm r],
    by linarith [congrArg (r*·) hw,congrArg (u*·) he],by linarith,hi,
    by rw [hr];ring,?_⟩
  have h₁ := mul_le_mul_of_nonneg_left (show 1≤D by have := h.hd;omega)
    (show (0:ℤ)≤m-1 by omega)
  linarith [h.unit_tip rfl]

end
end TruthMines.JacobianDoubleGap
