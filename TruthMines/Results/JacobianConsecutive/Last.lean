module

public import TruthMines.Results.JacobianConsecutive.Branch
public import TruthMines.Results.JacobianConsecutive.Bootstrap


/-!
# The constant-bracket edge has full horizontal index
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianConsecutive

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn

noncomputable section

variable {K : Type*} [Field K]

variable {m b k : ℕ} {r s u v d D I : ℤ} {P Q H : LaurentPolyY K}
variable {B : Polynomial K} {z : K} {a : ℕ → K}

private theorem endpoint (h : Branch m b u v D I P Q)
    (w : Edge r s d b m (m+1) P Q) (he : r*I+s*b=d) (hd : 0 < d)
    (ht : ((m:ℤ)+↑(m+1:ℕ))*d=r+s) :
    b=1 ∧ r ∣ (m:ℤ)*d := by
  have ht' : (2*m+1)*d = r+s := by rw [Nat.cast_succ] at ht; linarith
  have h₁ : r*((b:ℤ)-I) = ((2*m+1)*b-1)*d := by
    linear_combination -he - (b:ℤ)*ht'
  have hb : (1:ℤ) ≤ b := by have := h.pos; omega
  have hm : (2:ℤ) ≤ m := by have := h.hm; omega
  have h₂ : ((b:ℤ)+1)*(m-1) < (2*m+1)*b-1 := by
    linarith [mul_le_mul_of_nonneg_right hb (Int.natCast_nonneg m)]
  have h₃ : ((b:ℤ)+1)*d < r := by
    apply lt_of_mul_lt_mul_right _ (show (0:ℤ) ≤ m-1 by omega)
    linarith [mul_lt_mul_of_pos_right h₂ hd,mul_le_mul_of_nonneg_left h.budget w.hr.le]
  rcases w.limit.2 ht with hc|hc
  · refine ⟨?_,hc⟩
    obtain ⟨x,hx⟩ := hc
    have hy : r ∣ ((b:ℤ)-1)*d := by
      refine ⟨(b:ℤ)-I-2*b*x,?_⟩
      linear_combination -h₁ - 2*(b:ℤ)*hx
    by_contra hne
    have hz := Int.le_of_dvd (mul_pos (show (0:ℤ) < b-1 by omega) hd) hy
    linarith
  rw [Nat.cast_succ] at hc
  obtain ⟨x,hx⟩ := hc
  have hy : r ∣ ((b:ℤ)+1)*d := by
    refine ⟨2*b*x-((b:ℤ)-I),?_⟩
    linear_combination h₁ + 2*(b:ℤ)*hx
  exact (h₃.not_ge (Int.le_of_dvd (mul_pos (by omega) hd) hy)).elim

/-- At height one the difference is twice l. Coprimality rules out
a shorter orbit even when the slope is nonintegral. -/
theorem Branch.last (h : Branch m b u v D I P Q)
    (w : Edge r s d b m (m+1) P Q) (hs : u*s < v*r)
    (he : r*I+s*b=d) (hd : 0 < d) (ht : ((m:ℤ)+↑(m+1:ℕ))*d=r+s) :
    b=1 ∧ r=m ∧ Window m r s u v d D (u*d) := by
  obtain ⟨hb,l,hl⟩ := endpoint h w he hd ht
  subst b
  rw [Nat.cast_one,mul_one] at he
  rw [Nat.cast_succ] at ht
  have hm : (0:ℤ) < m := by have := h.hm; omega
  have hl' : 0 < l := pos_of_mul_pos_right (hl ▸ mul_pos hm hd : 0 < r*l) w.hr.le
  have hj : 2*l=1-I := by
    apply mul_left_cancel₀ w.hr.ne'
    linarith
  have hc : IsCoprime (m:ℤ) l := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast]
    apply h.cop _ (by omega)
    omega
  have hr : r = m := by
    apply Int.dvd_antisymm w.hr.le hm.le
    · apply (Int.isCoprime_iff_gcd_eq_one.mpr w.hg).dvd_of_dvd_mul_right
      refine ⟨(2*m+1)*l-m,?_⟩
      linear_combination (2*(m:ℤ)+1)*hl - (m:ℤ)*ht
    exact hc.dvd_of_dvd_mul_right ⟨d,hl.symm⟩
  rw [hr] at hl
  have hld := mul_left_cancel₀ hm.ne' hl
  have hw := h.ht
  rw [Nat.cast_one,mul_one] at hw
  have hi : u+v = D+2*(u*d) := by rw [hld]; linarith [congrArg (u*·) hj]
  refine ⟨rfl,hr,h.hm,w.hr,h.hu,hd,h.hd,by rwa [mul_comm r],
    by linarith [congrArg (r*·) hw,congrArg (u*·) he],by linarith,hi,
    by rw [hr]; ring,?_⟩
  have h₁ := mul_le_mul_of_nonneg_left (show 1 ≤ D by have := h.hd; omega)
    (show (0:ℤ) ≤ m-2 by have := h.hm; omega)
  linarith [h.unit_tip rfl]

theorem Branch.close [CharZero K] (h : Branch m b u v D I P Q)
    (w : Edge r s d b m (m+1) P Q) (hs : u*s < v*r)
    (he : r*I+s*b=d) (hd : 0 < d) (ht : ((m:ℤ)+↑(m+1:ℕ))*d=r+s)
    (ho : Fitted m u v D a P Q) (hl : Low m b u v D (defect P Q H)) :
    Tight m u v D (defect P Q H) ∧ Bound r s 0 (work m a P Q H) := by
  obtain ⟨hb,hr,hw⟩ := h.last w hs he hd ht
  subst b
  have hv := visible_right w.hr he.symm hs (by simpa only [scaled] using h.turn.q.bound)
    w.v.bq w.v.bp h.turn.q.tip h.turn.p.tip
  exact hw.close (by simpa only [Nat.cast_one,mul_one] using he)
    (by simpa only [Nat.cast_one,mul_one] using h.ht) w.v.bp h.hp
    (by simpa only [Nat.cast_succ] using w.v.bq) h.hq w.hg hr
    (by simpa only [mul_one] using w.v.dp)
    (by simpa only [Nat.cast_succ,mul_one] using hv.dp) w.pair.unit ho hl

end
end TruthMines.JacobianConsecutive
