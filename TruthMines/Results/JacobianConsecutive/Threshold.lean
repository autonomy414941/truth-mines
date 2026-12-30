module

public import TruthMines.Results.JacobianConsecutive.Jet
public import TruthMines.Results.JacobianConsecutive.Peak


/-!
# Transverse exponents at an incoming bound for the derivative quotient
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianConsecutive

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn

noncomputable section

variable {K : Type*} [Field K]

variable {m : ℕ} {r s u v d D L k : ℤ} {P Q Z : LaurentPolyY K} {a : ℕ → K}

/-- Twice the allowed weight of the numerator of the quotient error. -/
def limit (m : ℕ) (u v D : ℤ) := 2*(m*D-v) - max (u+v) 0

def Tight (m : ℕ) (u v D : ℤ) (R : LaurentPolyY K) : Prop :=
  ∀ p ∈ R.coeff.support, 2*weight u v p ≤ limit m u v D

/-- Any excess can be witnessed below the leading derivative. -/
def Low (m b : ℕ) (u v D : ℤ) (R : LaurentPolyY K) : Prop :=
  ∀ p ∈ R.coeff.support, limit m u v D < 2*weight u v p →
    ∃ q ∈ R.coeff.support, weight u v p ≤ weight u v q ∧ q.2+1 < m*b

variable {p q : ℤ × ℕ}

theorem Window.pos (h : Window m r s u v d D L) : 0 < u+v := by
  have hl : 0 < L := by
    apply pos_of_mul_pos_right _ h.hr.le
    rw [h.scale]
    exact mul_pos h.hu (mul_pos (by have := h.hm; omega) h.hd)
  rw [h.incoming]
  exact add_pos h.hD (by omega)

theorem Window.cutoff (h : Window m r s u v d D L) :
    2*(L+D-v) ≤ limit m u v D := by
  rw [limit,max_eq_left h.pos.le,h.incoming]
  linarith [h.room,h.hD]

theorem Window.width (h : Window m r s u v d D L) :
    r*D ≤ 2*(r*v-u*s) := by
  rw [← h.slope]
  have hm : (0:ℤ) < m := by have := h.hm; omega
  apply le_of_mul_le_mul_left _ hm
  have hx := mul_le_mul_of_nonneg_left h.room h.hr.le
  have hy := mul_pos h.hr h.hD
  linarith [h.scale]

theorem Window.low_point (h : Window m r s u v d D L)
    (ho : limit m u v D < 2*weight u v p) (hp : p.2+1 < m) :
    -s < weight r s p := by
  rw [limit,max_eq_left h.pos.le,h.incoming] at ho
  have hi : (p.2:ℤ) ≤ m-2 := by omega
  have hj := mul_le_mul_of_nonneg_left hi (sub_pos.mpr h.hs).le
  have hw := weights r s u v p
  have hl := mul_lt_mul_of_pos_left ho h.hr
  apply lt_of_mul_lt_mul_left _ h.hu.le
  linarith only [hl,hw,hj,h.width,h.scale,
    show (m:ℤ)*(r*D-u*d) = m*(r*v-u*s) by rw [h.slope]]

theorem Window.high_point (h : Window m r s u v d D L)
    (hp : -(m*d) < weight r s p) (hq : weight u v q = m*D-v) :
    limit m u v D < 2*weight u v (p+q) := by
  have hw := weights r s u v p
  have hu := mul_lt_mul_of_pos_left hp h.hu
  have hm := mul_nonneg (sub_pos.mpr h.hs).le (Int.natCast_nonneg p.2)
  have he : -L < weight u v p := by
    apply lt_of_mul_lt_mul_left _ h.hr.le
    linarith only [hw,hu,hm,h.scale]
  rw [limit,max_eq_left h.pos.le,h.incoming,weight_add,hq]
  linarith [h.hD]

theorem Window.at_incoming (h : Window m r s u v d D L)
    (hp : weight r s p ≤ m*d-s) (hp' : weight u v p = m*D-v) : m ≤ p.2+1 := by
  have hw := weights r s u v p
  rw [hp'] at hw
  have hx := mul_le_mul_of_nonneg_left hp h.hu.le
  have hi : (m:ℤ)-1 ≤ p.2 := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr h.hs)
    linarith only [hw,hx,show (m:ℤ)*(r*D-u*d) = m*(r*v-u*s) by rw [h.slope]]
  omega

theorem Pole.point (h : Pole m r s u v d D L k a P Q) :
    ∃ q ∈ (pderivY P).coeff.support,
    weight r s q = m*d-s ∧ weight u v q = m*D-v := by
  let f := face r s (m*d-s) (pderivY P)
  have hn : f ≠ 0 := by
    intro ht
    have hd : (f.natDegree:ℤ)=m-1 := h.hf
    rw [ht,Polynomial.natDegree_zero,Nat.cast_zero] at hd
    have := h.hm
    omega
  have hc : f.coeff f.natDegree ≠ 0 := by
    rw [Polynomial.coeff_natDegree]; exact Polynomial.leadingCoeff_ne_zero.mpr hn
  obtain ⟨i,hi,he⟩ := point_of_face_coeff hc
  refine ⟨_,hi,he,?_⟩
  apply mul_left_cancel₀ h.hr.ne'
  have hx := weights r s u v (i,f.natDegree)
  rw [show weight r s (i,f.natDegree)=m*d-s from he,
      show ((i,f.natDegree).2:ℤ)=m-1 from h.hf] at hx
  linear_combination hx - (m:ℤ)*h.slope

end
end TruthMines.JacobianConsecutive
