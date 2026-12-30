module

public import TruthMines.Results.JacobianConsecutive.Crossing


/-!
# Bounding a remainder at a stopping face
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianConsecutive

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn

noncomputable section

variable {K : Type*} [Field K]

variable {m b k : ℕ} {r s u v d D I : ℤ} {P Q H : LaurentPolyY K}
variable {B : Polynomial K} {z : K} {a : ℕ → K}

variable {w N : ℤ} {F G J R : LaurentPolyY K}

theorem short_division (hr : 0 < r) (hf : Bound r s w F) (hg : Bound r s w G)
    (hne : face r s w G ≠ 0) (hN : N ≤ ((face r s w G).natDegree:ℤ))
    (he : F=G*J+R) (hl : Short r s (2*w) N R) :
    Bound r s w R ∧ Bound r s 0 J := by
  have ht : G*J = F-R := by rw [he,add_sub_cancel_right]
  have hb : Bound r s w R := by
    intro p hp
    by_contra! hx
    let t := vWeight r s R
    have hh : w < t := hx.trans_le (weight_le_vWeight hp)
    have hn := exact_face hr.ne' s (show R ≠ 0 by intro e;simp [e] at hp)
    have h₁ := hl (by change 2*w < 2*t;omega) (exact_limit r s R) hn
    have hj : Bound r s (t-w) J := by
      apply limit_mul_cancel hg hne hr.ne'
      rw [add_sub_cancel,ht]
      exact (hf.weaken hh.le).sub (exact_limit _ _ _)
    have hm := hg.face_mul hj
    rw [add_sub_cancel,ht,face_sub,hf.face_zero hh,zero_sub] at hm
    have h₂ := Polynomial.natDegree_le_of_dvd
      (show face r s w G ∣ -face r s t R from ⟨_,hm⟩) (neg_ne_zero.mpr hn)
    rw [Polynomial.natDegree_neg] at h₂
    exact h₁.not_ge (hN.trans (Int.ofNat_le.mpr h₂))
  refine ⟨hb,limit_mul_cancel hg hne hr.ne' ?_⟩
  rw [add_zero,ht]
  exact hf.sub hb

theorem short_power {i : ℕ} {c : K} (hr : 0 < r) (hw : 0 ≤ w)
    (hp : Bound r s w P) (hd : (face r s w P).natDegree = m*b) (hm : 0 < m*b)
    (hf : Bound r s 0 F) (he : F^i=(P-C c)*J+R) (hl : Short r s (2*w) ((m:ℤ)*b) R) :
    Bound r s w R := by
  have hg : Bound r s w (P-C c) := hp.sub ((bound_C _ _ _).weaken hw)
  have h₀ : (face r s w (C c)).natDegree = 0 := by
    rcases hw.eq_or_lt with h|h
    · rw [← h,face_C,Polynomial.natDegree_C]
    rw [(bound_C _ _ _).face_zero h,Polynomial.natDegree_zero]
  have he' : (face r s w (P-C c)).natDegree = m*b := by
    rw [face_sub,Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by omega),hd]
  have hn : face r s w (P-C c) ≠ 0 := by
    intro e
    rw [e,Polynomial.natDegree_zero] at he'
    omega
  exact (short_division hr ((hf.pow i).weaken (by simpa using hw)) hg hn
    (by rw [he',Nat.cast_mul]) he hl).1

/-- At zero basic weight, control of the derivative quotient follows
from division by the leading derivative. -/
theorem at_zero_weight [CharZero K] (hr : 0 < r) (he : r+s ≤ 0)
    (hp : Bound r s 0 P) (hq : Bound r s 0 Q) (hd : (face r s 0 P).natDegree = m*b)
    (hm : 0 < m*b) (hl : Short r s (limit m r s 0) ((m:ℤ)*b-1) (defect P Q H)) :
    Tight m r s 0 (defect P Q H) ∧ Bound r s 0 (work m a P Q H) := by
  have hn : face r s (0-s) (pderivY P) ≠ 0 := by
    rw [face_dy hp,Polynomial.derivative_ne_zero,hd]
    exact hm.ne'
  have hx : limit m r s 0 = 2*(0-s) := by rw [limit,max_eq_right he,mul_zero,sub_zero]
  rw [hx] at hl
  have hy : pderivY Q = pderivY P*H+defect P Q H := by unfold defect;ring
  obtain ⟨ht,hh⟩ := short_division hr (dy_limit hq) (dy_limit hp) hn
    (by rw [face_dy hp,Polynomial.natDegree_derivative,hd,Nat.cast_sub hm,
      Nat.cast_mul,Nat.cast_one]) hy hl
  refine ⟨?_,?_⟩
  · intro p h
    rw [hx]
    exact mul_le_mul_of_nonneg_left (ht _ h) (by decide)
  have hph := hp.mul hh
  rw [add_zero] at hph
  exact (hq.sub hph).add ((val_bound hh le_rfl _ _).weaken (by rw [mul_zero]))

end
end TruthMines.JacobianConsecutive
