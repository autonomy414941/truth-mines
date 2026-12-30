module

public import TruthMines.Results.JacobianDoubleGap.Contradiction
public import TruthMines.Results.JacobianConsecutive.Coordinates
public import Mathlib.Data.Nat.Prime.Basic

/-!
# The total-degree face and the small-prime obstruction
-/

set_option autoImplicit false

@[expose] public section

open TruthMines.Core.Algebra.PlanarJacobian

namespace TruthMines.JacobianDoubleGap

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive

noncomputable section

variable {K : Type*} [Field K]

theorem start [CharZero K] [IsAlgClosed K] {m g : ℕ} {P Q : LaurentPolyY K}
    (h : Pair m (2*m+1) P Q) (hg : 0<g) (hlt : 2*g<m)
    (hp : PureTop (m*g) P) (hq : PureTop ((2*m+1)*g) Q)
    (avoid : ¬∃ p : ℕ, p.Prime ∧ p ∣ m ∧ 3*p≤g) : False := by
  have bp := hp.total
  have bq := hq.total
  rw [Nat.cast_mul] at bp bq
  have fp := hp.tip.face_ne (r:=1) (s:=1) (d:=m*(g:ℤ)) (by decide) (by simp)
  have fq := hq.tip.face_ne (r:=1) (s:=1) (d:=↑(2*m+1:ℕ)*(g:ℤ)) (by decide) (by simp)
  have gap : (1:ℤ)+1 < (m+↑(2*m+1:ℕ))*(g:ℤ) := by
    have hw := mul_le_mul_of_nonneg_right (show (3:ℤ)≤m+↑(2*m+1:ℕ) by omega)
      (Int.natCast_nonneg g)
    linarith
  obtain ⟨B,w⟩ := h.chart (by decide : (0:ℤ)<1) (Int.gcd_one_left _) (by decide)
    (by omega : (0:ℤ)<g) bp bq fp fq gap
  have e : B.natDegree=g := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<m by omega)
    have hd := hp.face
    rw [Nat.cast_mul] at hd
    exact w.fp.degree.symm.trans hd
  have hs : Strict m g 1 1 g P Q B := by
    refine ⟨h,by omega,w.hr,w.hg,w.hd,bp,?_,w.fp,w.fq,w.hb,e,
      hg,by omega,by omega,?_,fun _ => w⟩
    · exact bq.weaken (by push_cast;linarith)
    intro l hl hh
    apply Nat.coprime_of_dvd
    intro p hp' hpm hpl
    have le := Nat.le_of_dvd hl hpl
    exact avoid ⟨p,hp',hpm,by omega⟩
  exact hs.obstruction hp hq.reg

theorem over_closed [CharZero K] [IsAlgClosed K] {m g : ℕ}
    {P Q : MvPolynomial (Fin 2) K}
    (hg : 0<g) (hlt : 2*g<m)
    (hp : P.totalDegree=g*m) (hq : Q.totalDegree=g*(2*m+1))
    (h : IsPlanarKellerPair P Q) :
    ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ 3*p≤g := by
  by_contra avoid
  have hi : Reduced m (2*m+1) := by
    refine ⟨by omega,by omega,Nat.coprime_of_dvd ?_⟩
    intro p hp' hm hn
    have hd : p∣1 := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right hm 2)).mpr hn
    exact hp'.ne_one (Nat.eq_one_of_dvd_one hd)
  obtain ⟨U,V,hu,hv,hw⟩ := oriented (Nat.mul_pos (by omega : 0<m) hg)
    (Nat.mul_pos (by omega : 0<2*m+1) hg) hi
    (hp.trans (Nat.mul_comm g m)) (hq.trans (Nat.mul_comm g (2*m+1))) h
  exact start hu hg hlt hv hw avoid

end
end TruthMines.JacobianDoubleGap
