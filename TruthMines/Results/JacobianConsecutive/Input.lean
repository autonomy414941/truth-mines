module

public import TruthMines.Results.JacobianConsecutive.Coordinates
public import TruthMines.Results.JacobianConsecutive.Conflict
public import Mathlib.Data.Nat.Prime.Basic


/-!
# The initial face and the prime-divisor obstruction
-/

set_option autoImplicit false

@[expose] public section

open TruthMines.Core.Algebra.PlanarJacobian

namespace TruthMines.JacobianConsecutive

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn

noncomputable section

variable {K : Type*} [Field K]

theorem start [CharZero K] [IsAlgClosed K] {m g : ℕ} {P Q : LaurentPolyY K}
    (h : Pair m (m+1) P Q) (hg : 2 ≤ g) (hlt : g < m)
    (hp : PureTop (m*g) P) (hq : PureTop ((m+1)*g) Q)
    (avoid : ¬∃ p : ℕ, p.Prime ∧ p ∣ m ∧ 2*p ≤ g) : False := by
  have bp := hp.total
  have bq := hq.total
  rw [Nat.cast_mul] at bp bq
  have fp := hp.tip.face_ne (r:=1) (s:=1) (d:=m*(g:ℤ)) (by decide) (by simp)
  have fq := hq.tip.face_ne (r:=1) (s:=1) (d:=↑(m+1:ℕ)*(g:ℤ)) (by decide) (by simp)
  have gap : (1:ℤ)+1 < (m+↑(m+1:ℕ))*(g:ℤ) := by
    have hw := mul_le_mul_of_nonneg_right (show (3:ℤ) ≤ m+↑(m+1:ℕ) by omega)
      (Int.natCast_nonneg g)
    linarith
  obtain ⟨B,w⟩ := h.chart (by decide : (0:ℤ)<1) (Int.gcd_one_left _) (by decide)
    (by omega : (0:ℤ)<g) bp bq fp fq gap
  have e : B.natDegree = g := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < m by omega)
    have hd := hp.face
    rw [Nat.cast_mul] at hd
    exact w.fp.degree.symm.trans hd
  have hs : Stage m g 1 1 g P Q B := by
    refine ⟨h,w.hr,w.hg,w.hd,bp,by simpa only [Nat.cast_succ] using bq,w.fp,w.fq,w.hb,e,
      by omega,by omega,by omega,?_,by omega,fun _ => w⟩
    intro l hl hh
    apply Nat.coprime_of_dvd
    intro p hp' hpm hpl
    have le := Nat.le_of_dvd hl hpl
    exact avoid ⟨p,hp',hpm,by omega⟩
  exact initial_obstruction hp hq.reg hs

theorem over_closed [CharZero K] [IsAlgClosed K] {m g : ℕ} {P Q : MvPolynomial (Fin 2) K}
    (hg : 0 < g) (hlt : g < m)
    (hp : P.totalDegree = g*m) (hq : Q.totalDegree = g*(m+1))
    (h : IsPlanarKellerPair P Q) :
    ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ 2*p ≤ g := by
  by_contra avoid
  have hi : Reduced m (m+1) := ⟨by omega,by omega,Nat.coprime_self_add_right.mpr
    (Nat.coprime_one_right _)⟩
  have h₂ : 2 ≤ g := by
    obtain ⟨j,b,_,_,_,_,_,_,hj,_,_,_⟩ := input_start hg hi hp hq h
    omega
  obtain ⟨U,V,hu,hv,hw⟩ := oriented (Nat.mul_pos (by omega : 0 < m) hg)
    (Nat.mul_pos (by omega : 0 < m+1) hg) hi
    (hp.trans (Nat.mul_comm g m)) (hq.trans (Nat.mul_comm g (m+1))) h
  exact start hu h₂ hlt hv hw avoid

end
end TruthMines.JacobianConsecutive
