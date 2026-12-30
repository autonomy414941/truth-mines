module

public import TruthMines.Results.JacobianIntermediate.Remainder

/-!
# Uniform bounds along a branch without a detecting face
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianIntermediate

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive JacobianDoubleGap

noncomputable section

variable {K : Type*} [Field K]

variable [CharZero K] [IsAlgClosed K]

/-- The contribution of the cofactor has its own bound. Keeping it
separate permits the recursion even when only part of a fiber is of interest. -/
theorem on_vertex {u v i a M : ℤ} {k n : ℕ} {P Q E G R T : LaurentPolyY K}
    (hu : 0<u) (hk : 0<k) (hd : 0<u*i+v*k)
    (h : Bottom u v i k P)
    (he : P=E*G) (hg : Bound u v (u*a) G) (hM : v≤u*M) (hh : ¬ Seen M P Q E)
    (hx : G*Q^n=P*T+R) (hl : Witness u v (2*(u*i+v*k+u*a)) k R) :
    Bound u v (u*i+v*k+u*a) R := by
  obtain ⟨r,s,w⟩ := next_step hu hk hd h
  have hs : s≤r*M := le_of_mul_le_mul_left (by
    linarith only [w.slope,mul_le_mul_of_nonneg_right hM w.pos.le]) hu
  have c := w.cross hu a
  have st : Short r s (2*(r*i+s*k+r*a)) k R := c.short hl
  have hp : Sharp r s (r*i+s*k) P := ⟨w.lim,h.tip.face_ne w.pos.ne' rfl⟩
  have b := w.budget hu hg
  have out : Bound r s (r*i+s*k+r*a) R := by
    rcases w.nonneg.eq_or_lt with hz|hz
    · have hn := w.degree h
      rw [← hz] at hp hn st ⊢
      rw [zero_add] at st ⊢
      exact at_zero w.pos hp hn hk he b hs hh hx st
    by_contra bad
    obtain ⟨z,b',j,t,hlift,hz',hb,hj,hbot,hwi,hnot⟩ :=
      follow_remainder w.pos hp (w.degree h) st bad
    apply hnot
    have hwi' : Witness 1 (r+s-1) (2*(1*j+(r+s-1)*b'+1*(r*a))) b' (t.f R) := by
      rw [hj,one_mul];exact hwi
    have hres := on_vertex (M:=r+r*M-1) (i:=j) (v:=r+s-1) (a:=r*a) (G:=t.f G) (E:=t.f E) (Q:=t.f Q) (n:=n) (T:=t.f T)
      t.hu hb (by rw [hj];exact hz) hbot
      (by rw [he,map_mul]) (by rw [one_mul];exact t.push b)
      (by rw [one_mul];omega) (fun hyp => hh (seen_turn t w.pos (hlift _ hs) hyp))
      (by simpa only [map_mul,map_pow,map_add] using congrArg t.f hx) hwi'
    rw [hj,one_mul] at hres
    exact hres
  intro p hmem
  have hw := c.back hl (fun q hq => mul_le_mul_of_nonneg_left (out q hq) (by decide)) _ hmem
  omega
termination_by (k,(u*i+v*k).toNat)
decreasing_by
  rw [hj]
  exact w.progress hu hk h hz hz'

end
end TruthMines.JacobianIntermediate
