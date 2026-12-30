module

public import TruthMines.Results.JacobianDoubleGap.Zero

/-!
# Closing the induction at both kinds of endpoint
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianDoubleGap

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive

noncomputable section

variable {K : Type*} [Field K]

variable {m b k n : ℕ} {r s u v d D i w j : ℤ}
variable {P Q H V F G R T Y Z : LaurentPolyY K}
variable {B I J : Polynomial K} {z : K}

private theorem endpoint_zero (hr : 0 < r) (hu : 0 < u)
    (he : r*i+s*b=d) (ht : u*i+v*b=D) (hd : d ≤ 0) (hD : 0 < D)
    (hp : Bound u v (m*D) P) (hq : Bound r s (m*d) P) :
    Bound b (-i) 0 P := by
  intro p h
  rcases le_total (p.2:ℤ) ((m:ℤ)*b) with hj|hj
  · have hh := mul_le_mul_of_nonpos_left hj hd
    have hx := mul_le_mul_of_nonneg_left (hq p h) (Int.natCast_nonneg b)
    apply le_of_mul_le_mul_left _ hr
    linarith only [hh,hx,weights b (-i) r s p,congrArg (·*(p.2:ℤ)) he]
  have hh := mul_le_mul_of_nonneg_left hj hD.le
  have hx := mul_le_mul_of_nonneg_left (hp p h) (Int.natCast_nonneg b)
  apply le_of_mul_le_mul_left _ hu
  linarith only [hh,hx,weights b (-i) u v p,congrArg (·*(p.2:ℤ)) ht]


theorem Entry.stop_power (h : Entry m b u v D i P Q) (hr : 0<r)
    (hs : u*s<v*r) (he : r*i+s*b=d) (hd : 0≤d)
    (hp : Bound r s (m*d) P) (dp : (face r s (m*d) P).natDegree=m*b)
    (hy : Bound r s 0 Y) : Incoming m b u v D P Y := by
  apply h.back_power hr hs he
  intro R G c n eq hl
  exact short_power hr (mul_nonneg (Int.natCast_nonneg m) hd) hp dp h.mb hy eq hl

variable [CharZero K]

theorem Entry.end_zero (h : Entry m b u v D i P Q)
    (w : Edge r s d b m (2*m+1) P Q) (he : r*i+s*b=d) (hd : d≤0) :
    AtEntry m b u v D i I J P Q V H := by
  have hr : (0:ℤ)<b := by exact_mod_cast h.pos
  have hs : u*(-i)<v*b := by linarith [h.ht,h.hd]
  have hi : (b:ℤ)+ -i≤0 := by
    by_contra! hn
    obtain ⟨j,hj⟩ := Int.eq_ofNat_of_zero_le hn.le
    have hx : d+r*j=(r+s)*b := by linear_combination -he-r*hj
    exact hd.not_gt (w.positive (by omega) h.pos hx).1
  have hp := endpoint_zero w.hr h.hu he h.ht hd h.hd h.hp w.v.bp
  have hq := endpoint_zero w.hr h.hu he h.ht hd h.hd
    (show Bound u v (↑(2*m+1:ℕ)*D) Q by
      simpa only [scaled,h.ht] using h.turn.q.bound) w.v.bq
  have h₀ : (b:ℤ)*i+ -i*b=0 := by ring
  have dp : (face b (-i) 0 P).natDegree=m*b := by
    have t := visible_right hr h₀.symm hs (by simpa only [scaled] using h.turn.p.bound)
      (by rw [mul_zero];exact hp) (by rw [mul_zero];exact hq) h.turn.p.tip h.turn.q.tip
    simpa only [mul_zero] using t.dp
  have h₁ := h.cross₁ hr hs h₀
  have h₂ := h.cross₂ hr hs h₀
  constructor
  · intro hl
    exact h₂.back hl (zero_second hr hi hp hq h.mb dp (h₂.short hl)).1
  intro hl
  obtain ⟨hc,hlo,hhi⟩ := zero_both hr hi hp hq h.mb dp
    ⟨h₁.short hl.first,h₂.short hl.second⟩ I J
  have hp' : Bound b (-i) ((m:ℤ)*0) P := by rw [mul_zero];exact hp
  have dp' : (face b (-i) ((m:ℤ)*0) P).natDegree=m*b := by rw [mul_zero];exact dp
  refine ⟨⟨h.back_first hr hs h₀ hl.first hc.first,h₂.back hl.second hc.second⟩,
    h.stop_power hr hs h₀ le_rfl hp' dp' hlo,?_,?_⟩
  · intro hlt
    omega
  intro _ _ R G c n eq hw
  exact h.stop_power hr hs h₀ le_rfl hp' dp' hhi eq hw

theorem Entry.end_positive (h : Entry m b u v D i P Q)
    (w : Edge r s d b m (2*m+1) P Q) (hs : u*s<v*r)
    (he : r*i+s*b=d) (hd : 0<d) (ht : ((m:ℤ)+↑(2*m+1:ℕ))*d=r+s)
    (hf : Fits m u v D I J P Q) :
    AtEntry m b u v D i I J P Q V H := by
  refine ⟨h.stop_second w hs he hd ht hf,?_⟩
  intro hl
  obtain ⟨hc,hlo,hhi⟩ := h.stop w hs he hd ht hf hl
  refine ⟨hc,h.stop_power w.hr hs he hd.le w.v.bp w.v.dp hlo,?_,?_⟩
  · intro _ _ j e
    obtain ⟨p,hp,hp₁,hp₂⟩ := e.point
    have hx := relative_transfer h.hu h.ht he hp₁ hp₂
    have hh := mul_pos hd e.pos
    simp only [relative,Nat.cast_zero,zero_mul,sub_zero] at hx
    exact hh.not_ge (hx ▸ mul_nonpos_of_nonneg_of_nonpos h.hd.le (hlo _ hp))
  intro _ hb R G c n eq hw
  exact h.stop_power w.hr hs he hd.le w.v.bp w.v.dp (hhi hb) eq hw

end
end TruthMines.JacobianDoubleGap
