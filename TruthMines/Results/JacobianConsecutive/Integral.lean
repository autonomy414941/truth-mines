module

public import TruthMines.Results.JacobianConsecutive.Passage
public import TruthMines.Results.JacobianConsecutive.Last


/-!
# Forcing an integral exponent on one descending path
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianConsecutive

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn

noncomputable section

variable {K : Type*} [Field K]

variable {m b k : ℕ} {r s u v d D I : ℤ} {P Q H : LaurentPolyY K}
variable {B : Polynomial K} {z : K} {a : ℕ → K}

/-- A proper root decreases the height. A root of full multiplicity on
a face with a lower term forces horizontal index one, so d decreases. -/
theorem Branch.smaller [CharZero K] (h : Branch m b u v D I P Q)
    (g : Stage m b r s d P Q B) (hs : u*s < v*r) (he : r*I+s*b=d)
    (hl : B.rootMultiplicity 0 < b) (hz : B.rootMultiplicity z = k) :
    Prod.Lex (· < ·) (· < ·) (k,d.toNat) (b,D.toNat) := by
  have hk : k ≤ b := by rw [← hz,← g.deg]; exact mult_le g.hb z
  rcases hk.eq_or_lt with hx|hx
  · rw [hx] at hz ⊢
    have hn : z ≠ 0 := by rintro rfl;omega
    have hc := g.cost hn
    rw [hz] at hc
    have hr : r ≤ 1 := le_of_mul_le_mul_right (by rw [one_mul];exact hc)
      (show (0:ℤ) < b by exact_mod_cast h.pos)
    have hw := h.reduced hs he
    have hh := mul_le_mul_of_nonneg_right (show 1 ≤ u by have := h.hu;omega) g.hd.le
    rw [show r=1 by have := g.hr;omega] at hw
    exact .right _ (by have := g.hd;omega)
  exact .left _ _ hx

variable [CharZero K] [IsAlgClosed K]

theorem Stage.descend (g : Stage m b r s d P Q B) (hh : d < (r+s)*b) :
    ∃ (z : K) (k : ℕ) (u v I : ℤ) (t : Turn r s u v z),
      B.rootMultiplicity z = k ∧ (I < k) ∧ Branch m k u v d I (t.f P) (t.f Q) := by
  obtain ⟨z,hz⟩ := g.high hh
  have hk : 0 < B.rootMultiplicity z := by
    by_contra! hn
    rw [show B.rootMultiplicity z=0 by omega,Nat.cast_zero,mul_zero] at hz
    have := g.hd
    omega
  obtain ⟨u,v,I,t,h⟩ := g.follow rfl hk
  refine ⟨z,_,u,v,I,t,rfl,?_,h⟩
  rw [← t.sum] at hz
  apply lt_of_mul_lt_mul_left _ t.hu.le
  linarith [h.ht]

theorem Branch.integer {b : ℕ} {u v D I : ℤ} {P Q : LaurentPolyY K}
    (h : Branch m b u v D I P Q) (hi : I < b)
    {j : ℤ} (hj : 0 < j) (ho : Bound u v ((m+1)*(m*D-v)+j) (num m a P Q))
    (hp : ∃ p ∈ (num m a P Q).coeff.support,
      rel m u v D p = j ∧ D*((p.2:ℤ)-(m+1)*(m*b-1)) = j*b) :
    D ∣ j := by
  obtain ⟨r,s,hs,w⟩ := h.turn.next h.pos
  let d := r*I+s*b
  have hh : d < (r+s)*b := by
    unfold d
    linarith [mul_lt_mul_of_pos_left hi w.hr]
  have hd : 0 < d := by
    obtain ⟨l,hl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ (b:ℤ)-I by omega)
    exact (w.positive (j:=l) (by omega) h.pos (by linarith [congrArg (r*·) hl])).1
  rcases w.limit.1.eq_or_lt with ht|ht
  · have hb := (h.last w hs rfl hd ht.symm).1
    obtain ⟨p,_,_,hw⟩ := hp
    simp only [hb,Nat.cast_one,mul_one] at hw
    exact ⟨_,hw.symm⟩
  obtain ⟨B,g,hl⟩ := h.strict w rfl hd ht
  obtain ⟨l,e,he⟩ := h.pass rfl g hj ho hp
  obtain ⟨z,k,x,y,J,t,hz,hJ,f⟩ := g.descend hh
  obtain ⟨c,hc⟩ := f.integer hJ e.pos (t.push_num e.top).1 (g.lower e hz f.pos t)
  refine ⟨c,mul_left_cancel₀ hd.ne' ?_⟩
  linear_combination -he + D*hc
termination_by (b,D.toNat)
decreasing_by exact h.smaller g hs rfl hl hz

theorem Stage.integer (g : Stage m b r s d P Q B) (hh : d < (r+s)*b)
    {j : ℤ} (e : Excess m r s d j a P Q) : d ∣ j := by
  obtain ⟨z,k,u,v,I,t,hz,hi,h⟩ := g.descend hh
  exact h.integer hi e.pos (t.push_num e.top).1 (g.lower e hz h.pos t)

end
end TruthMines.JacobianConsecutive
