module

public import TruthMines.Results.JacobianDoubleGap.Passage
public import TruthMines.Results.JacobianDoubleGap.Last

/-!
# Integrality of every positive relative order at the starting face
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

theorem OrderAt.numerator (h : OrderAt r s j x) (hr : r≠0)
    (ht : Sharp r s w T) (he : inc T*x=inc F) : Sharp r s (w+j) F := by
  have hb := h.lim.clear hr ht he
  exact ⟨hb,fun hz => h.high ⟨_,_,_,ht,he,(hb.drop hr hz).weaken (by omega)⟩⟩

theorem Entry.positive (h : Entry m b u v D i P Q)
    (w : Edge r s d b m (2*m+1) P Q) (hi : i<b) (he : r*i+s*b=d) :
    0<d ∧ d<(r+s)*b := by
  obtain ⟨l,hl⟩ := Int.eq_ofNat_of_zero_le (show 0≤(b:ℤ)-i by omega)
  have hx := w.positive (j:=l) (by omega) h.pos
    (show d+r*l=(r+s)*b by linarith [congrArg (r*·) hl])
  exact ⟨hx.1,by linarith [mul_lt_mul_of_pos_left hi w.hr]⟩

variable [CharZero K] [IsAlgClosed K]

theorem Entry.integer {b : ℕ} {u v D i j : ℤ} {P Q F : LaurentPolyY K} {x : RatY K}
    (h : Entry m b u v D i P Q) (hi : i<b) (ha : Admissible m P Q x)
    (he : inc ((pderivY P)^n)*x=inc F) (e : Anchor m n b u v D j F) :
    D ∣ j := by
  obtain ⟨r,s,hs,w⟩ := h.turn.next h.pos
  obtain ⟨hd,hh⟩ := h.positive w hi rfl
  rcases w.limit.1.eq_or_lt with ht|ht
  · have hb := (h.last w hs rfl hd ht.symm).1
    obtain ⟨p,_,_,hw⟩ := e.point
    simp only [hb,Nat.cast_one,mul_one] at hw
    exact ⟨_,hw.symm⟩
  obtain ⟨B,g,hl⟩ := h.strict w rfl hd ht
  obtain ⟨l,hl',hx⟩ := h.pass rfl g ha he e
  obtain ⟨z,k,a,c,y,t,hz,hy,f⟩ := g.descend hh
  obtain ⟨q,hq⟩ := f.integer hy (ha.turn g.hr t g.first_den.ne)
    (change_num t he g.hr) (g.anchor ha he hl' hz f.pos t)
  refine ⟨q,mul_left_cancel₀ hd.ne' ?_⟩
  linear_combination -hx+D*hq
termination_by (b,D.toNat)
decreasing_by exact h.smaller g hs rfl hl hz

theorem Strict.integer (g : Strict m b r s d P Q B) (hh : d<(r+s)*b)
    (ha : Admissible m P Q x) (hj : 0<j) (hx : OrderAt r s j x) : d ∣ j := by
  obtain ⟨n,F,he⟩ := ha.clear g.first_den.ne
  have e : Rise m n r s d j F := ⟨hj,hx.numerator g.hr.ne' (g.first_den.pow n) he⟩
  obtain ⟨z,k,u,v,i,t,hz,hi,h⟩ := g.descend hh
  exact h.integer hi (ha.turn g.hr t g.first_den.ne) (change_num t he g.hr)
    (g.anchor ha he e hz h.pos t)

end
end TruthMines.JacobianDoubleGap
