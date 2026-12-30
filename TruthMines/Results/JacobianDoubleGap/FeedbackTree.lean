module

public import TruthMines.Results.JacobianDoubleGap.Induction

/-!
# The first commutation rules out positive orders throughout the tree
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

variable [CharZero K] [IsAlgClosed K]

theorem Strict.lower_powers (h : Strict m b r s d P Q B)
    (down : Descendants m r s d B I J P Q V H) (ht : Close m r s d P Q V H) :
    Outgoing m b r s d P (lower I P V H) := by
  apply h.lift_power
  intro k z u v a t hz g
  rw [turn_lower]
  exact ((down t hz g).both (ht.turn t).below).lo

theorem Strict.upper_powers (h : Strict m b r s d P Q B)
    (down : Descendants m r s d B I J P Q V H) (ht : Close m r s d P Q V H)
    (hj : laurentBracket P (lower I P V H)=0) (hl : Bound r s 0 (lower I P V H)) :
    Outgoing m b r s d P (upper I J P Q H) := by
  apply h.lift_power
  intro k z u v a t hz g
  have he := flat_turn t hj
  have hf := t.push hl
  rw [turn_lower] at he hf
  rw [turn_upper]
  intro R G c n eq hw
  exact ((down t hz g).both (ht.turn t).below).hi he hf eq hw

theorem Strict.no_rise (h : Strict m b r s d P Q B)
    (down : Descendants m r s d B I J P Q V H) (ht : Close m r s d P Q V H)
    (hh : d<(r+s)*b) (hj : laurentBracket P (lower I P V H)=0)
    (e : Rise m 0 r s d j (lower I P V H)) : False := by
  obtain ⟨z,k,u,v,i,t,hz,hi,g⟩ := h.descend hh
  have hx := h.anchor (.flat hj) (by rw [pow_zero,map_one,one_mul]) e hz g.pos t
  rw [pow_zero,one_mul,turn_lower] at hx
  have he := flat_turn t hj
  rw [turn_lower] at he
  exact ((down t hz g).both (ht.turn t).below).exclude hi he hx

theorem Strict.bound_lower (h : Strict m b r s d P Q B)
    (down : Descendants m r s d B I J P Q V H) (ht : Close m r s d P Q V H)
    (hh : d<(r+s)*b) (hj : laurentBracket P (lower I P V H)=0) :
    Bound r s 0 (lower I P V H) := by
  intro p hp
  by_contra! hw
  obtain ⟨j,e⟩ := rise_of_point (n:=0) (m:=m) (d:=d) h.hr hp (by simpa using hw)
  exact h.no_rise down ht hh hj e

theorem Entry.continue_strict (h : Entry m b u v D i P Q)
    (hd : r*i+s*b=d) (hs : u*s<v*r) (g : Strict m b r s d P Q B)
    (down : Descendants m r s d B I J P Q V H) : AtEntry m b u v D i I J P Q V H := by
  have c := h.cross₂ g.hr hs hd
  have a := h.cross₁ g.hr hs hd
  constructor
  · intro hl
    exact c.back hl (g.close_second down (c.short hl))
  intro hl
  have ht := g.close down ⟨a.short hl.first,c.short hl.second⟩
  refine ⟨⟨h.back_first g.hr hs hd hl.first ht.first,c.back hl.second ht.second⟩,
    h.back_power g.hr hs hd (g.lower_powers down ht),?_,?_⟩
  · intro hi hj j e
    obtain ⟨l,hf,_⟩ := h.pass hd g (.flat hj) (by rw [pow_zero,map_one,one_mul]) e
    have hh : d<(r+s)*b := by linarith [mul_lt_mul_of_pos_left hi g.hr]
    exact g.no_rise down ht hh hj hf
  intro hj hb
  have hh := h.keep hd g (.flat hj) (small_inc hb)
  intro R G c n eq hw
  exact h.back_power g.hr hs hd (g.upper_powers down ht hj (hh.down g.hr.ne')) eq hw

end
end TruthMines.JacobianDoubleGap
