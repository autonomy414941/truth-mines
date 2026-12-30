module

public import TruthMines.Results.JacobianDoubleGap.FeedbackTree
public import TruthMines.Results.JacobianDoubleGap.Endpoints

/-!
# Simultaneous estimates over the entire tree of roots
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

theorem Entry.all {b : ℕ} {u v D i : ℤ} {P Q V H : LaurentPolyY K}
    (h : Entry m b u v D i P Q) (hf : Fits m u v D I J P Q) :
    AtEntry m b u v D i I J P Q V H := by
  obtain ⟨r,s,hs,w⟩ := h.turn.next h.pos
  rcases le_or_gt (r*i+s*b) 0 with hd|hd
  · exact h.end_zero w rfl hd
  rcases w.limit.1.eq_or_lt with ht|ht
  · exact h.end_positive w hs rfl hd ht.symm hf
  obtain ⟨B,g,hl⟩ := h.strict w rfl hd ht
  have ho := h.keep_match rfl g hf
  have down : Descendants m r s (r*i+s*b) B I J P Q V H := by
    intro k z x y a t hz f
    exact f.all (g.child_match t ho)
  exact h.continue_strict rfl hs g down
termination_by (b,D.toNat)
decreasing_by exact h.smaller g hs rfl hl hz

/-- First control the powers of the low expression. If this gives
commutation with P, the same pair of polynomials also works for Q. -/
theorem Strict.both_powers (h : Strict m b r s d P Q B) (hh : d<(r+s)*b)
    (hl : ShortBoth m b r s d P Q V H) :
    ∃ I J, Outgoing m b r s d P (lower I P V H) ∧
      (laurentBracket P (lower I P V H)=0 → Outgoing m b r s d P (upper I J P Q H)) := by
  obtain ⟨I,J,hf⟩ := h.simultaneous hh
  have down : Descendants m r s d B I J P Q V H := by
    intro k z x y a t _ f
    exact f.all (h.child_match t hf)
  have ht := h.close down hl
  refine ⟨I,J,h.lower_powers down ht,?_⟩
  intro hj R G c n eq hw
  exact h.upper_powers down ht hj (h.bound_lower down ht hh hj) eq hw

end
end TruthMines.JacobianDoubleGap
