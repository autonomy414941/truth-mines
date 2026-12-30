module

public import TruthMines.Results.JacobianDoubleGap.FiberBounds
public import TruthMines.Results.JacobianDoubleGap.Positive

/-!
# Order of the two quotient estimates in the tree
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

/-- Once the two low-exponent tests hold, both numerator errors are
controlled and the first polynomial has bounded powers on each fiber.
Only after its bracket vanishes do we use the last two fields. -/
structure Consequences (m b : ℕ) (u v D i : ℤ) (I J : Polynomial K)
    (P Q V H : LaurentPolyY K) : Prop where
  close : Close m u v D P Q V H
  lo : Incoming m b u v D P (lower I P V H)
  exclude : i<b → laurentBracket P (lower I P V H)=0 →
    ∀ {j}, Anchor m 0 b u v D j (lower I P V H) → False
  hi : laurentBracket P (lower I P V H)=0 → Bound u v 0 (lower I P V H) →
    Incoming m b u v D P (upper I J P Q H)

/-- Control of the quotient by T cubed is independent of V. Thus the
two possible low-exponent witnesses need not occur at the same root. -/
structure AtEntry (m b : ℕ) (u v D i : ℤ) (I J : Polynomial K)
    (P Q V H : LaurentPolyY K) : Prop where
  second : Witness u v (2*cut₂ m u v D) (3*(m*b-1)) (remainder₂ P Q H) →
    Bound u v (cut₂ m u v D) (remainder₂ P Q H)
  both : BelowBoth m b u v D P Q V H → Consequences m b u v D i I J P Q V H

def Descendants (m : ℕ) (r s d : ℤ) (B I J : Polynomial K)
    (P Q V H : LaurentPolyY K) : Prop :=
  ∀ {k z u v i} (t : Turn r s u v z), B.rootMultiplicity z=k →
    Entry m k u v d i (t.f P) (t.f Q) →
    AtEntry m k u v d i I J (t.f P) (t.f Q) (t.f V) (t.f H)

variable [CharZero K] [IsAlgClosed K]

theorem Strict.close_second (h : Strict m b r s d P Q B)
    (down : Descendants m r s d B I J P Q V H)
    (hl : Short r s (2*cut₂ m r s d) (3*(m*b-1)) (remainder₂ P Q H)) :
    Bound r s (cut₂ m r s d) (remainder₂ P Q H) := by
  apply h.ascend (second_clear_error h.first_den.ne _ _) h.hsecond
  · intro w hw
    rw [cut₂,thirdLimit] at hw
    rw [Nat.cast_ofNat]
    have := h.margin
    have := h.md
    omega
  · rw [Nat.cast_ofNat];exact hl
  intro k z u v a t hz g hh
  simp only [Nat.cast_ofNat,cut_shift (m:=m) (d:=d) t,← turn_second] at hh ⊢
  exact (down t hz g).second hh

theorem Strict.close (h : Strict m b r s d P Q B) (down : Descendants m r s d B I J P Q V H)
    (hl : ShortBoth m b r s d P Q V H) : Close m r s d P Q V H := by
  have h₂ := h.close_second down hl.second
  refine ⟨?_,h₂⟩
  apply h.ascend (n:=1) (by rw [pow_one];exact first_clear_error h.first_den.ne Q V) h.hfirst
  · intro w hw
    rw [Nat.cast_one,one_mul]
    have := h.margin
    have := h.md
    omega
  · rw [Nat.cast_one,one_mul];exact hl.first
  intro k z u v a t hz g hh
  simp only [Nat.cast_one,one_mul,pow_one,← t.defect_eq,
    show s-v+(m*d-s)=m*d-v by omega] at hh ⊢
  have hv : Bound u v (cut₂ m u v d) (remainder₂ (t.f P) (t.f Q) (t.f H)) := by
    rw [turn_second,← cut_shift (m:=m) (d:=d) t]
    exact ((t.bl.pow 3).mul (t.push h₂)).weaken (by rw [Nat.cast_ofNat])
  exact ((down t hz g).both ⟨hh,fun p hp hx => by have := hv _ hp;omega⟩).close.first

end
end TruthMines.JacobianDoubleGap
