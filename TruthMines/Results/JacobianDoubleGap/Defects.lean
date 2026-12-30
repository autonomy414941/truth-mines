module

public import TruthMines.Results.JacobianDoubleGap.Matching

/-!
# Two numerator errors at the same vertex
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

def remainder₂ (P Q H : LaurentPolyY K) := cross P Q-H*pderivY P^3

def cut₂ (m : ℕ) (r s d : ℤ) := thirdLimit r s (3*(m*d-s))

/-- Both bounds are on the numerator, so they remain meaningful after
translation through any root. -/
structure Close (m : ℕ) (r s d : ℤ) (P Q V H : LaurentPolyY K) : Prop where
  first : Bound r s (m*d-s) (defect P Q V)
  second : Bound r s (cut₂ m r s d) (remainder₂ P Q H)

structure BelowBoth (m b : ℕ) (u v D : ℤ) (P Q V H : LaurentPolyY K) : Prop where
  first : Witness u v (2*(m*D-v)) (m*b-1) (defect P Q V)
  second : Witness u v (2*cut₂ m u v D) (3*(m*b-1)) (remainder₂ P Q H)

structure ShortBoth (m b : ℕ) (r s d : ℤ) (P Q V H : LaurentPolyY K) : Prop where
  first : Short r s (2*(m*d-s)) (m*b-1) (defect P Q V)
  second : Short r s (2*cut₂ m r s d) (3*(m*b-1)) (remainder₂ P Q H)

theorem turn_second (t : Turn r s u v z) (P Q H : LaurentPolyY K) :
    remainder₂ (t.f P) (t.f Q) (t.f H) = t.L^3*t.f (remainder₂ P Q H) := by
  simp only [remainder₂,turn_cross,t.dy,map_sub,map_mul,map_pow];ring

theorem cut_shift (t : Turn r s u v z) :
    3*(s-v)+cut₂ m r s d = cut₂ m u v d := by
  rw [cut₂,cut₂,thirdLimit,thirdLimit,t.sum]
  omega

theorem Close.turn (h : Close m r s d P Q V H) (t : Turn r s u v z) :
    Close m u v d (t.f P) (t.f Q) (t.f V) (t.f H) := by
  constructor
  · rw [t.defect_eq]
    exact (t.bl.mul (t.push h.first)).weaken (by omega)
  rw [turn_second]
  exact ((t.bl.pow 3).mul (t.push h.second)).weaken
    (by rw [Nat.cast_ofNat,cut_shift (d:=d) t])

theorem Close.below (h : Close m u v D P Q V H) :
    BelowBoth m b u v D P Q V H := by
  constructor
  · intro p hp hh
    have := h.first _ hp
    omega
  intro p hp hh
  have := h.second _ hp
  omega

theorem first_clear_error (hp : pderivY P≠0) (Q V : LaurentPolyY K) :
    inc (pderivY P)*(first P Q-inc V)=inc (defect P Q V) := by
  rw [mul_sub,first_clear hp,defect,map_sub,map_mul,mul_comm (inc V)]

theorem second_clear_error (hp : pderivY P≠0) (Q H : LaurentPolyY K) :
    inc (pderivY P^3)*(second P Q-inc H)=inc (remainder₂ P Q H) := by
  rw [mul_sub,map_pow,second_clear hp,remainder₂,map_sub,map_mul,map_pow,mul_comm (inc H)]

theorem small_delta (ht : Sharp r s (m*d-s) (pderivY P))
    (hh : Bound r s (cut₂ m r s d) (remainder₂ P Q H)) :
    Small r s 0 (second P Q-inc H) :=
  ⟨_,_,_,ht.pow 3,second_clear_error ht.ne _ _,hh.weaken
    (by rw [Nat.cast_ofNat,add_zero];exact thirdLimit_le _ _ _)⟩

end
end TruthMines.JacobianDoubleGap
