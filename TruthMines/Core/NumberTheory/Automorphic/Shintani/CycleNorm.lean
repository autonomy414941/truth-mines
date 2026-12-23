module

public import TruthMines.Core.NumberTheory.Automorphic.Shintani.GroupLayer

/-! # Concatenation and repetition of the ordered Frobenius norm -/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Shintani

variable {G : Type*} [Group G]

/-- Concatenation of successive Frobenius products with their correct
twist on the second block. -/
theorem twistedNorm_add (F : MulAut G) (x : G) (a b : ℕ) :
    twistedNorm F (a + b) x = twistedNorm F a x * (F ^ a) (twistedNorm F b x) := by
  induction b with
  | zero => simp [twistedNorm]
  | succ b hb =>
    change twistedNorm F (a + b) x * (F ^ (a + b)) x =
      twistedNorm F a x * (F ^ a) (twistedNorm F b x * (F ^ b) x)
    rw [hb, map_mul, pow_add, MulAut.mul_apply, mul_assoc]

/-- A Frobenius power fixing the matrix fixes each of its twisted
products. -/
theorem twistedNorm_fixed (F : MulAut G) (x : G) (a b : ℕ) (hx : (F ^ a) x = x) :
    (F ^ a) (twistedNorm F b x) = twistedNorm F b x := by
  induction b with
  | zero => simp [twistedNorm]
  | succ b hb =>
    have hComm : (F ^ a) ((F ^ b) x) = (F ^ b) ((F ^ a) x) :=
      congrArg (fun H : MulAut G ↦ H x) ((Commute.refl F).pow_pow a b).eq
    rw [twistedNorm, map_mul, hb, hComm, hx]

/-- If Frobenius to the a-th power fixes x, a longer cyclic norm is a
power of its first a-term block. -/
theorem twistedNorm_mul_of_period (F : MulAut G) (x : G) (a b : ℕ)
    (hx : (F ^ a) x = x) : twistedNorm F (a * b) x = (twistedNorm F a x) ^ b := by
  induction b with
  | zero => simp [twistedNorm]
  | succ b hb =>
    rw [Nat.mul_succ, twistedNorm_add, hb, pow_succ, pow_mul,
      apply_pow_of_fixed (F ^ a) (twistedNorm_fixed F x a a hx) b]

end TruthMines.Core.NumberTheory.Automorphic.Shintani
