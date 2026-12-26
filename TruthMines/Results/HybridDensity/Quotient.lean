module

public import TruthMines.Results.HybridDensity.Statement.Character
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.RingTheory.Coprime.Lemmas

/-! # Character quotients at the product modulus -/

@[expose] public noncomputable section

namespace TruthMines.Results.HybridDensity

open DirichletCharacter
open scoped ComplexConjugate

instance (x : Twist) : NeZero x.q := ⟨x.pos.ne'⟩

def quotient (x y : Twist) : DirichletCharacter ℂ (x.q * y.q) :=
  x.χ.changeLevel (dvd_mul_right _ _) * (y.χ.changeLevel (dvd_mul_left _ _))⁻¹

theorem quotient_one_iff (x y : Twist) : quotient x y = 1 ↔ x = y := by
  rw [quotient, mul_inv_eq_one]
  constructor
  · rintro h
    have hc := congrArg conductor h
    rw [conductor_changeLevel, conductor_changeLevel, show x.χ.conductor = x.q from x.primitive,
      show y.χ.conductor = y.q from y.primitive] at hc
    rcases x with ⟨q, hq, χ, hx⟩
    rcases y with ⟨r, hr, ψ, hy⟩
    change q = r at hc
    subst r
    have : NeZero (q * q) := ⟨(Nat.mul_pos hq hq).ne'⟩
    have he : χ = ψ := changeLevel_injective (dvd_mul_right q q) h
    subst ψ
    rfl
  · rintro rfl
    rfl

private theorem quotient_integer (x y : Twist) (m : ℤ) :
    quotient x y m = x.χ m * conj (y.χ m) := by
  by_cases h : IsCoprime m ((x.q * y.q : ℕ) : ℤ)
  · rw [quotient, MulChar.mul_apply, ← MulChar.star_apply',
      changeLevel_eq_cast_of_dvd' x.χ _ h, changeLevel_eq_cast_of_dvd' y.χ _ h]
    rfl
  · rw [((quotient x y).apply_eq_zero_iff m).mpr h]
    rw [Nat.cast_mul, IsCoprime.mul_right_iff, not_and_or] at h
    rcases h with h | h
    · rw [(x.χ.apply_eq_zero_iff _).mpr h, zero_mul]
    · rw [(y.χ.apply_eq_zero_iff _).mpr h, map_zero, mul_zero]

theorem quotient_apply (x y : Twist) (n : ℕ) :
    quotient x y n = x.χ n * conj (y.χ n) := by
  simpa using quotient_integer x y n

end TruthMines.Results.HybridDensity

