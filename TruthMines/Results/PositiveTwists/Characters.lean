module

public import TruthMines.Results.PositiveTwists.Statement
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import Mathlib.GroupTheory.Perm.Cycle.Type

/-! # An order two character of the excluded conductor and its unramified signs -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.PositiveTwists

open Filter Topology Set MeasureTheory
open scoped ComplexConjugate

variable {ℓ p : Nat.Primes} {q r m : ℕ}

instance prime_ne_zero (ℓ : Nat.Primes) : NeZero ℓ.val := ⟨ℓ.property.ne_zero⟩

theorem inverse_value (χ : DirichletCharacter ℂ q) (a : ZMod q) :
    χ⁻¹ a = conj (χ a) := by
  rw [MulChar.inv_apply_eq_inv']
  by_cases h : IsUnit a
  · have hn : ‖χ a‖ = 1 := χ.unit_norm_eq_one h.unit
    exact inv_eq_of_mul_eq_one_right (by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn, one_pow, Complex.ofReal_one])
  · rw [χ.map_nonunit h, inv_zero, map_zero]

theorem coprime_primes (hne : p ≠ ℓ) : p.val.Coprime ℓ.val :=
  (Nat.coprime_primes p.property ℓ.property).mpr (fun he => hne (Subtype.ext he))

structure Quadratic (ℓ : Nat.Primes) where
  χ : DirichletCharacter ℂ ℓ.val
  prim : χ.IsPrimitive
  sq : χ^2 = 1

theorem quadratic_exists (h : 2 < ℓ.val) : Nonempty (Quadratic ℓ) := by
  have hd : 2 ∣ Nat.card (DirichletCharacter ℂ ℓ.val) := by
    rw [DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
    exact (even_iff_two_dvd.mp (Nat.totient_even h))
  obtain ⟨χ,hχ⟩ := exists_prime_orderOf_dvd_card' 2 hd
  have hn : χ ≠ 1 := by
    intro he
    rw [he, orderOf_one] at hχ
    omega
  have hq := ℓ.property.dvd_iff_eq (mt DirichletCharacter.eq_one_iff_conductor_eq_one.mpr hn)
  exact ⟨χ, (hq.mp χ.conductor_dvd_level).symm, hχ ▸ pow_orderOf_eq_one χ⟩

namespace Quadratic

variable (Q : Quadratic ℓ)

theorem inv : Q.χ⁻¹ = Q.χ := inv_eq_of_mul_eq_one_right (by rw [← pow_two, Q.sq])

theorem own : Q.χ ℓ.val = 0 :=
  Q.χ.map_nonunit (by
    rw [ZMod.isUnit_iff_coprime, Nat.coprime_self]
    exact ℓ.property.ne_one)

theorem real (a : ZMod ℓ.val) : conj (Q.χ a) = Q.χ a := by
  rw [← inverse_value, Q.inv]

def sign (p : Nat.Primes) := if p = ℓ then (1:ℂ) else Q.χ p.val

theorem at_good (hp : p ≠ ℓ) : Q.sign p = Q.χ p.val := ite_eq_right hp

theorem signs (p : Nat.Primes) : Q.sign p = 1 ∨ Q.sign p = -1 := by
  by_cases hp : p = ℓ
  · exact Or.inl (ite_eq_left hp)
  have hu := (ZMod.isUnit_iff_coprime _ _).mpr (coprime_primes hp)
  have he : Q.χ p.val ^ 2 = 1 := by
    rw [pow_two, ← MulChar.mul_apply, ← pow_two, Q.sq, MulChar.one_apply hu]
  rw [Q.at_good hp]
  exact sq_eq_one_iff.mp he

theorem sign_square (p : Nat.Primes) : Q.sign p ^ 2 = 1 := sq_eq_one_iff.mpr (Q.signs p)

theorem sign_real (p : Nat.Primes) : conj (Q.sign p) = Q.sign p := by
  rcases Q.signs p with h|h <;> simp [h]

theorem sign_unit (p : Nat.Primes) : ‖Q.sign p‖ = 1 := by
  rcases Q.signs p with h|h <;> simp [h]

end Quadratic

end TruthMines.Results.PositiveTwists
