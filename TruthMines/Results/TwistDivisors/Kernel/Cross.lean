module

public import TruthMines.Results.TwistDivisors.Kernel.Definition

/-! # The pole criterion at the product modulus, including common ramification -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.TwistDivisors.Cross

open TruthMines.Results.HybridDensity
open Complex Filter Set Topology
open scoped ComplexConjugate

open DirichletCharacter

def quotient (i j : Twist) : DirichletCharacter ℂ (i.q * j.q) :=
  changeLevel (dvd_mul_right _ _) i.χ / changeLevel (dvd_mul_left _ _) j.χ

theorem principal (i j : Twist) : quotient i j = 1 ↔ i = j := by
  let : NeZero (i.q * j.q) := ⟨mul_ne_zero i.pos.ne' j.pos.ne'⟩
  rw [quotient, div_eq_one]
  refine ⟨fun e => ?_, by rintro rfl; rfl⟩
  have eq : i.q = j.q := by
    have h := congrArg conductor e
    rwa [conductor_changeLevel, conductor_changeLevel, i.primitive, j.primitive] at h
  rcases i with ⟨r, hp, χ, hχ⟩
  rcases j with ⟨s, hq, ψ, hψ⟩
  change r = s at eq
  subst s
  have : χ = ψ := changeLevel_injective (dvd_mul_right r r) e
  cases this
  rfl

lemma inflate {q : ℕ} (χ : DirichletCharacter ℂ q) {m : ℕ} (hm : q ∣ m)
    {a : ℕ} (ha : IsUnit (a : ZMod m)) : changeLevel hm χ a = χ a := by
  simpa only [IsUnit.unit_spec, ZMod.cast_natCast hm] using
    changeLevel_eq_cast_of_dvd χ hm ha.unit

theorem value (i j : Twist) (a : ℕ) :
    quotient i j a = i.χ a * conj (j.χ a) := by
  by_cases hu : IsUnit (a : ZMod (i.q * j.q))
  · rw [quotient, div_eq_mul_inv, MulChar.mul_apply, ← MulChar.star_apply',
      inflate _ _ hu, inflate _ _ hu, Complex.star_def]
  rw [MulChar.map_nonunit _ hu]
  rw [ZMod.isUnit_iff_coprime, Nat.coprime_mul_iff_right] at hu
  rcases not_and_or.mp hu with h|h
  · rw [MulChar.map_nonunit i.χ (mt (ZMod.isUnit_iff_coprime _ _).mp h), zero_mul]
  · rw [MulChar.map_nonunit j.χ (mt (ZMod.isUnit_iff_coprime _ _).mp h), map_zero, mul_zero]

end TruthMines.Results.TwistDivisors.Cross
