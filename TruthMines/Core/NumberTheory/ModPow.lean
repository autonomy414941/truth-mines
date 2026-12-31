module

public import Mathlib.Data.ZMod.Basic

/-!
# Fuel-Bounded Binary Modular Exponentiation

Reusable pure-kernel `O(log e)` binary modular exponentiation `modPowNat m u fuel e` computing
`u ^ e % m` for `e < 2 ^ fuel` without intermediate bignum blowup or `WellFounded.fix` overhead,
together with `ℕ`-remainder (`modPowNat_eq`) and `ZMod m` (`modPowNat_cast_zmod`) bridges.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory

/-- Fast structurally recursive `O(log e)` binary modular exponentiation `u ^ e % m` bounded by
`fuel` bits, short-circuiting as soon as `e = 0`. -/
def modPowNat (m u : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | n + 1, e =>
    if e = 0 then 1 % m
    else
      let x := modPowNat m u n (e / 2)
      (x * x * (u ^ (e % 2))) % m

/-- Correctness of `modPowNat`: whenever `e < 2 ^ fuel`, `modPowNat m u fuel e = u ^ e % m`. -/
theorem modPowNat_eq (m u fuel e : ℕ) (h : e < 2 ^ fuel) :
    modPowNat m u fuel e = u ^ e % m := by
  induction fuel generalizing e with
  | zero =>
    simp only [pow_zero] at h
    have he : e = 0 := by omega
    subst he
    simp [modPowNat]
  | succ n ih =>
    rw [Nat.pow_succ] at h
    unfold modPowNat
    split_ifs with he0
    · subst he0; simp
    · have hdiv : e / 2 < 2 ^ n := by omega
      rw [ih (e / 2) hdiv]
      rw [← Nat.mod_mul_mod, ← Nat.mul_mod, Nat.mod_mul_mod, ← pow_add, ← pow_add]
      have hsplit : e / 2 + e / 2 + e % 2 = e := by omega
      rw [hsplit]

/-- `ZMod m` cast form of `modPowNat_eq` for `e < 2 ^ fuel`. -/
theorem modPowNat_cast_zmod (m u fuel e : ℕ) (h : e < 2 ^ fuel) :
    (modPowNat m u fuel e : ZMod m) = (u : ZMod m) ^ e := by
  rw [modPowNat_eq m u fuel e h, ZMod.natCast_mod, Nat.cast_pow]

end TruthMines.Core.NumberTheory
