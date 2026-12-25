module

public import TruthMines.Results.GiugaPrimalityConjecture.Statement
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Giuga's Primality Conjecture: Core Definitions and Fermat Primality Direction

**Giuga's Conjecture** (G. Giuga, *Ist. Lombardo Sci. Lett. Rend. Cl. Sci. Mat. Nat.* 83, 1950,
511–528) asks whether every integer `n ≥ 2` satisfying

`1 + ∑_{i=1}^{n-1} i^{n-1} ≡ 0 (mod n)`

must be prime. Equivalently, by Agoh (1995), `n * B_{n-1} ≡ -1 (mod n)` where `B_k` are the
Bernoulli numbers.

This module defines:
* `IsGiugaSum n`: `2 ≤ n ∧ n ∣ (1 + ∑ i ∈ Finset.range n, i ^ (n - 1))`
* `IsWeakGiuga n`: composite `n ≥ 2` with `∀ p ∈ n.primeFactors, p ∣ (n / p - 1)`
* `IsCarmichael n`: composite squarefree `n ≥ 2` with `∀ p ∈ n.primeFactors, (p - 1) ∣ (n - 1)`
* `IsGiugaCounterexample n`: composite `n` satisfying `IsGiugaSum n`
* `GiugaConjecture`: `∀ n : ℕ, IsGiugaSum n → n.Prime`

and proves the primality direction `Nat.Prime.isGiugaSum` via Fermat's Little Theorem in `ZMod p`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.GiugaPrimalityConjecture

/-- **Primality Direction (Fermat's Little Theorem)**: every prime `p` satisfies `IsGiugaSum p`. -/
theorem prime_isGiugaSum {p : ℕ} (hp : p.Prime) : IsGiugaSum p := by
  refine ⟨hp.two_le, ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  have hsum : (∑ i ∈ Finset.range p, (i : ZMod p) ^ (p - 1)) = (p - 1 : ℕ) := by
    have hsplit : Finset.range p = insert 0 ((Finset.range p).erase 0) :=
      (Finset.insert_erase (Finset.mem_range.mpr hp.pos)).symm
    rw [hsplit, Finset.sum_insert (Finset.notMem_erase 0 _)]
    have h0 : ((0 : ℕ) : ZMod p) ^ (p - 1) = 0 := by
      rw [Nat.cast_zero, zero_pow (Nat.sub_ne_zero_of_lt hp.one_lt)]
    rw [h0, zero_add]
    have hones : ∀ i ∈ (Finset.range p).erase 0, (i : ZMod p) ^ (p - 1) = 1 := by
      intro i hi
      have hne0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
      have hlt : i < p := Finset.mem_range.mp (Finset.mem_erase.mp hi).2
      have hcast_ne : (i : ZMod p) ≠ 0 := by
        intro hzero
        rw [ZMod.natCast_eq_zero_iff] at hzero
        exact hne0 (Nat.eq_zero_of_dvd_of_lt hzero hlt)
      exact ZMod.pow_card_sub_one_eq_one hcast_ne
    rw [Finset.sum_congr rfl hones, Finset.sum_const, Finset.card_erase_of_mem
      (Finset.mem_range.mpr hp.pos), Finset.card_range, nsmul_eq_mul, mul_one]
  rw [hsum]
  have hp1 : (1 : ZMod p) + ((p - 1 : ℕ) : ZMod p) = (p : ZMod p) := by
    simpa using congrArg (Nat.cast : ℕ → ZMod p) (Nat.add_sub_cancel' hp.one_lt.le)
  rw [hp1, ZMod.natCast_self]

end TruthMines.Results.GiugaPrimalityConjecture
