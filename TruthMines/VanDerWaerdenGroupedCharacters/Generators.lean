module

public import TruthMines.VanDerWaerdenSeventeen.Characters

/-!
# Primitive roots for the binary inputs

Use modular exponentiation for the order checks, including the test at
exponent 1,138,900,956.
-/

@[expose] public section

namespace TruthMines.VanDerWaerdenGroupedCharacters

open VanDerWaerdenSeventeen

private def power (p u : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1%p
  | n+1, e =>
    let x := power p u n (e/2)
    (x*x*(u^(e%2)))%p

private theorem power_eq (p u n e : ℕ) (h : e < 2^n) : power p u n e = u^e%p := by
  induction n generalizing e with
  | zero =>
    simp only [pow_zero] at h
    rw [show e = 0 by omega, power, pow_zero]
  | succ n ih =>
    rw [Nat.pow_succ] at h
    rw [power, ih _ (by omega), ← Nat.mod_mul_mod, ← Nat.mul_mod, Nat.mod_mul_mod, ← pow_add, ← pow_add,
      show e/2+e/2+e%2 = e by omega]

private theorem generator {p u : ℕ} (h : 0 < u ∧ u < p) (hp : p < 2^31)
    (e : power p u 31 (p-1) = 1)
    (test : (p-1).primeFactorsList.all (fun q => power p u 31 ((p-1)/q) != 1) = true) :
    Generator p u := by
  apply certify h
  · rwa [← power_eq p u 31 _ (by omega : p-1 < 2^31)]
  · refine List.all_eq_true.mpr fun q hq => ?_
    have le := Nat.div_le_self (p-1) q
    rw [← power_eq p u 31 _ (by omega : (p-1)/q < 2^31)]
    exact List.all_eq_true.mp test q hq

theorem generator_twenty_two : Generator 122954173 5 :=
  generator (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem generator_twenty_five : Generator 1138900957 2 :=
  generator (by decide) (by decide) (by decide +kernel) (by decide +kernel)

end TruthMines.VanDerWaerdenGroupedCharacters
