module

public import TruthMines.ModularSwitch.Defs

/-!
# Arbitrary accepting sets with a prime-power bottom and two primes at the top
-/

@[expose] public section

noncomputable section

namespace TruthMines.ModularSwitch

open Finset

/-- A finite exponential lower bound for every nonconstant weight test
modulo q. Here p and r are distinct primes, both coprime to q. The top
modulus is p^a r^b and the bottom modulus is p^c. -/
theorem modular_switch {p r a b c n N s q : ℕ} [Fact p.Prime] [Fact r.Prime]
    (hpr : p ≠ r) (hc : 1 ≤ c) (hq : 2 ≤ q) (hcop : Nat.Coprime q (p*r))
    (hn : copies (p^a) (p^c) * (N+q) ≤ n)
    (C : Bank n s (p^c)) (A : ZMod (p^a * r^b) → Bool) (R : ZMod q → Bool)
    (hR : ∃ u v, R u ≠ R v) (h : Computes C A R) :
    (p^c)^N ≤ q * (1+s*p^c)^((r^b-1) * tests (p^a) (p^c)) * (p^c-1)^N := by
  sorry

/-- The modulus-six case includes the six cyclic intervals. -/
theorem six_over_three {n N s q : ℕ} (hq : 2 ≤ q) (hcop : Nat.Coprime q 6)
    (hn : 13*(N+q) ≤ n) (C : Bank n s 3) (A : ZMod 6 → Bool) (R : ZMod q → Bool)
    (hR : ∃ u v, R u ≠ R v) (h : Computes C A R) :
    3^N ≤ q * (1+s*3)^715 * 2^N := by
  sorry


end TruthMines.ModularSwitch
