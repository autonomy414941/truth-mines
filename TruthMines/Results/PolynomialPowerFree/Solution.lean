module

public import TruthMines.Results.PolynomialPowerFree.Statement
import TruthMines.Core.NumberTheory.PowerFree.BelyiDivisors

/-!
# Proofs for Power-Free Values of Arbitrary Separable Integer Polynomials

For fixed `k ≥ 2` the error is `O(N^(1/k + ε))`. More strongly, the absolute discrepancies in the
counts of `m^k`-divisibility satisfy this bound after summation over all `m`. The reusable Belyi
two-fibre pullback, divisor-excess moment bounds, and periodic Euler-product sieve live in
`TruthMines.Core.NumberTheory.PowerFree`.
-/

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree
open scoped Classical

namespace TruthMines.Results.PolynomialPowerFree

public theorem power_distribution : Claim.power_distribution := by
  intro F k hF hk σ ε hσ hσ' he
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  push_cast at hσ'
  exact distribution_of_weighted hF.ne_zero (power_divisors hF) (by omega) hσ (by linarith) he

public theorem local_density : Claim.local_density := by
  intro F k hF hk
  exact ⟨product_limit (frequencies hF hk), density_pos_iff (frequencies hF hk)⟩

public theorem power_free : Claim.power_free := by
  intro F k hF hk ε he
  have hh : (2 : ℝ) ≤ k := by exact_mod_cast hk
  exact count_of_distribution (frequencies hF hk)
    (power_distribution hF hk le_rfl (by linarith) he)

public theorem squarefree_values : Claim.squarefree_values := by
  intro F hF ε he
  simpa only [count, free_two, value, Int.squarefree_natAbs, Nat.cast_ofNat] using
    power_free (F := F) hF (le_refl 2) he

end TruthMines.Results.PolynomialPowerFree
