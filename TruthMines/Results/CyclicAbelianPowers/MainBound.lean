module

public import TruthMines.Results.CyclicAbelianPowers.UniversalCertificates

/-!
# Binary Cyclic Abelian Power Avoidance Threshold: `5 ≤ 𝒜(2) ≤ 6`

Combines the small-length SWAR pure-kernel verification (`1 ≤ n ≤ 279`, `Construction.lean`),
the asymptotic structural reduction and universal factor-memoized shift-cover certificates
(`n ≥ 280`, `StructuralReduction.lean` and `UniversalCertificates.lean`), and the length-`8`
obstruction for abelian `4`-powers (`PeriodReflection.lean`) to establish:

- `exists_binary_cyclic_abelian_six_avoiding`: for every `n ≥ 1`, there exists `w : List (Fin 2)`
  of length `n` avoiding abelian `6`-powers cyclically.
- `allLengthsAvoidAbelianPowersCyclically_two_six`: `AllLengthsAvoidAbelianPowersCyclically 2 6`.
- `cyclicAbelianPowerThreshold_two_bounds`: `5 ≤ cyclicAbelianPowerThreshold 2 ∧
  cyclicAbelianPowerThreshold 2 ≤ 6`, lowering the best-known upper bound `𝒜(2) ≤ 8` of
  Jarkko Peltomäki and Markus A. Whiteland (*Advances in Applied Mathematics* **121** (2020),
  102095, `arXiv:2006.06307`) by two steps.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.CyclicAbelianPowers

/-- For every length `n ≥ 1`, there exists a binary word `w : List (Fin 2)` of length `n`
avoiding abelian `6`-powers cyclically. -/
theorem exists_binary_cyclic_abelian_six_avoiding (n : Nat) (hn : 1 ≤ n) :
    ∃ w : List (Fin 2), w.length = n ∧ AvoidsAbelianPowersCyclically 6 w := by
  by_cases hlt : n < 280
  · exact exists_cyclic_six_avoiding_of_lt_280 n hn hlt
  · exact exists_cyclic_six_avoiding_of_ge_280 (by omega)

/-- Binary words of every length `n ≥ 1` avoid abelian `6`-powers cyclically. -/
theorem allLengthsAvoidAbelianPowersCyclically_two_six :
    AllLengthsAvoidAbelianPowersCyclically 2 6 :=
  ⟨by decide, exists_binary_cyclic_abelian_six_avoiding⟩

/-- The binary cyclic abelian power avoidance threshold `𝒜(2)` satisfies `5 ≤ 𝒜(2) ≤ 6`
(improving the Peltomäki–Whiteland bound `5 ≤ 𝒜(2) ≤ 8`). -/
theorem cyclicAbelianPowerThreshold_two_bounds :
    5 ≤ cyclicAbelianPowerThreshold 2 ∧ cyclicAbelianPowerThreshold 2 ≤ 6 := by
  unfold cyclicAbelianPowerThreshold
  refine ⟨?_, Nat.sInf_le allLengthsAvoidAbelianPowersCyclically_two_six⟩
  by_contra hlt
  have hmem : AllLengthsAvoidAbelianPowersCyclically 2
      (sInf { N : Nat | AllLengthsAvoidAbelianPowersCyclically 2 N }) :=
    @Nat.sInf_mem { N : Nat | AllLengthsAvoidAbelianPowersCyclically 2 N }
      ⟨6, allLengthsAvoidAbelianPowersCyclically_two_six⟩
  exact not_allLengthsAvoid_two_of_lt_five (by omega) hmem

end TruthMines.Results.CyclicAbelianPowers
