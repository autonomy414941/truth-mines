# Collatz burst mixing, map balance, and the valuation-reserve criterion

The Lean proofs refute Edward Y. Chang’s one-bit orbit-mixing conjecture for
convergent odd starts. The map balances residue classes at every depth from 5
onward, yet individual orbits can realize either extreme. The repaired criterion
tracks all halvings, including those in the final step to 1.

## Main Contributions

1. **All-Depth Map Balance Theorem with Exact Parity Alternation
   (`MapBalanceAndMod32Bottleneck.lean`)**:
   - Proves the dominant `n ≡ 1 (mod 8)` mod-`32` bit-`4` bottleneck (`dominantClass_gap_dichotomy`):
     among dominant burst-ending odd integers, `n ≡ 25 (mod 32)` maps in one Syracuse step to a
     short-regime gap start `syracuseStep n ≡ 3 (mod 8)`, whereas `n ≡ 9 (mod 32)` maps to a
     long-regime gap start `syracuseStep n ≡ 7 (mod 8)`.
   - Proves exact `+ 2^depth` lift invariance (`burstEnd_lift_invariance`), identifies the unique
     undetermined boundary residue modulo `2^depth` (`unique_boundary_gapBurst`), and establishes
     Chang's Theorem 4.2 at **every** depth `depth ≥ 5` together with its exact parity alternation
     (`mapBalance_all_depths`): the `2^(depth - 3) - 1` depth-determined gap-producing burst
     residues split with discrepancy `1`, favoring `3 (mod 8)` at odd depths and `7 (mod 8)` at
     even depths.
2. **Unconditional Dual-Polarity Disproof of Chang's March 2026 Open Problem 5.9 Eq. (16) and
   Exact Valuation-Reserve Repair (`OneBitMixingRefutationAndTailRepair.lean`)**:
   - Chang (§5.9 Open Problem Eq. 16 & Remark 5.17) posed as the sole remaining obstacle to the
     Collatz conjecture proving uniform bit-`4` balance within some margin `δ < 1/2` of `1/2` along
     dominant `n_t ≡ 1 (mod 8)` burst-ending times for all convergent odd starting integers
     `n₀ > 2^68`.
   - Using two-sided `3`-adic primitive-root Hensel lifting within a single canonical period
     `minExp ≤ expA < minExp + 2 * 3^(k - 1)` (`exists_twoSided_pow_two_linear_mod_3_pow`,
     building on `exists_large_pow_two_linear_mod_3_pow`) and the modular resonance
     `16^k ≡ 27^k (mod 11)`, we construct two explicit infinite families of genuinely convergent
     odd starting integers exceeding any prescribed lower bound `minStart` (including `2^68`) with
     arbitrarily many dominant burst-ending times `m ≥ minBurstEnds` whose Syracuse orbits reach `1`:
     - `exists_convergent_all_25_burstEnd_orbit`: **100% of burst-ending iterates satisfy
       `n_t ≡ 25 (mod 32)`** (empirical `9 mod 32` fraction `0 / m = 0`, with terminal exponent
       `expA` chosen in `[max (4m + 4) (2 * 3^(2m)), max (4m + 4) (2 * 3^(2m)) + 2 * 3^(2m))`);
     - `exists_convergent_all_9_burstEnd_orbit`: **100% of burst-ending iterates satisfy
       `n_t ≡ 9 (mod 32)`** (empirical `9 mod 32` fraction `m / m = 1`, with terminal exponent
       `expA` chosen in `[max (6m + 8) (2 * 3^(3m)), max (6m + 8) (2 * 3^(3m)) + 2 * 3^(3m))`).
     Consequently `not_changOneBitBurstEndBalanceStatement` refutes Open Problem 5.9 Eq. (16) for
     every rational margin `δ < 1/2`.
   - Diagnoses why finite-orbit bit-`4` mixing fails (a single terminal `2`-adic valuation spike
     `3 n_K + 1 = 2^(expA + 2)` supplies `expA + 2` halvings in one step—bracketed in
     `[2 * 3^(K - 1), max (...) + 2 * 3^(K - 1))` for `K = 2m + 1` or `3m + 1`—without a
     burst-ending transition) and repairs the reduction into an exact equivalence
     (`collatzConjecture_iff_eventualSupercriticalHalvingWindow`), complemented by the
     floor-sustained Diophantine upper aperture (`floorSustained_syracuse_upper_aperture`) and
     mean-halving collapse (`floorSustained_double_halving_collapses_to_one`: `V_K(n) ≥ 2 K` along
     a floor-sustained window forces `n = 1`).

## Modules

- `Defs.lean`: Elementary `2`-adic valuation and odd-part factorization, standard / accelerated /
  Syracuse Collatz orbit and convergence equivalences, burst–gap and paradoxical-trajectory
  predicates, and the exact `K`-step Syracuse affine remainder identity and two-sided sandwich.
- `MapBalanceAndMod32Bottleneck.lean`: Dominant `1 (mod 8)` mod-`32` bottleneck, `+ 2^depth`
  lift invariance, boundary residue characterization, and the all-depth Map Balance Theorem with
  parity alternation (`depth ≥ 5`).
- `OneBitMixingRefutationAndTailRepair.lean`: Two-sided `3`-adic Hensel lifting of `2^exp`,
  dual-polarity convergent disproof of Chang's Open Problem 5.9 Eq. (16), valuation-reserve horizon
  equivalence, and floor-sustained Diophantine upper aperture and mean-halving collapse.
- `Statement.lean`: Public definitions and the three headline `Claim.*` propositions.
- `Solution.lean`: Kernel-checked proofs of all three headline claims.

## Open Questions (Retired Legacy Declarations)

Two unproved open-question propositions from the retired `Questions.lean` workflow are omitted from `Statement.lean`:
- `CollatzGlobalConvergenceQuestion`: every positive integer `n ≥ 1` reaches `1` under `standardCollatz`.
- `RozierTerracolParadoxicalFinitenessQuestion`: finiteness of `{p : ℕ × ℕ | IsParadoxicalAccelTrajectory p.1 p.2}`.

## References

- Edward Y. Chang, *A Structural Reduction of the Collatz Conjecture to One-Bit Orbit Mixing*,
  `arXiv:2603.25753v1` (March 2026).
- Olivier Rozier and Claude Terracol, *Paradoxical behavior in Collatz sequences*, *Discrete
  Mathematics* 349, 115167 (2026), `arXiv:2502.00948v5`.
