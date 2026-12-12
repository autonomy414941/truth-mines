# Collatz Conjecture: Dual-Polarity Refutation of One-Bit Orbit Mixing, Valuation-Reserve Repair, and Paradoxical Dyadic Collapse

Pure-kernel Lean 4 formalization of new structural results on the Collatz (`3n + 1`) conjecture,
uniting and testing two recent 2026 frameworks:
Edward Y. Chang's *A Structural Reduction of the Collatz Conjecture to One-Bit Orbit Mixing*
(`arXiv:2603.25753v1`, March 2026) and Olivier Rozier and Claude Terracol's *Paradoxical behavior
in Collatz sequences* (*Discrete Mathematics* 349, 115167, 2026; `arXiv:2502.00948v5`).

## Main Contributions

1. **All-Depth Map Balance Theorem with Exact Parity Alternation
   (`MapBalanceAndModThirtyTwoBottleneck.lean`)**:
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
     `minExp ≤ expA < minExp + 2 * 3^(k - 1)` (`exists_twoSided_pow_two_linear_mod_three_pow`,
     building on `exists_large_pow_two_linear_mod_three_pow`) and the modular resonance
     `16^k ≡ 27^k (mod 11)`, we construct two explicit infinite families of genuinely convergent
     odd starting integers exceeding any prescribed lower bound `minStart` (including `2^68`) with
     arbitrarily many dominant burst-ending times `m ≥ minBurstEnds` whose Syracuse orbits reach `1`:
     - `exists_convergent_all_twentyFive_burstEnd_orbit`: **100% of burst-ending iterates satisfy
       `n_t ≡ 25 (mod 32)`** (empirical `9 mod 32` fraction `0 / m = 0`, with terminal exponent
       `expA` chosen in `[max (4m + 4) (2 * 3^(2m)), max (4m + 4) (2 * 3^(2m)) + 2 * 3^(2m))`);
     - `exists_convergent_all_nine_burstEnd_orbit`: **100% of burst-ending iterates satisfy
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
3. **One-Sided Multiplicative Accumulation Below `1`, Equivalent Bounded-Horizon Formulation of
   Rozier–Terracol Collapse, Five-Way Collatz Equivalence, and Global Paradoxical Thresholds
   (`ParadoxicalCollapseAndEquivalences.lean`)**:
   - Proves the permanent first-odd-step drift-excess lower bound
     `odd_firstStep_drift_excess_lower_bound` and the sharp universal accelerated-Collatz affine
     envelope `accelCollatz_sharp_affine_upper_bound`, yielding the explicit paradoxical start bound
     `(2^steps - 3^q) * start ≤ 2^(steps - q) * (3^q - 2^q)` (`paradoxical_start_upper_bound`) and
     the exponential start ceiling `start ≤ 3^steps` (`paradoxical_start_le_pow_three`).
   - Proves one-sided multiplicative accumulation of `3^oddSteps / 2^totalSteps` at `1` from below
     (`marginM / (marginM + 1) ≤ 3^oddSteps / 2^totalSteps < 1` for every `marginM ≥ 1` and
     `oddSteps ≥ minOddSteps`) entirely in Peano `ℕ` arithmetic without real analysis or logarithms
     (`exists_arbitrarily_large_pow_three_just_below_pow_two`).
   - Proves Rozier–Terracol Theorem 3.2 (`infinite_paradoxicalTrajectories_of_infiniteStoppingTime`),
     proves that uniform boundedness of paradoxical trajectory lengths `steps` is **equivalent** to
     Rozier–Terracol's finiteness of paradoxical pairs `(start, steps)`
     (`bounded_paradoxical_horizon_iff_finite_paradoxicalTrajectories`, since `steps ≤ H` forces
     `start ≤ 3^H`), and establishes Rozier–Terracol Corollary 3.3 under either equivalent
     formulation (`collatzConjecture_of_bounded_paradoxical_length`,
     `collatzConjecture_of_finite_paradoxicalTrajectories`).
   - Proves the five-way structural equivalence `collatzConjecture_fiveWay_equivalence` and three
     unconditional global paradoxical thresholds: sharp minimum paradoxical length `steps = 8`
     (`not_isParadoxicalAccelTrajectory_lt_eight`), complete length-`8` census
     `{7, 9, 18, 19, 25}` (`isParadoxicalAccelTrajectory_eight_iff`), and all-horizon exclusion of
     paradoxical trajectories with `≤ 4` odd steps
     (`not_isParadoxicalAccelTrajectory_of_oddCount_le_four`).

## Modules

- `Defs.lean`: Elementary `2`-adic valuation and odd-part factorization, standard / accelerated /
  Syracuse Collatz orbit and convergence equivalences, burst–gap and paradoxical-trajectory
  predicates, and the exact `K`-step Syracuse affine remainder identity and two-sided sandwich.
- `MapBalanceAndModThirtyTwoBottleneck.lean`: Dominant `1 (mod 8)` mod-`32` bottleneck, `+ 2^depth`
  lift invariance, boundary residue characterization, and the all-depth Map Balance Theorem with
  parity alternation (`depth ≥ 5`).
- `OneBitMixingRefutationAndTailRepair.lean`: Two-sided `3`-adic Hensel lifting of `2^exp`,
  dual-polarity convergent disproof of Chang's Open Problem 5.9 Eq. (16), valuation-reserve horizon
  equivalence, and floor-sustained Diophantine upper aperture and mean-halving collapse.
- `ParadoxicalCollapseAndEquivalences.lean`: Drift-excess lower bound, sharp accelerated-Collatz
  affine envelope and `start ≤ 3^steps` bound, pure-`ℕ` one-sided accumulation at `1` from below,
  Rozier–Terracol Theorem 3.2 and equivalent bounded-horizon / finiteness Corollary 3.3, five-way
  Collatz equivalence, and global small-parameter paradoxical thresholds (`steps ≥ 8`, length-`8`
  census, and `q ≥ 5`).
- `Questions.lean`: `#frontier` registrations of the open Collatz and paradoxical-finiteness
  questions, the refuted Chang One-Bit Orbit-Mixing Open Problem, and the four settled structural
  theorems.

## References

- Edward Y. Chang, *A Structural Reduction of the Collatz Conjecture to One-Bit Orbit Mixing*,
  `arXiv:2603.25753v1` (March 2026).
- Olivier Rozier and Claude Terracol, *Paradoxical behavior in Collatz sequences*, *Discrete
  Mathematics* 349, 115167 (2026), `arXiv:2502.00948v5`.
- Riho Terras, *A stopping time problem on the positive integers*, *Acta Arithmetica* 30 (1976),
  241–252.
- Terence Tao, *Almost all orbits of the Collatz map attain almost bounded values*, *Forum of
  Mathematics, Pi* 10, e12 (2022), `arXiv:1909.03562`.
