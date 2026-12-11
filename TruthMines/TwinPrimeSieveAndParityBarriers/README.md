# TwinPrimeSieveAndParityBarriers

Pure-kernel Lean 4 formalization of non-weakening arithmetic/combinatorial equivalences for the
Twin Prime Conjecture, narrow admissible `k`-tuples at the Polymath8b (`H(50) = 246`) and Stadlmann
(`H(49) = 240`) bounded-gap thresholds, the Polymath8b universal Lebesgue simplex variational
ceiling `M_d(F) ≤ d * log d / (d - 1)` with exact dimensional phase-transition barriers, and
two-dimensional Selberg twin-parity and spectral-trace off-diagonal barriers (`0 sorry`,
`0 native_decide`, standard three axioms `propext`, `Classical.choice`, `Quot.sound`).

## Module Structure

- **`ClementCongruenceAndAdmissibleTuples.lean`**:
  - **Euler–Sundaram Hyperbolic Composite-Grid Equivalence (`twinPrimeConjecture_iff_hyperbolicGrid`)**:
    proves that `(6m - 1, 6m + 1)` (`m ≥ 1`) is a twin prime pair if and only if `m` avoids the
    three quadratic hyperbolic progressions `6ab + a + b`, `6ab - a - b`, and `6ab + a - b`
    (`a, b ≥ 1`).
  - **Clement's Congruence Theorem (`clement_twin_prime_iff`, `twinPrimeConjecture_iff_clement_divisibility`)**:
    proves `IsTwinPrime n ↔ n * (n + 2) ∣ 4 * ((n - 1).factorial + 1) + n` for every `n ≥ 2`.
  - **Hardy–Littlewood Admissible Tuples & Minimal Diameters**:
    proves `isAdmissibleTuple_of_infinite_prime_translates`, uniqueness of `(3, 5, 7)` among
    `(p, p + 2, p + 4)` triplets (`prime_triplet_eq_three`), sharp minimal diameters `H(2) = 2`,
    `H(3) = 6`, `H(4) = 8`, `H(5) = 12` (`admissible_five_tuple_diameter_ge_twelve`), and
    omitted-residue certifications of narrow admissible `49`- and `50`-tuples of diameters `240`
    and `246` (`isAdmissibleTuple_narrowAdmissible49`, `isAdmissibleTuple_narrowAdmissible50`).
- **`MaynardTaoSimplexBarriers.lean`**:
  - **Polymath8b Universal Simplex Variational Bound (`maynardTaoRatio_le_polymath8bCeiling`)**:
    on the true `d`-dimensional Lebesgue simplex `Δ_d ⊂ ℝ^d`, proves
    `M_d(F) ≤ d * log d / (d - 1)` for every `d ≥ 2` and continuous `F` with `I_d(F) > 0`.
  - **Exact Phase-Transition Barriers**:
    proves monotonicity of `d * log d / (d - 1)` on `d ≥ 2` (`polymath8bCeiling_mono`) and the
    exact phase transitions `< 2 ↔ d ≤ 4` (Elliott–Halberstam limit `H(5) = 12`), `< 4 ↔ d ≤ 50`
    (ruling out standard simplex sieves under Bombieri–Vinogradov `ϑ ≤ 1/2` at both `d = 50`,
    `H(50) = 246` and `d = 49`, `H(49) = 240`), and `< 8 ↔ d ≤ 2972` (`3`-prime Bombieri–Vinogradov
    limit).
- **`SelbergParityAndTraceBarriers.lean`**:
  - **Two-Dimensional Selberg Twin-Parity Barriers**:
    proves `selberg_squared_sieve_twin_parity_indistinguishability`,
    `selberg_lower_sieve_nonpos_barrier`, and `selberg_upper_sieve_factor_two_barrier`.
  - **Spectral-Trace Off-Diagonal Blindness & Circularity**:
    proves `diagonal_spectrum_blind_to_twin_correlation` and
    `assumed_traceLimit_forces_twinPrimeConjecture`.
- **`Questions.lean`**:
  - Registers the three settled `@[open_question]` theorem suites and the open
    `TwinPrimeInfinitudeConjecture`.
