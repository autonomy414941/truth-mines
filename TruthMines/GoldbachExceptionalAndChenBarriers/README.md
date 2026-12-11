# `TruthMines.GoldbachExceptionalAndChenBarriers`

Pure-kernel Lean 4 non-weakening reductions, analytic-exponent phase transitions, and sieve
obstructions for the **strong (binary) Goldbach conjecture** (`goldbach-conjecture`):

- **`CoprimeSieveAndSingularSeries.lean`**: Exact Eratosthenes–Goldbach coprime reflection bound
  `#(nonGoldbachCandidatePrimes N) ≤ ∑_{q ∈ sieveWitnessPrimes N} ⌊(2N - 3 - q) / (2q)⌋`,
  unconditional Goldbach sufficiency criterion, zero-obstruction primorial divisibility corollary,
  and Hardy–Littlewood odd-prime singular-series multiplier minimization at powers of `2`.
- **`CircleBesselAndParsevalFloor.lean`**: Proper-prime-power isolation on Goldbach exceptions,
  finite-measure Bessel–Parseval cardinality and difference-of-squares bounds, dyadic telescoping,
  and the `X / P > √(2X)` square-root minor-arc floor under pairwise-disjoint major arcs `2P^2 < X`.
- **`PintzAlthoeferZeroDensityPhase.lean`**: First Lean 4 formalization of Pintz and Althöfer's
  October 2026 conditional zero-density exponent `g(θ) = θ(5 - 4θ)/(2(2 - θ))`
  (`arXiv:2610.15559`), including the `5/16` slope bound on `[1/2, 2/3]`, the exact quadratic
  `0.55` threshold `(61 - √201)/80`, `4×` window amplification over total zero counts, and the
  Guth–Maynard `σ > 7/10` crossover non-improvement barrier (`D_GM(σ) - D_Ing(σ) ≥ 3/76` on
  `[1/2, 2/3]`).
- **`ChenGoldbachModSixAndSieveBarriers.lean`**: Binary Chen–Goldbach mod-`6` `P_2 → P_1` parity
  collapse (`p ≡ 1 (mod 6)` forces `(p + 2)/3` strictly prime, isolating `m ≡ 4 (mod 6)` in
  Grimmelt–Teräväinen `arXiv:2508.16400v2`), Selberg vector-sieve soundness vs. signed
  self-convolution false positives, and Siegel-zero character negativity with `P`-rough
  character-projector rescue.
- **`Questions.lean`**: Registers and settles four `@[open_question]` propositions under `#frontier`.
