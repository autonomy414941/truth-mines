# Shared finite monogenic ideal-counting arithmetic

The all-rank averaged monogenic ideal-zeta series, the
nonsplit dyadic rank-two Kloosterman Dirichlet series, and the quartic trace-isolation result share one implementation here.

* `Basic` defines the actual monogenic order by its characteristic polynomial,
  counts ideals by quotient cardinality, and takes the local reduced coefficients.
* `NakayamaPeriodicity` proves the quotient-ring comparison, uniformizer-power
  annihilation and coefficient periodicity over arbitrary discrete valuation rings
  with finite residue fields.
* `LocalPolynomialIdeals` develops the finite-colength polynomial ideal invariants
  and the shared colon quotient equivalence.
* `LocalIdealDecomposition` proves the monic shift and residue-class pullback, and defines the normalized reduced residue-class average.
* `PrimaryCount` compares the actual prime-localized order and primary finite-index ideal counts.
* `PrimeCoefficients` specializes these averages at the actual prime localizations
  using the shared number-field ideal exponent coordinates and CRT in
  `Arith.Place.IdealExponents`.
* `GlobalIndexDefinitions` and `GlobalDecomposition` give the actual number-field index ideal, its existence and uniqueness, primary product counts and the native Möbius-reduced coefficient definition.
* `MonicShiftReduction` proves the constant-term valuation, exact characteristic-coefficient fiber count and weighted monic-shift reduction.
* `ColonChildLifts` and `ColonChildFiber` establish the actual colon-child lift geometry and the two-state jump/flat finite-fiber counting theorem.
* `ColonMarkovZeta` proves the resulting all-rank formal generating-series identity, using Mathlib's natural polynomial-to-power-series ring map.
* `LocalIdealZeta` proves the evaluated all-rank local averaged reduced ideal-zeta series for every DVR with finite residue field, including the uniform unramified coefficient bounds.
* `PrimeEulerProduct` specializes the series to actual finite places and evaluates the infinite product of the normalized prime factors; it also provides the corresponding ideal exponent weight formula.

HigherRankBeyondEndoscopy and BeyondEndoscopyDyadicKloosterman use the complete local and prime-Euler proof chapter directly. GL4BeyondEndoscopy uses the global index arithmetic and reaches these local facts through the remaining HigherRank global-average theorem. The global-average product and tail convergence remain result-specific, as does the dyadic Hilbert-symbol restriction. The generic absolutely convergent Euler expansion lives in `TruthMines.Core.Analysis.FinsuppEuler`. No new external mathematical result or orbital-integral identification is claimed by the extraction.
