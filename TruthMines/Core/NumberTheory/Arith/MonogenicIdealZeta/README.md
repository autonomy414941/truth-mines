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

These are the same ideal-counting objects and proofs already used by all three archive
results. The existing generic absolutely convergent Euler expansion is shared through
`TruthMines.Core.Analysis.FinsuppEuler`. The constant-term filtration, characteristic-coefficient fiber calculation, all-rank generating-series identities and analytic evaluation, and the dyadic Hilbert-symbol restriction remain in
their respective result packages. No new mathematical result or orbital-integral
identification is claimed by the extraction.
