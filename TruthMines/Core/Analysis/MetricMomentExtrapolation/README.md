# Finite nonlinear metric moment extrapolation

Import `TruthMines.Core.Analysis.MetricMomentExtrapolation.Comparison` for the
two-sided quantitative comparison of nonlinear Poincare inequalities over all
positive real exponents, on any finite symmetric row-stochastic matrix and
any pseudometric target.

The definitions use the native Matrix row-stochastic monoid and symmetry, the
finite dot product, the native finite expectation API, and the existing Core
finite probability Law for normalized moments.
The exact entrywise equivalence preserves the original graph-random-walk
formulation. No bounded degree, Cheeger expansion constant, or CAT(0) structure
is assumed.

- `Definitions` contains `Poincare`, the native `SymmetricStochastic` predicate,
  `symmetricStochastic_iff_entries`, and the explicit comparison constants.
- `Moments`, `Threshold` and `Cuts` give the finite weighted moment,
  truncation/coarea and scalar cut comparisons.
- `Downward` and `Upward` prove `downward_extrapolation` and
  `upward_extrapolation` for first moments and powers at least one.
- `Comparison` provides `universalMetricMomentComparison` for all
  `0 < p <= q`, by the actual snowflake construction and the two comparison
  directions.

These are the already adopted proofs of Result #1804, with native probability
and finite mean simplifications. The corresponding Result retains the exact
entrywise domain and its complete Claim. The graph-independent polynomial
comparison for p > 1 does not assert optimal powers in that range.
