# Exponential Obstruction to Paired-Tree Component Cancellation

Establishes an exponential upper bound on the fraction of random paired-letter matching
configurations admitting any pair of nonzero complex vertex-type weightings that cancel on
every simultaneous component. See Mghirbi and Douglas (`arXiv:2611.04599`, §8) and Lee and
Miasnikov (`arXiv:2612.02155`, §9 and Question 10.1).

## Formalized Claim

The claim specification lives in [Statement.lean](Statement.lean) and is proved in
[Solution.lean](Solution.lean):

- `Claim.rare_cancellation` (proved as `rare_cancellation` in [Solution.lean](Solution.lean)): given finite matching models `a` and `b` satisfying `WordDecay`,
  there exists $K > 0$ depending only on `a, b` such that whenever every type on both sides
  has at least proportion $\rho \in (0, 1]$ plus $2 m K + 1$ copies, the number of
  configurations admitting nonzero complex balancing weights is at most
  `|Tests| * (1 - (ρ^2)^K)^m * |Config|`.

## Non-Vacuity Witness and Proof Structure

- [SixLetters.lean](SixLetters.lean): explicit non-vacuous model with minimum degree three
  and nonempty cross-intersections satisfying `WordDecay` and `Enough` at arbitrarily large
  population sizes.
- [Columns.lean](Columns.lean), [Compression.lean](Compression.lean), [Span.lean](Span.lean),
  [Paths.lean](Paths.lean), [Links.lean](Links.lean), [Continuation.lean](Continuation.lean),
  [Collision.lean](Collision.lean), [Divergence.lean](Divergence.lean): spectral path-decay
  and rank-divergence estimates.
- [Components.lean](Components.lean), [Profiles.lean](Profiles.lean),
  [Propagation.lean](Propagation.lean), [Completion.lean](Completion.lean),
  [Obstruction.lean](Obstruction.lean), [FiniteTests.lean](FiniteTests.lean): reduction from
  arbitrary complex weightings to a finite test suite.
- [Queries.lean](Queries.lean), [Matching.lean](Matching.lean),
  [Simultaneous.lean](Simultaneous.lean), [Exposures.lean](Exposures.lean),
  [Switches.lean](Switches.lean), [Candidates.lean](Candidates.lean),
  [ComponentsFlow.lean](ComponentsFlow.lean), [Flux.lean](Flux.lean),
  [Assemble.lean](Assemble.lean), [Realization.lean](Realization.lean),
  [Repetition.lean](Repetition.lean), [Transport.lean](Transport.lean),
  [Exceptional.lean](Exceptional.lean): adaptive query-trial bounds and union bound over tests.
