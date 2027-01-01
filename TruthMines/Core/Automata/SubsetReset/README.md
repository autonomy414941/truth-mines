# Subset reset times and bounded fibers

Shared established infrastructure of TripleRendezvous, FourRendezvous,
and SetRendezvous, not a new rendezvous bound.

- [Basic](Basic.lean): minimum merging time of a subset, attainment,
  singleton time, merge edges, preimage time, and pair omission.
  The original natural-number infimum convention returns zero when no
  merging word exists; use attainment under synchronization when interpreting
  the time as a realized minimum.
- [NoTriple](NoTriple.lean): general finite fiber caps, time
  monotonicity and restriction to the sink, no-triple
  specialization, doubled outputs and short merge exclusion.
- [Avoidance](Avoidance.lean): short avoidance of fast subsets
  under the no-triple hypothesis, using the existing Krylov
  short-word stabilization.
- [Sink](Sink.lean): the common absorption-and-sink-reset argument
  for any finite fiber cap, plus its positive fiber witness shared by SetRendezvous. The original sharp numerical sink
  estimates remain in their respective Results.

## Hall deficiency

- [HallDeficiency](HallDeficiency.lean): the native rational feasible
  mass constraints on the merge graph, Hall's finite matching theorem,
  optimal feasible mass and common tight equations.
- [HallPlateau](HallPlateau.lean): the dimension bound on a constant
  deficiency interval and `high_corank_bound` for any starting length.
  Both TripleRendezvous and FourRendezvous use this existing theorem
  alongside the [low-corank estimate](../ReachablePairs/NoTripleBound.lean).

Existing specialized prices, cell covers, and the final balancing of
rendezvous estimates stay in their original packages.
