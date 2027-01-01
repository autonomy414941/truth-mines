# Real mass balance for finite automata

The established argument shared by the transitive-permutation and
bounded-orbit reset estimates, without either result's special hypothesis.

- [Mass](Mass.lean): finite representatives and cheap word probes using
  the common [linear design lemma](../../LinearAlgebra/OptimalDesign.lean)
  and the native finite-word pushforward.
- [Potential](Potential.lean): the utility and averaging gap, optimizing
  the anchor mass, and the probe response.
- [Slow](Slow.lean): the common slow-subset predicate, independent of real mass.
- [Fibers](Fibers.lean): quiet disjoint fibers and mass
  estimates on a positive fraction of the cells.
- [Variation](Variation.lean): uniform control of mass variation under
  short prefixes.
- [Balanced](Balanced.lean): the quantitative balanced-fiber theorem,
  exact preimage-sum formula, and the scaling accuracy bound.
- [NoSlowBound](NoSlowBound.lean): the reset-threshold bound obtained by
  excluding slow sets, using the existing compression bound at low density.

The two existing Results packages directly import these modules.
The group-specific tests and the particular exclusions of slow sets
remain in their respective packages.
