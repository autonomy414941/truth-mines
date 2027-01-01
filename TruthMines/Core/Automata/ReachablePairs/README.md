# Reachable merge-pair bounds

These are the general finite-automaton and finite-relation counting tools
previously located in the proofs of TripleRendezvous and CompressWithAnother.
They use the existing `Automaton`, its length-bounded merge graph, the
finite ordered relation counts, and Frankl's skew set-pairs inequality;
they do not assume any of those result packages' problem-specific claims.

- `Basic`: the actual reachable merge relation, symmetry, lower count
  `reachable_lower`, combined fiber cardinality, and simultaneous container stabilization.
- `PairCount`: `Generated` and `generated_count_of_cost`, counting ordered
  edges covered by containers generated from seeds of bounded internal cost.
- `Closure`: the concrete short-word closure rule `ClosedAt`, its least
  hull, letter transport and realization as generated containers.
- `Bounds`: `reachable_count_of_packing` and `sparse_reachable_count`,
  the general upper bounds from short-image rank loss, internal degree,
  packing and seed cost; `square_estimate` expresses the consequence in
  terms of corank.
- `Scales`: the slow-growth choice of a geometric scale and the uniform
  finite parameters (`exists_uniform_scale_parameters`) of the packing/rank argument.

The independent combinatorial packing theorem and representative selection
live in `TruthMines.Core.Combinatorics.FiniteRelationPacking`.
The closure argument is based on Alex Gu, *Reset thresholds of synchronizing
automata are at most (1/8 − δ)n³*, [§6](https://doi.org/10.5281/zenodo.25196201),
as in the original result proofs. [NoTripleBound](NoTripleBound.lean) derives the already-used triple
low-corank estimate from the general sparse reachable-pair count,
using doubled-output steering to bound internal degree by rank loss.
The original error constant is preserved, even when the loss is zero,
without the former separate paired-fiber projection and agreement machinery.
Both TripleRendezvous and FourRendezvous invoke this shared estimate.
The complementary [Hall deficiency bound](../SubsetReset/README.md#hall-deficiency)
and the final result-specific balancing remain separate.
