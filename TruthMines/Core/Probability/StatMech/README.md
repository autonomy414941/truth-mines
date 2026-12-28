# Bernoulli Percolation, the Random-Cluster Model and the Potts Model

## Scope and track alignment

This directory covers part of Target 1 (*Percolation & correlation inequalities*), a first part of
Target 2 (*DLR Gibbs measures & cluster expansions*) and a part of Target 3 (*Critical scaling limits
& Loewner evolution*) of the approved `lattice-statmech-critical`
foundation track in [`FOUNDATIONS.md`](../../FOUNDATIONS.md), under the namespace
`TruthMines.Core.Probability.StatMech`: Russo's formula, the sharpness of the phase transition for
Bernoulli bond percolation, the Harris–FKG and van den Berg–Kesten inequalities, the uniqueness of
the infinite cluster, planar duality on `ℤ²`, the bounds `1 / (2 d) ≤ p_c(ℤ^d) ≤ 1 / 2` for `d ≥ 2`,
the Harris–Kesten theorem `p_c(ℤ²) = 1 / 2`, the continuity of the percolation probability away from
`p_c`, and the Russo–Seymour–Welsh theorem on `ℤ²` with its consequences at `p = 1 / 2`. It also
covers the random-cluster (Fortuin–Kasteleyn) measures: positive association and comparison
inequalities, the free and the wired measure in infinite volume, their equality for all but
countably many `p`, the phase transition for `q ≥ 1` with its sharpness, uniqueness of the infinite
cluster, and the critical point `√q / (1 + √q)` on `ℤ²`. For the Potts model, which includes the
Ising model, it covers the random-cluster representation, the phase transition on `ℤ^d` for `d ≥ 2`
with its sharpness, the critical inverse temperature `log (1 + √q)` on `ℤ²`, and the Gibbs measures
in infinite volume, with a criterion for uniqueness. The Lee–Yang theorem and the Ising model in a
magnetic field are in [`Ising/`](Ising/README.md). The cluster expansion for abstract polymer
systems and the hard-core lattice gas are in [`ClusterExpansion/`](ClusterExpansion/README.md).
Classical gases with continuous pair potentials at small activity are in
[`ContinuousGas/`](ContinuousGas/README.md).
Target 3 is in [`Loewner/`](Loewner/README.md) (the Loewner equation and Schramm's theorem on
`SLE_κ`), [`RandomCurves/`](RandomCurves/README.md) (tightness of random curves),
[`TriangularLattice/`](TriangularLattice/README.md) (Cardy's formula and the exploration path) and
[`SelfAvoidingWalk/`](SelfAvoidingWalk/README.md) (the connective constant of the honeycomb
lattice).

The percolation measure is Mathlib's `setBer(G.edgeSet, p)`, the law of a random set of edges in
which each edge of `G` is open independently with probability `p`. The random-cluster measures are
laws of random sets of edges too. For `q = 1`, the free and the wired measure in infinite volume are
equal to the percolation measure. A measure on a finite set `E` of edges agrees with it for `q = 1`
only on `E`, because the edges off `E` are given by the boundary condition.

## Modules

- [`BernoulliEvents.lean`](BernoulliEvents.lean): events of a Bernoulli random set depending on
  finitely many coordinates, independence over disjoint coordinate sets, traces along injective maps
  and complements of the law, probabilities as polynomials in `p`, **Russo's formula** for
  `0 < p < 1` (`russo_formula`), and monotonicity in `p` of the probability of an increasing event.
  Locality is Mathlib's `DependsOn`, applied to the
  event as a predicate on coordinates (`coordEvent`); `dependsOnCoords_iff_dependsOn` identifies it
  with `DependsOnCoords` of
  [`Combinatorics/LovaszLocalLemma.lean`](../../Combinatorics/LovaszLocalLemma.lean).
- [`Resampling.lean`](Resampling.lean): the approximation of measurable events by local events for
  the law of any random set, resampling the coordinates off a finite set, the zero-one law for
  events which are not affected by finite changes, and insertion tolerance.
- [`Coupling.lean`](Coupling.lean): the standard coupling of the laws `setBer(u, p)` for all `p` by
  uniform labels, and monotonicity in `p` of the probability of a measurable increasing event.
- [`Exploration.lean`](Exploration.lean): random sets of coordinates which are determined by the
  values they reveal, the change of the parameter `p` for functions of the revealed values, and a
  bound for the derivative in `p` of their means.
- [`CorrelationInequalities.lean`](CorrelationInequalities.lean): the **Harris–FKG inequality**
  (`harris_fkg`), the square-root trick for positively associated laws
  (`prod_measureReal_compl_le_of_fkg`), the disjoint occurrence `A □ B` (`disjointOccurrence`), the
  **van den Berg–Kesten inequality** (`bk_inequality`), and the approximation of increasing events
  by increasing local events.
- [`DecisionTree.lean`](DecisionTree.lean): decision trees which read the coordinates of a finite
  set one by one, and the **O'Donnell–Saks–Schramm–Servedio inequality** for positive weights which
  satisfy the FKG lattice condition (`variance_le_sum_queries`).
- [`SharpThreshold.lean`](SharpThreshold.lean): sequences of functions with
  `n θ_n (1 - θ_n) ≤ 2 (θ_0 + … + θ_{n-1}) θ_n'` have a sharp threshold
  (`IsThresholdFamily.exp_decay_or_le_lim`).
- [`Menger.lean`](Menger.lean): **Menger's theorem** for finite sets of directed edges, with paths
  between two sets of vertices. It is used for disjoint arms in percolation.
- [`Percolation/Basic.lean`](Percolation/Basic.lean): open paths (`ConnectedIn`, `Escapes`), open
  clusters, the percolation probability `theta`, the critical probability
  `criticalProbability = sup {p | θ(p) = 0}`, and the finite edge sets exploring these events.
- [`Percolation/Subcritical.lean`](Percolation/Subcritical.lean): the Duminil-Copin–Tassion
  functional `phi`, and exponential decay when `φ_p(S) < 1` for some finite `S ∋ o`.
- [`Percolation/Supercritical.lean`](Percolation/Supercritical.lean): the differential inequality
  `f' ≥ (1 - f) / (p (1 - p))` and its integration.
- [`Percolation/Sharpness.lean`](Percolation/Sharpness.lean): the theorem on connected, locally
  finite, vertex-transitive graphs.
- [`Percolation/BasePoint.lean`](Percolation/BasePoint.lean): on a connected, locally finite graph,
  the critical probability does not depend on the vertex.
- [`Percolation/Lattice.lean`](Percolation/Lattice.lean): the nearest-neighbour graph on `ℤ^d` and
  the theorem in its classical form.
- [`Percolation/ClusterMerging.lean`](Percolation/ClusterMerging.lean): the
  **Aizenman–Kesten–Newman inequality** for the mean number of edges of a finite set which join two
  clusters meeting a given set of vertices (`exists_sum_mergeEvent_le`).
- [`Percolation/Uniqueness.lean`](Percolation/Uniqueness.lean): existence and **uniqueness of the
  infinite cluster** on amenable, vertex-transitive graphs and on `ℤ^d`.
- [`Percolation/BurtonKeane.lean`](Percolation/BurtonKeane.lean): the **theorem of Burton and
  Keane**, uniqueness of the infinite cluster for every invariant, strongly insertion tolerant law on
  these graphs.
- [`Percolation/PlanarDuality.lean`](Percolation/PlanarDuality.lean): the dual configuration on
  `ℤ²`, its law, the duality of the crossings of any rectangle, and the crossing probability `1 / 2`
  of `[0, n + 1] × [0, n]` at `p = 1 / 2`.
- [`Percolation/PhaseTransition.lean`](Percolation/PhaseTransition.lean): monotonicity of `p_c`
  under graph embeddings, and the nontrivial phase transition on `ℤ^d` for `d ≥ 2`.
- [`Percolation/HarrisKesten.lean`](Percolation/HarrisKesten.lean): the **Harris–Kesten theorem**,
  and the crossing probabilities of large rectangles for invariant, positively associated laws with
  a unique infinite cluster.
- [`Percolation/Continuity.lean`](Percolation/Continuity.lean): **continuity of the percolation
  probability** away from `p_c`, and on `[0, 1]` for `ℤ²`.
- [`Percolation/PlanarCrossings.lean`](Percolation/PlanarCrossings.lean): two open crossings of a
  rectangle in different directions meet, and crossings of overlapping rectangles are joined to a
  crossing of their union.
- [`Percolation/Interface.lean`](Percolation/Interface.lean): the cluster of the left side of a
  rectangle, the set `filled C` which it separates from the right side, and the dual open paths
  along the boundary of this set.
- [`Percolation/RussoSeymourWelsh.lean`](Percolation/RussoSeymourWelsh.lean): the
  **Russo–Seymour–Welsh theorem**.
- [`Percolation/CriticalCrossings.lean`](Percolation/CriticalCrossings.lean): the **box-crossing
  property** and **power-law bounds for the one-arm probability** at `p = 1 / 2` on `ℤ²`.
- [`LocalConvergence.lean`](LocalConvergence.lean): limits of laws of random sets for the
  probabilities of local events, and stochastic domination and positive association for all
  measurable increasing events from the case of local events.
- [`RandomCluster/ClusterCount.lean`](RandomCluster/ClusterCount.lean): the number of open clusters
  which meet a finite set of vertices, and its supermodularity.
- [`RandomCluster/FiniteVolume.lean`](RandomCluster/FiniteVolume.lean): random-cluster measures on
  finite sets of edges with any boundary condition, **positive association** and the **comparison
  inequalities**.
- [`RandomCluster/SpatialMarkov.lean`](RandomCluster/SpatialMarkov.lean): the **spatial Markov
  property**, and monotonicity in the volume for the free and the wired boundary condition.
- [`RandomCluster/InfiniteVolume.lean`](RandomCluster/InfiniteVolume.lean): the free and the wired
  measure in **infinite volume**.
- [`RandomCluster/PhaseTransition.lean`](RandomCluster/PhaseTransition.lean): bounds for the
  critical probabilities, and the phase transition on `ℤ^d` for `d ≥ 2`.
- [`RandomCluster/ParameterUniqueness.lean`](RandomCluster/ParameterUniqueness.lean): **equality of
  the free and the wired measure** for all but countably many `p` on amenable, vertex-transitive
  graphs and on `ℤ^d`.
- [`RandomCluster/SubcriticalUniqueness.lean`](RandomCluster/SubcriticalUniqueness.lean): the free
  and the wired measure are equal if the wired measure has no infinite cluster, in particular for
  `p < p_c(q)` on vertex-transitive graphs.
- [`RandomCluster/Derivative.lean`](RandomCluster/Derivative.lean): the derivative in `p` of the
  probability of an event, as a sum of covariances over the edges, and the inequality of
  `DecisionTree.lean` for random-cluster measures.
- [`RandomCluster/ClusterExploration.lean`](RandomCluster/ClusterExploration.lean): a decision tree
  which explores the open clusters meeting a given set of vertices.
- [`RandomCluster/OutsideWiring.lean`](RandomCluster/OutsideWiring.lean): the two forms of the wired
  boundary condition on a finite set of vertices, treated together, and the probability that a
  vertex is joined to the outside.
- [`RandomCluster/Sharpness.lean`](RandomCluster/Sharpness.lean): **sharpness of the phase
  transition** for `q ≥ 1` on connected, locally finite, vertex-transitive graphs and on `ℤ^d`.
- [`RandomCluster/Uniqueness.lean`](RandomCluster/Uniqueness.lean): insertion tolerance, triviality
  of the tail events, and **uniqueness of the infinite cluster** for the free and the wired measure
  on amenable, vertex-transitive graphs.
- [`RandomCluster/PlanarDuality.lean`](RandomCluster/PlanarDuality.lean): **planar duality** on `ℤ²`
  between the free and the wired measure, in finite and in infinite volume.
- [`RandomCluster/PlanarCriticalPoint.lean`](RandomCluster/PlanarCriticalPoint.lean): **the critical
  point `√q / (1 + √q)` on `ℤ²`** for `q ≥ 1`, and the equality of the free and the wired measure
  for all other `p`.
- [`Potts/FortuinKasteleyn.lean`](Potts/FortuinKasteleyn.lean): Potts measures in finite volume, and
  the law of a spin for a constant boundary condition as a connection probability in the
  random-cluster model.
- [`Potts/PhaseTransition.lean`](Potts/PhaseTransition.lean): the spontaneous magnetization, its
  comparison with Bernoulli percolation, and the existence of a critical inverse temperature on
  countable, locally finite graphs with `p_c < 1`.
- [`Potts/Lattice.lean`](Potts/Lattice.lean): the **phase transition of the Potts model** on `ℤ^d`
  for `d ≥ 2`.
- [`Potts/Sharpness.lean`](Potts/Sharpness.lean): **sharpness of the phase transition of the Potts
  model** on vertex-transitive graphs and on `ℤ^d` for `d ≥ 2`.
- [`Gibbs/Specification.lean`](Gibbs/Specification.lean): specifications and Gibbs measures for any
  spin space, the **Dobrushin–Lanford–Ruelle equations**, a condition for uniqueness, and the
  existence of Gibbs measures for finite spin spaces.
- [`Gibbs/FiniteSpins.lean`](Gibbs/FiniteSpins.lean): measures in finite volume given by weights, a
  condition for a specification, and monotonicity in the boundary condition.
- [`Gibbs/ProductWeights.lean`](Gibbs/ProductWeights.lean): the general measurable product-reference
  Gibbs specification on arbitrary sites and measurable spin spaces with a sigma-finite
  reference measure, finite positive normalizers, and the cross-product premodification
  condition (Georgii, *Gibbs Measures and Phase Transitions*, 2nd ed., Definition 1.31 and
  Remark 1.32). Unit empty-block weight is an optional convention; any finite
  nonzero empty-block normalizer gives the identity transition. The construction agrees exactly with
  the existing finite-spin weighted measure when the reference measure is counting measure
  (`weightMeasure_eq_productWeightMeasure_count`).
- [`Potts/OpenEdges.lean`](Potts/OpenEdges.lean): the Potts weight as a sum over sets of open edges,
  for spins in a finite abelian group, and correlation inequalities for these sets.
- [`Potts/Specification.lean`](Potts/Specification.lean): the Potts measures in finite volume form a
  specification.
- [`Potts/Decomposition.lean`](Potts/Decomposition.lean): given the set of the sites which are
  joined to the outside, the other spins have the free boundary condition.
- [`Potts/FreeBoundary.lean`](Potts/FreeBoundary.lean),
  [`Potts/ConstantBoundary.lean`](Potts/ConstantBoundary.lean): let the spins form a
  finite abelian group. For the free boundary condition, the mean of a character of the spins in a
  finite set `Δ` of sites increases with the volume, for volumes which contain `Δ`. For the boundary
  condition which is constantly the identity `0` of the group, it is nonnegative and decreases.
- [`Potts/OuterSites.lean`](Potts/OuterSites.lean),
  [`Potts/BoundaryInfluence.lean`](Potts/BoundaryInfluence.lean),
  [`Potts/UniformConvergence.lean`](Potts/UniformConvergence.lean): the probability to be joined to
  the outside bounds the influence of every boundary condition.
- [`Potts/GibbsMeasures.lean`](Potts/GibbsMeasures.lean): **the Gibbs measure is unique if and only
  if the spontaneous magnetization vanishes**, and the Gibbs measures on `ℤ^d` for `d ≥ 2`.
- [`Potts/PlanarCriticalPoint.lean`](Potts/PlanarCriticalPoint.lean): the critical inverse
  temperature `log (1 + √q)` **of the Potts model on `ℤ²`**.

## Sharpness

For a connected, locally finite, vertex-transitive graph `G` and a vertex `o`:

1. if `p < p_c`, there is `c > 0` such that for all `n ≥ 1` the open cluster of `o` reaches
   distance `n` with probability at most `exp (-c n)` (`exp_decay_of_lt_criticalProbability`);
2. if `p > p_c`, then `θ(p) ≥ (p - p_c) / (p (1 - p_c))` (`le_theta_of_criticalProbability_lt`);
3. `p_c = sup {p | φ_p(S) < 1 for some finite S ∋ o}` (`criticalProbability_eq_sSup_phi`);
4. `p_c ≥ 1 / deg(o)`, so the subcritical phase is not empty if `deg(o) > 0`
   (`inv_degree_le_criticalProbability`).

`integerLattice_sharpness` states items 1 and 2 for `ℤ^d`, with the distance measured by the
largest coordinate. Item 2 is vacuous when `p_c = 1`, as for `d = 1`.

## Correlation inequalities

Let `P = setBer(u, p)` be the law of a random subset of `u` in any index type.

1. `P(A) P(B) ≤ P(A ∩ B)` for all measurable increasing events `A` and `B` (`harris_fkg`). The
   events may depend on infinitely many coordinates.
2. `P(A □ B) ≤ P(A) P(B)` for all increasing events `A` and `B`, if the index type is countable
   (`bk_inequality`). For events which are not measurable, `P` is the outer measure. Here `A □ B` is
   the event that there are disjoint finite sets `K` and `L` of coordinates such that the values of
   the configuration on `K` force `A` and those on `L` force `B`.
3. On a connected, locally finite graph, `p ^ dist(x, y) θ_x(p) ≤ θ_y(p)` (`pow_dist_mul_theta_le`),
   so `p_c` does not depend on the vertex (`criticalProbability_eq_of_connected`).

## Cluster expansion

The directory [`ClusterExpansion/`](ClusterExpansion/README.md) covers the cluster expansion of
Target 2 of the track: the **theorem of Kotecký and Preiss** for abstract polymer systems
(`kotecky_preiss`), Dobrushin's condition for partition functions without zeros, the decay of
truncated correlations, and the analytic pressure of the hard-core lattice gas on `ℤ^d` at small
activity.

## Classical gases with pair potentials

The directory [`ContinuousGas/`](ContinuousGas/README.md) covers continuous pair potentials in
Target 2 of the track: the **theorem of Penrose and Ruelle** for stable and regular potentials. For
small complex activities the pressure exists along van Hove families
(`PairPotential.tendstoUniformlyOn_mayerSeries_div`) and is analytic, and the correlation functions
converge in the thermodynamic limit and factorize for distant groups of particles
(`PairPotential.tendsto_infiniteCorrelation_append`). It applies to potentials of Lennard-Jones type
at every temperature (`PairPotential.IsLennardJonesType.exists_pressure`). The polymer systems of
`ClusterExpansion/` on a countable type with weights of the form `z m(x)`, where `m(x) ≥ 0` and `z`
is one complex number, are gases on a discrete space (`fixedPartition_hardCoreFactor`,
`logCoeff_hardCoreFactor`). General complex weights are not of this form.

## The phase transition on `ℤ^d`

1. The rectangle `[0, n + 1] × [0, n]` of `ℤ²` is crossed by an open path from left to right with
   probability exactly `1 / 2` at `p = 1 / 2` (`measureReal_crossing_half`).
2. `1 / (2 d) ≤ p_c(ℤ^d) ≤ 1 / 2` for every `d ≥ 2` (`latticeCriticalProbability_mem_Icc`).
3. `θ(p) ≥ (2 p - 1) / p` for every `d ≥ 2` and `p > 1 / 2` (`le_theta_of_half_lt`).

## Uniqueness of the infinite cluster

Let `G` be a connected, locally finite, vertex-transitive graph which is amenable: for every `ε > 0`
there is a finite set `Λ ≠ ∅` of vertices whose outer boundary has at most `ε |Λ|` points. Then for
every `p ∈ [0, 1]` two infinite open clusters are almost surely equal (`ae_cluster_eq_of_infinite`).
This includes `ℤ^d` for every `d` (`integerLattice_ae_cluster_eq_of_infinite`).

On the same graphs this holds for every law on sets of edges which is invariant under the
automorphisms of `G` and strongly insertion tolerant: there is a constant `C` with
`P(ω ∪ {e} ∈ A) ≤ C P(ω ∈ A)` for all edges `e` and measurable `A`
(`ae_cluster_eq_of_invariant`, Burton–Keane). The edges need not be independent. The hypothesis is
stronger than insertion tolerance, which only says that `P(ω ∈ A) = 0` implies
`P(ω ∪ {e} ∈ A) = 0`. The theorem is not proved here for all insertion tolerant laws.

The proof for independent edges is a form of the one by Aizenman, Kesten and Newman. Let `F` be a
finite set of edges and `B` a finite set of vertices, and count the edges of `F` whose endpoints
lie, without this edge, in two distinct clusters which both meet `B`. For `0 < p < 1` and every
`δ > 0` their mean number is at most `2 δ |F| + C(p, δ) |B|`. By Russo's formula it is at most the
derivative of the mean number of clusters which meet `B`, up to the sign. This derivative is
controlled by a change of the parameter for the exploration of each cluster.

The proof for invariant laws is the one by Burton and Keane. If there are three infinite clusters
with positive probability, then by insertion tolerance there are furcations with positive
probability: places where all edges are open, and closing them leaves three infinite clusters
nearby. In a finite set, the number of furcations far away from each other is at most the size of
the boundary (`card_le_card_of_furcation`), which contradicts invariance and amenability. Two
infinite clusters are excluded by opening a path between them.

## The Harris–Kesten theorem

1. `θ(p) = 0` on `ℤ²` exactly for `p ≤ 1 / 2` (`theta_integerLattice_two_eq_zero_iff`). So there is
   no infinite cluster at the critical point.
2. `p_c(ℤ²) = 1 / 2` (`latticeCriticalProbability_two`).
3. If `θ(p) > 0`, then the rectangles `[0, 2 n + 1] × [0, 2 n]` are crossed from left to right with
   probability tending to `1` (`tendsto_measureReal_crossing`).

Items 1 and 2 follow from item 3, because the crossing probability is `1 / 2` at `p = 1 / 2`. The
proof of item 3 uses the uniqueness of the infinite cluster and the square-root trick instead of the
Russo–Seymour–Welsh theorem.

## Continuity of the percolation probability

Let `G` be a graph as in the uniqueness theorem. Then `θ` is continuous at every `p ≠ p_c`, and at
`p_c` if `θ(p_c) = 0` (`continuousAt_theta`, van den Berg–Keane). This applies to `ℤ^d`
(`continuousAt_theta_integerLattice`). On `ℤ²`, `θ` is continuous on `[0, 1]`
(`continuous_theta_integerLattice_two`). The value `θ(p_c)` on `ℤ^d` for `d ≥ 3` is not treated
here.

## The Russo–Seymour–Welsh theorem

Consider bond percolation on `ℤ²`. A rectangle `[0, m] × [0, n]` is crossed if an open path inside
it joins its left side to its right side.

1. Let `n ≥ 1`, and suppose that `[0, n]²` and `[0, 2 n]²` are crossed with probability at least
   `δ`. Then `[0, (j + 2) n] × [0, 2 n]` is crossed with probability at least `δ (δ ^ 6 / 4) ^ j`,
   for every `p` and `j` (`russo_seymour_welsh`).
2. At `p = 1 / 2`, for every `K` there is `c > 0` such that for all `n ≥ 1` the rectangle
   `[0, K n] × [0, n]` is crossed with probability at least `c`, and `[0, n] × [0, K n]` with
   probability at most `1 - c` (`box_crossing_property_half`).
3. At `p = 1 / 2`, there are `α > 0` and `C` such that for all `n ≥ 1` the open cluster of the
   origin contains a point `y` with `max |y i| ≥ n` with probability at least `n ^ (-1 / 2) / 2` and
   at most `C n ^ (-α)` (`one_arm_half`).

The proof of item 1 follows Bollobás and Riordan, but it conditions on the dual cluster of a side of
a square instead of the leftmost crossing. Item 3 uses the van den Berg–Kesten inequality for the
lower bound, and independent annuli for the upper bound. The value of the one-arm exponent, which is
expected to be `5 / 48`, is not treated here.

## The chordal Loewner equation and Schramm–Loewner evolution

The directory [`Loewner/`](Loewner/README.md) belongs to Target 3 (*Critical scaling limits & Loewner
evolution*) of the track. It treats the chordal Loewner equation for a continuous driving function:
the conformal maps `g_t`, the hulls and their half-plane capacity `2 t`, the Markov property and
scaling, and the recovery of the driving function from the hulls. It defines the law of chordal
`SLE_κ` for `κ ≥ 0`, and proves **Schramm's theorem**: the law of a random Loewner chain is the law
of `SLE_κ` for some `κ ≥ 0` if and only if it is scale invariant and has the domain Markov property
(`exists_eq_sleMeasure_iff`). For the hulls of `SLE_κ`, it proves the theorem of **Rohde and Schramm**
on finite lifetime (hull-closure membership) of real points: almost surely, no real point `x ≠ 0`
lies in the closure of any hull `K_t` if `κ ≤ 4` (`ae_forall_notMem_closure_hull`), and every real
point lies in the closure of some `K_t` if `κ > 4` (`ae_forall_exists_mem_closure_hull`). (In
Rohde–Schramm's terminology, which excludes points on the trace, swallowing occurs only for
`κ ∈ (4, 8)`.) It also proves Kolmogorov's continuity criterion on `[0, ∞)` and the
existence of Brownian motion.

## Random curves

The directory [`RandomCurves/`](RandomCurves/README.md) belongs to Target 3, too. It treats the
space of curves modulo reparametrization and characterizes its relatively compact sets
(`isCompact_closure_image_mk_iff`) and its tight families of laws (`isTightMeasureSet_curve_iff`).
It proves the **theorem of Aizenman and Burchard** that power bounds for the probabilities that a
random curve crosses an annulus many times imply tightness (`isTightMeasureSet_of_crosses`).

## Site percolation on the triangular lattice

The directory [`TriangularLattice/`](TriangularLattice/README.md) belongs to Target 3, too. It
treats site percolation at `p = 1 / 2` on the triangular lattice: the Russo–Seymour–Welsh theorem
and the one-arm estimate, Smirnov's theorem on the scaling limit of the separation probabilities in
an equilateral triangle (`tendsto_separation`), and **Cardy's formula** for this triangle
(`cardy_formula_triangular`). It also proves that the laws of the rescaled exploration paths in these
triangles are tight (`isTightMeasureSet_explorationCurve`).

## Self-avoiding walks on the honeycomb lattice

The directory [`SelfAvoidingWalk/`](SelfAvoidingWalk/README.md) belongs to Target 3, too. With
Smirnov's parafermionic observable, it proves the theorem of Duminil-Copin and Smirnov that the
connective constant of the honeycomb lattice is `√(2 + √2)` (`tendsto_sawCount_honeycomb`). It also
proves that the critical probability of bond percolation on a locally finite graph with a connective
constant `μ ≥ 1` is at least `1 / μ` (`inv_le_criticalProbability`).

## The random-cluster model

For a finite set `E` of edges, `p ∈ [0, 1]`, `q > 0` and a configuration `ξ`, the measure
`randomCluster G E p q ξ` gives a configuration `ω` which agrees with `ξ` off `E` a probability
proportional to `p ^ |ω ∩ E| (1 - p) ^ |E \ ω| q ^ k(ω)`. Here `k(ω)` is the number of open clusters
which meet an edge of `E`; edges off `E` can join them. Let `q ≥ 1`. Items 1 and 2 hold for every
graph `G`. From item 3 on, `G` has countably many vertices.

1. `φ(A) φ(B) ≤ φ(A ∩ B)` for measurable increasing events (`randomCluster_fkg`).
2. The measures increase stochastically if `p` increases, `q` decreases and `ξ` increases
   (`randomCluster_le_of_le`), and if `q` and `p / (q (1 - p))` increase
   (`randomCluster_le_of_odds_le`).
3. The spatial Markov property holds (`setIntegral_randomCluster_volume`, for all `q > 0`). As `E`
   increases to `G.edgeSet`, the measures with `ξ = ∅` (free) and those with `ξ = G.edgeSet` (wired)
   converge (`exists_isInfiniteVolumeLimit`). The limits satisfy items 1 and 2 and are invariant
   under automorphisms of `G`. Every other limit lies between them
   (`infiniteRandomCluster_mem_Icc_of_tendsto`). For the wired measures, all edges of `G` off `E`
   are open, and different infinite clusters of these edges count as different clusters. On graphs
   with several ends, such as trees, this is not the convention which identifies the whole boundary.
4. Let `p_c⁰(q)` and `p_c¹(q)` be the critical probabilities for the free and the wired measure, and
   `p_c` that of percolation. On every countable, locally finite graph,
   `p_c ≤ p_c¹(q) ≤ p_c⁰(q) ≤ q p_c / (1 + (q - 1) p_c)`. The probability that the cluster of a
   given vertex is infinite vanishes below the critical probability and is positive above it
   (`randomClusterTheta_eq_zero_of_lt`, `randomClusterTheta_pos_of_lt`).
5. On `ℤ^d` with `d ≥ 2`, both lie strictly between `0` and `1`
   (`integerLattice_randomClusterCriticalProbability_mem_Ioo`). On `ℤ²` they lie between `1 / 2` and
   `q / (q + 1)` (`integerLattice_two_randomClusterCriticalProbability_mem_Icc`).
6. Let `G` be a locally finite, vertex-transitive graph which is amenable, as in the uniqueness
   theorem. Then the free and the wired measure are equal for all but countably many `p`
   (`countable_free_ne_wired`), so `p_c⁰(q) = p_c¹(q)`
   (`randomClusterCriticalProbability_free_eq_wired`). This includes `ℤ^d` for every `d`.

The proof of item 6 does not use the pressure. For `p₁ < p₂` it compares the mean number of open
edges in a finite volume for the wired measure at `p₁` and the free measure at `p₂`. The first
number exceeds the second one by at most a constant times the size of the boundary. So the mean
numbers of open edges at a vertex agree wherever the one for the free measure is continuous in `p`.

The critical probability on `ℤ²` is computed in a section below.

## Sharpness for the random-cluster model

Let `G` be a connected, locally finite, vertex-transitive graph with countably many vertices, let
`q ≥ 1`, and write `p_c = p_c¹(q)`.

1. If `p < p_c`, there is `c > 0` such that for all `n ≥ 1` the open cluster of `o` reaches distance
   `n` with probability at most `exp (-c n)`. This holds for the wired measure on the ball of radius
   `n` (`randomCluster_exp_decay_of_lt`), and for the free and the wired measure in infinite volume
   (`infiniteRandomCluster_exp_decay_of_lt`).
2. If `p > p_c`, then `θ¹(p, q) ≥ 1 - exp (-(p - p_c) / 2)` (`one_sub_exp_le_randomClusterTheta`).
   If `G` is amenable, this also holds for the free measure
   (`one_sub_exp_le_randomClusterTheta_free`).
3. For a general wiring of the outside, for example if all vertices off the finite volume are
   identified, let `θ_H(p)` be the limit of the probability that `o` is joined to the outside. If
   `θ_H(p₂) = 0` and `p₁ < p₂`, the decay at `p₁` is exponential (`exists_escape_le_exp`). If
   `θ_H(p₁) > 0` and `p₁ < p₂`, then `θ_H(p₂) ≥ 1 - exp (-(p₂ - p₁) / 2)`
   (`one_sub_exp_le_iInf_escape`). The critical value belongs to the wiring and can differ from
   `p_c`, for example on trees.

`integerLattice_randomCluster_sharpness` states items 1 and 2 for `ℤ^d`, with the distance measured
by the largest coordinate. This is the theorem of Duminil-Copin, Raoufi and Tassion, for graphs
without weights on the edges. The proof follows theirs. The differences are:

- The O'Donnell–Saks–Schramm–Servedio inequality is proved by induction on the decision tree, with a
  monotone coupling of the two values of one edge, and not by an encoding with independent uniform
  variables.
- This inequality is proved for positive weights. In the paper it is stated for all monotonic
  measures, also those which give probability `0` to some sets.
- The lower bound in item 2 is explicit and holds for all `p > p_c`. In the paper it is
  `c (p - p_c)` for `p` close to `p_c`, with a constant which is not specified.

## The critical point of the random-cluster model on `ℤ²`

Let `q ≥ 1`.

1. If `p p' = q (1 - p) (1 - p')` and `p < 1`, the dual configuration of the free random-cluster
   measure with parameter `p` has the law of the wired random-cluster measure with parameter `p'`,
   on every finite set of edges (`measureReal_randomCluster_dualConfig`, for all `q > 0`) and in
   infinite volume (`infiniteRandomCluster_dualConfig`). The self-dual point `p = p'` is
   `√q / (1 + √q)`.
2. On connected, locally finite, vertex-transitive, amenable graphs with countably many vertices,
   two infinite clusters are almost surely equal for the free and the wired measure
   (`infiniteRandomCluster_ae_cluster_eq`), and events which are not affected by finite changes have
   probability `0` or `1` (`infiniteRandomCluster_zero_one`, on every countable graph).
3. The free measure on `ℤ²` has no infinite cluster for `p ≤ √q / (1 + √q)`
   (`randomClusterTheta_free_two_eq_zero`).
4. `p_c(q) = √q / (1 + √q)` for the free and the wired measure
   (`integerLattice_two_randomClusterCriticalProbability`, Beffara–Duminil-Copin). Below this value
   the probability of a connection to distance `n` decays exponentially, and above it the
   percolation probability is at least `1 - exp (-(p - p_c(q)) / 2)`
   (`integerLattice_two_randomCluster_phaseTransition`).
5. For every `p ≠ √q / (1 + √q)` the free and the wired measure on `ℤ²` are equal
   (`integerLattice_two_infiniteRandomCluster_free_eq_wired`). So this is the only limit of
   random-cluster measures on finite sets of edges, whatever configurations are used as boundary
   conditions (`eq_infiniteRandomCluster_of_tendsto`).

At the self-dual point, the crossing probabilities of `[0, n + 1] × [0, n]` are at most `1 / 2` for
the free measure and at least `1 / 2` for the wired measure. If the free measure had an infinite
cluster there, item 2 and the square-root trick would give crossing probabilities close to `1`. If
the critical probability were larger than the self-dual point, the crossing probabilities for the
wired measure would tend to `0` by the sharpness theorem.

Item 5 holds below `p_c(q)` because the free and the wired measure are equal on every countable,
locally finite graph on which the wired measure has no infinite cluster
(`infiniteRandomCluster_free_eq_wired_of_theta`). Duality extends it to `p > p_c(q)`. Whether the
wired measure has an infinite cluster at `p_c(q)` depends on `q` and is not treated here.

## The Potts model

Let `S` be a set of `q ≥ 2` spin values and `β ≥ 0`. For a finite set `Λ` of vertices, the measure
`pottsMeasure G Λ β η` gives a configuration `σ : V → S` which agrees with `η` off `Λ` a probability
proportional to `exp (β m(σ))`. Here `m(σ)` is the number of edges meeting `Λ` whose endpoints have
the same spin. For `q = 2` this is the Ising model at inverse temperature `β / 2`. Let
`p = 1 - exp (-β)`.

1. On every locally finite graph, the probability of `σ x = i` for the constant boundary condition
   `i` is `1 / q + (1 - 1 / q) φ`. Here `φ` is the probability that `x` is joined to the outside of
   `Λ` in the random-cluster model with all vertices off `Λ` identified
   (`measureReal_pottsMeasure_eq`).
2. On every countable, locally finite graph, this probability converges to `1 / q + M(β)` as `Λ`
   increases (`tendsto_pottsMeasure`). The spontaneous magnetization `M` does not depend on `i`
   (`spontaneousMagnetization_eq`), and it is increasing in `β` (`spontaneousMagnetization_mono`).
   For a boundary condition `j ≠ i` the limit is `1 / q - M(β) / (q - 1)`
   (`tendsto_pottsMeasure_of_ne`), so if `M(β) > 0`, the two boundary conditions have different
   limits.
3. On the same graphs, `(1 - 1 / q) θ(p / (p + q (1 - p))) ≤ M(β) ≤ (1 - 1 / q) θ(p)`, where `θ` is
   the probability of an infinite cluster for percolation (`le_spontaneousMagnetization`,
   `spontaneousMagnetization_le`). So there is a critical inverse temperature if `p_c < 1`
   (`exists_pottsCriticalPoint`).
4. On `ℤ^d` with `d ≥ 2`, `M(β) = (1 - 1 / q) θ¹(p, q)`, where `θ¹` belongs to the wired
   random-cluster measure (`integerLattice_spontaneousMagnetization_eq`). So
   `β_c = -log (1 - p_c¹(q))` satisfies `0 < β_c < ∞`, `M(β) = 0` for `β < β_c`, and `M(β) > 0` for
   `β > β_c` (`spontaneousMagnetization_eq_zero_of_lt`, `spontaneousMagnetization_pos_of_lt`).
5. On `ℤ²`, `β_c = log (1 + √q)` (`pottsCriticalBeta_two`). In the usual normalization of the Ising
   model this is the value `log (1 + √2) / 2` for `q = 2`.
6. Let `G` be a graph as in the section on sharpness, and suppose that `M(β') = 0`. Then for every
   `0 ≤ β < β'` there is `c > 0` such that for all `n ≥ 1`, for the boundary condition `i` on the
   ball of radius `n` around `o`, the probability of `σ o = i` lies between `1 / q` and
   `1 / q + exp (-c n)` (`pottsMeasure_exp_decay`). On `ℤ^d` with `d ≥ 2` this holds for all
   `β < β_c` and the cubes `[-n, n]^d`, and for `β > β_c` we have
   `M(β) ≥ (1 - 1 / q) (1 - exp (-(exp (-β_c) - exp (-β)) / 2))`
   (`integerLattice_potts_sharpness`).

The joint law of spins and edges (the Edwards–Sokal coupling) is not treated here.

## Gibbs measures

A specification is a consistent family of probability measures `γ Λ η` on `V → S`, for finite
`Λ ⊆ V` and boundary conditions `η`. A probability measure `μ` is a Gibbs measure for `γ` if
resampling the configuration in `Λ` from `γ Λ` does not change `μ`, for every finite `Λ`. This is
equivalent to the Dobrushin–Lanford–Ruelle equations: `γ Λ` gives the conditional probabilities of
`μ` given the configuration off `Λ` (`isGibbsMeasure_iff_condExp`).

The general finite-block product-reference construction `productWeightMeasure` uses an arbitrary
sigma-finite reference measure on any measurable spin space, even for an arbitrary site set.
The extended nonnegative weights and empty block are harmless generalizations of the usual
premodification statement; the empty kernel is the identity after normalization.
`isSpecification_productWeightMeasure` proves the proper and nested consistent specification
under the measurable weight compatibility and finite nonzero normalizer hypotheses
(Georgii, 2nd ed., Definition 1.31 and Remark 1.32).
The proof exchanges the old and new coordinates by a measure-preserving finite product permutation
(`lintegral_extendSpin_swap`), extending the finite-spin sum argument to integrals.
The periodic Wilson heat-bath is an exact instance in
[`GaugeTheory/WilsonBlockHeatBath/ProbabilityKernel.lean`](../../MeasureTheory/GaugeTheory/WilsonBlockHeatBath/ProbabilityKernel.lean).

The Potts measures on a locally finite graph form a specification
(`isSpecification_pottsMeasure`). Let the graph be countable, `q ≥ 2` and `β ≥ 0`.

1. There is a Gibbs measure (`exists_isGibbsMeasure_potts`). For every spin `i`, the measures with
   the constant boundary condition `i` converge on local events to a Gibbs measure
   (`exists_isGibbsMeasure_potts_tendsto`).
2. There is exactly one Gibbs measure if and only if the spontaneous magnetization is `0` at every
   vertex (`existsUnique_isGibbsMeasure_potts_iff`). Then the measures in finite volume converge to
   it on every local event, uniformly in the boundary condition (`tendstoUniformly_pottsMeasure`).
3. If the spontaneous magnetization is not `0` at some vertex, the `q` Gibbs measures of item 1 are
   pairwise different (`exists_injective_isGibbsMeasure_potts`).
4. On `ℤ^d` with `d ≥ 2`, there is exactly one Gibbs measure for `β < β_c`, and there are at least
   `q` for `β > β_c` (`existsUnique_isGibbsMeasure_of_lt`, `exists_injective_isGibbsMeasure_of_lt`).
   At `β_c`, the Gibbs measure is unique if and only if the spontaneous magnetization at the origin
   is `0` (`integerLattice_existsUnique_isGibbsMeasure_iff`).
5. On `ℤ²`, there is exactly one Gibbs measure for `0 ≤ β < log (1 + √q)`, and there are at least
   `q` for `β > log (1 + √q)` (`integerLattice_two_potts_phaseTransition`).

Item 2 is due to Aizenman, Chayes, Chayes and Newman (1987). The proof is by the random-cluster
expansion, for any boundary condition. Given the set of the vertices which are joined to the outside
by open edges, the other spins have the free boundary condition. The probability that a vertex is
joined to the outside is largest for a constant boundary condition, and there it is proportional to
the magnetization. The spins are identified with the elements of a finite abelian group. Then the
configurations which are constant on the open edges form a group, and the lattice condition for the
number of clusters is replaced by `|H| |K| = |H ⊔ K| |H ⊓ K|` for subgroups.

The set of all Gibbs measures for `β > β_c`, and whether the Gibbs measure is unique at `β_c`, are
not treated here. For uniqueness by Dobrushin's condition, see
[`MeasureTheory/GaugeTheory/DobrushinComparison.lean`](../../MeasureTheory/GaugeTheory/DobrushinComparison.lean).

## The Ising model in a magnetic field

The directory [`Ising/`](Ising/README.md) covers the **theorem of Lee and Yang** on the zeros of the
partition function (`lee_yang`, `lee_yang_circle`). It follows that the ferromagnetic Ising model in a
magnetic field `h ≠ 0` has exactly one Gibbs measure on amenable, vertex-transitive graphs, at every
temperature (`existsUnique_isGibbsMeasure_ising`). On `ℤ²`, for `β ≠ log (1 + √2) / 2`, there is more
than one Gibbs measure if and only if `h = 0` and `β > log (1 + √2) / 2`
(`integerLattice_two_existsUnique_isGibbsMeasure_ising_iff`).

## Related formalizations

The Lean 4 repository [`zijie123123/Sharpness`](https://github.com/zijie123123/Sharpness)
(Apache-2.0) proves sharpness on `ℤ^d` for `d ≥ 2` in a finite-volume model. According to their
READMEs, [`nitromannitol/Lattice-Probability`](https://github.com/nitromannitol/Lattice-Probability)
(Apache-2.0) covers sharpness, Russo's formula, the Harris–FKG and BK inequalities and Kesten's
theorem, and [`tomhutchcroft/perclib`](https://github.com/tomhutchcroft/perclib) (Apache-2.0)
covers the Harris–FKG and BK inequalities, Russo's formula, sharpness, several lattice models and
results on `p_c(ℤ²)`; it also has a module on the Russo–Seymour–Welsh theorem.
[`PeaBrane/statmech-lean`](https://github.com/PeaBrane/statmech-lean) (Apache-2.0) covers
random-cluster measures on finite networks, with positive association, monotonicity and the
Edwards–Sokal coupling, results on Potts models on `ℤ^d`, and the existence of Gibbs measures for
interactions with finitely many spins.
[`YaelDillies/gibbs-measure`](https://github.com/YaelDillies/gibbs-measure) (Apache-2.0) develops
specifications as kernels, following Georgii's book.
[`mkaratarakis/HopfieldNet`](https://github.com/mkaratarakis/HopfieldNet) (MIT) has modules on
quasilocal specifications, the existence of Gibbs measures and their extremal decomposition.
[`zijie123123/PottsContinuity-lean`](https://github.com/zijie123123/PottsContinuity-lean) and
[`zijie123123/PottsDiscontinuity-lean`](https://github.com/zijie123123/PottsDiscontinuity-lean)
(both Apache-2.0) go much further on `ℤ²`. The first one proves `p_c(q) = √q / (1 + √q)` for
`q ≥ 1`, and that the phase transition of the random-cluster and Potts models is continuous for
`q ≤ 4`. According to its README, its proof of the value of `p_c(q)` also uses the method of
Duminil-Copin, Raoufi and Tassion. The second one proves that the free and the wired measure at
`p = √q / (1 + √q)` are different for `q > 4`. No code is taken from any of these.

## References

- H. Duminil-Copin, V. Tassion, *A new proof of the sharpness of the phase transition for Bernoulli
  percolation and the Ising model*, Comm. Math. Phys. 343 (2016) 725–745
  ([arXiv:1502.03050](https://arxiv.org/abs/1502.03050)).
- H. Duminil-Copin, V. Tassion, *A new proof of the sharpness of the phase transition for Bernoulli
  percolation on ℤ^d*, Enseign. Math. 62 (2016) 199–206
  ([arXiv:1502.03051](https://arxiv.org/abs/1502.03051)), Theorem 1.1.
- H. Duminil-Copin, *Sixty years of percolation*, Proc. ICM 2018
  ([arXiv:1712.04651](https://arxiv.org/abs/1712.04651)), Section 4.1.
- M. Aizenman, H. Kesten, C. M. Newman, *Uniqueness of the infinite cluster and continuity of
  connectivity functions for short and long range percolation*, Comm. Math. Phys. 111 (1987)
  505–531.
- A. Gandolfi, G. Grimmett, L. Russo, *On the uniqueness of the infinite cluster in the percolation
  model*, Comm. Math. Phys. 114 (1988) 549–552.
- R. M. Burton, M. Keane, *Density and uniqueness in percolation*, Comm. Math. Phys. 121 (1989)
  501–505.
- J. van den Berg, M. Keane, *On the continuity of the percolation probability function*, Contemp.
  Math. 26 (1984) 61–65.
- R. Cerf, *A lower bound on the two-arms exponent for critical percolation on the lattice*, Ann.
  Probab. 43 (2015) 2458–2480 ([arXiv:1306.3105](https://arxiv.org/abs/1306.3105)).
- G. Grimmett, *Percolation*, 2nd ed., Springer, 1999, Sections 8.2, 11.3, 11.7 and 11.8.
- L. Russo, *A note on percolation*, Z. Wahrsch. Verw. Gebiete 43 (1978) 39–48.
- P. D. Seymour, D. J. A. Welsh, *Percolation probabilities on the square lattice*, Ann. Discrete
  Math. 3 (1978) 227–245.
- B. Bollobás, O. Riordan, *A short proof of the Harris–Kesten theorem*, Bull. London Math. Soc. 38
  (2006) 470–484 ([arXiv:math/0410359](https://arxiv.org/abs/math/0410359)), Lemma 6.
- H. Kesten, *The critical probability of bond percolation on the square lattice equals 1/2*, Comm.
  Math. Phys. 74 (1980) 41–59.
- S. R. Broadbent, J. M. Hammersley, *Percolation processes. I. Crystals and mazes*, Proc. Cambridge
  Philos. Soc. 53 (1957) 629–641.
- M. V. Menshikov, *Coincidence of critical points in percolation problems*, Dokl. Akad. Nauk SSSR
  288 (1986) 1308–1311.
- M. Aizenman, D. J. Barsky, *Sharpness of the phase transition in percolation models*, Comm. Math.
  Phys. 108 (1987) 489–526.
- T. E. Harris, *A lower bound for the critical probability in a certain percolation process*, Proc.
  Cambridge Philos. Soc. 56 (1960) 13–20.
- C. M. Fortuin, P. W. Kasteleyn, J. Ginibre, *Correlation inequalities on some partially ordered
  sets*, Comm. Math. Phys. 22 (1971) 89–103.
- J. van den Berg, H. Kesten, *Inequalities with applications to percolation and reliability*, J.
  Appl. Probab. 22 (1985) 556–569.
- L. Russo, *On the critical percolation probabilities*, Z. Wahrsch. Verw. Gebiete 56 (1981)
  229–237.
- H. Duminil-Copin, A. Raoufi, V. Tassion, *Sharp phase transition for the random-cluster and Potts
  models via decision trees*, Ann. of Math. 189 (2019) 75–99
  ([arXiv:1705.03104](https://arxiv.org/abs/1705.03104)), Theorems 1.1, 1.2 and 1.6.
- R. O'Donnell, M. Saks, O. Schramm, R. A. Servedio, *Every decision tree has an influential
  variable*, Proc. 46th IEEE Symposium on Foundations of Computer Science (2005) 31–39
  ([arXiv:cs/0508071](https://arxiv.org/abs/cs/0508071)).
- M. Aizenman, D. J. Barsky, R. Fernández, *The phase transition in a general class of Ising-type
  models is sharp*, J. Stat. Phys. 47 (1987) 343–374.
- V. Beffara, H. Duminil-Copin, *The self-dual point of the two-dimensional random-cluster model is
  critical for q ≥ 1*, Probab. Theory Related Fields 153 (2012) 511–542
  ([arXiv:1006.5073](https://arxiv.org/abs/1006.5073)), Theorems 1–3.
- G. Grimmett, *The Random-Cluster Model*, Grundlehren 333, Springer, 2006, Chapters 2–6.
- G. Grimmett, *The stochastic random-cluster process and the uniqueness of random-cluster
  measures*, Ann. Probab. 23 (1995) 1461–1510.
- C. M. Fortuin, P. W. Kasteleyn, *On the random-cluster model I. Introduction and relation to other
  models*, Physica 57 (1972) 536–564.
- C. M. Fortuin, *On the random-cluster model III. The simple random-cluster model*, Physica 59
  (1972) 545–570.
- H. A. Kramers, G. H. Wannier, *Statistics of the two-dimensional ferromagnet. Part I*, Phys. Rev.
  60 (1941) 252–262.
- L. Onsager, *Crystal statistics. I. A two-dimensional model with an order-disorder transition*,
  Phys. Rev. 65 (1944) 117–149.
- R. Peierls, *On Ising's model of ferromagnetism*, Proc. Cambridge Philos. Soc. 32 (1936) 477–481.
- R. B. Potts, *Some generalized order-disorder transformations*, Proc. Cambridge Philos. Soc. 48
  (1952) 106–109.
- R. G. Edwards, A. D. Sokal, *Generalization of the Fortuin–Kasteleyn–Swendsen–Wang representation
  and Monte Carlo algorithm*, Phys. Rev. D 38 (1988) 2009–2012.
- R. Holley, *Remarks on the FKG inequalities*, Comm. Math. Phys. 36 (1974) 227–231.
- M. Aizenman, J. T. Chayes, L. Chayes, C. M. Newman, *Discontinuity of the magnetization in
  one-dimensional 1/|x − y|² Ising and Potts models*, J. Stat. Phys. 50 (1988) 1–40.
- M. Aizenman, J. T. Chayes, L. Chayes, C. M. Newman, *The phase boundary in dilute and random Ising
  and Potts ferromagnets*, J. Phys. A 20 (1987) L313–L318.
- H.-O. Georgii, O. Häggström, C. Maes, *The random geometry of equilibrium phases*, in: Phase
  Transitions and Critical Phenomena 18, Academic Press, 2001, 1–142
  ([arXiv:math/9905031](https://arxiv.org/abs/math/9905031)), Proposition 6.9 and Theorem 6.10.
- H.-O. Georgii, *Gibbs Measures and Phase Transitions*, 2nd ed., de Gruyter, 2011.
- R. L. Dobrushin, *The description of a random field by means of conditional probabilities and
  conditions of its regularity*, Theory Probab. Appl. 13 (1968) 197–224.
- O. E. Lanford, D. Ruelle, *Observables at infinity and states with short range correlations in
  statistical mechanics*, Comm. Math. Phys. 13 (1969) 194–215.
