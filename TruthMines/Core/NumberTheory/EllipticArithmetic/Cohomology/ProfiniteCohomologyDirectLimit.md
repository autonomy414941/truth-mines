# Continuous group cohomology via finite quotients

Source: J. S. Milne, [Class Field Theory](https://www.jmilne.org/math/CourseNotes/CFT.pdf),
Chapter II, Proposition 4.2. For a profinite group $G$ and a discrete
continuous $G$-module $A$, the canonical inflation maps give
$$
  \varinjlim_{N} H^n(G/N,A^N) \simeq H^n_{\mathrm{cts}}(G,A)
$$
in every degree. Here $N$ runs over all open normal subgroups in reverse
inclusion. The formalization works for modules over any discrete commutative
coefficient ring.

## Public entry points

- `openNormalQuotient_finite`: the actual open-normal quotient of a compact
  group is finite.
- `finiteQuotientCohomologyStage`, `finiteQuotientCohomologyStageMap`, and
  `finiteQuotientCohomologyDirectedSystem`: ordinary group cohomology, the
  ordinary inflation maps with inclusion of invariant coefficients, and
  their actual directed-system laws.
- `finiteQuotientCohomologyEquiv`: the linear isomorphism from the module
  direct limit of those ordinary group cohomologies to native continuous
  cohomology, for every natural number degree.
- `finiteQuotientCohomologyEquiv_of`: on each direct-limit generator this
  isomorphism is the native inflation map, following the canonical discrete
  group comparison.
- `discreteContinuousCohomologyEquiv` and
  `discreteContinuousCohomologyEquiv_natural`: continuous homogeneous
  cohomology on a discrete group is ordinary inhomogeneous group cohomology,
  naturally in both the group and the coefficient map.

All declarations above lie in
`TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology` and are available
by importing its `ProfiniteCohomologyDirectLimit` module.

## Proof

A genuine homogeneous cochain is evaluated on a tuple. For discrete groups,
the partial-product coordinates give an invertible map to the ordinary
inhomogeneous complex. The face maps agree with its actual differential.
For compact zero-dimensional groups, the existing finite-tuple descent
lemma applied to the continuous evaluation gives a single open normal
subgroup, and equivariance forces the descended values to be fixed by
that subgroup. Inflation on cochains is injective because quotient tuples
have lifts. The underlying module complexes therefore form a directed
union, with every cochain coming from a finite stage.

A cycle of the target has a representative at a stage because the cochain
inclusion is injective. If a stage cycle becomes a boundary in the target,
its primitive descends to another stage, and their common refinement
already witnesses that it is a boundary. This proves the canonical
direct-limit homology equivalence. Applying it to the genuine quotient
complexes yields the theorem and its precise inflation formula.

The group, quotient, invariant modules, ordinary cohomology, topological
representation, native homogeneous cohomology, and module direct limit are
existing definitions. In the usual classical case the coefficient action
has locally constant orbits, and joint continuity is certified by the
existing `discreteTopRep_action_continuous`. The native complex comparison
itself does not require the orbit hypothesis. No restriction to a fixed
degree, finite coefficient group, or field-unit representation is imposed.
The existing `NativeBar.resolutionEval` API, differential and tuple
homeomorphism in `ContinuousTwo` are generalized in their coefficient ring
and universe, not reimplemented. Both the earlier degree-two development
and the all-degree comparison now use that single evaluator. The earlier
`FiniteStageCochains` tuple lemmas are reused with their universe parameters
generalized. The existing degree-two Brauer result remains unchanged. The module does not claim a multiplicative structure or a
spectral-sequence comparison.
