# Continuous cup product

**Classical source.** Neukirch–Schmidt–Wingberg, *Cohomology of Number
Fields*, 2nd ed., §1.4, Propositions 1.4.1–1.4.4, pp. 36–40
([source](https://www.mathi.uni-heidelberg.de/~schmidt/NSW2e/NSW2.3.pdf#page=51)),
and §1.5, Proposition 1.5.3, p. 49
([source](https://www.mathi.uni-heidelberg.de/~schmidt/NSW2e/NSW2.3.pdf#page=63)).
These modules construct the continuous cup product in the existing
native continuous cohomology and establish the ordinary-cohomology
product laws in these propositions.

## Entry points and proof architecture

* `ContinuousCupCochain`: `continuousTupleCupAt` is the homogeneous
  Alexander–Whitney cochain product, using its front and back blocks
  with exactly one shared vertex. `continuousTupleCupAt_d` proves the
  signed Leibniz identity, by splitting the alternating sum and
  cancelling the two terms at the shared vertex.
* `ContinuousCupHomology`: the actual cocycle modules, incoming
  boundaries, and their Mathlib homology quotients; the product sends
  a boundary in either factor (with the other factor a cocycle) to a
  boundary. `nativeContinuousCupAt` and `nativeContinuousCup` are the
  genuine bilinear products on existing `continuousCohomology`, with
  `nativeContinuousCupAt_class` computing the product on every pair of
  representatives.
* `ContinuousCupNaturality`: `tupleHomologyClass_map` and
  `nativeTupleClass_map` identify the actual induced maps on cocycles;
  `nativeContinuousCupAt_map` gives the full compatible group and
  coefficient change theorem. This encompasses coefficient naturality
  (1.4.2), restriction, conjugation and inflation (1.5.3(i)–(iii)).
* `ContinuousCupProjection`: subgroup cocycles are represented on
  ambient tuples via the existing Shapiro homotopy equivalence. The
  finite trace on these cochains commutes with a G-equivariant factor
  by its equivariance. `nativeContinuousCupAt_corestriction` is the
  all-degree native projection formula (1.5.3(iv)).
* `ContinuousCupConnecting`: the native short exact cochain sequence
  and the tuple short exact sequence are naturally isomorphic.
  `nativeConnecting_tuple_class` computes the actual connecting map
  by a cochain lift and its differential.
  `nativeContinuousCup_connecting_left` and
  `nativeContinuousCup_connecting_right` prove both connecting-map
  identities of 1.4.3, with the exact sign in the right factor.
* `ContinuousCupAssociative`: compatible triple pairings give
  `nativeContinuousCup_associative`. This module also supplies the
  zero-degree symmetry and `nativeContinuousTensorCup` for Mathlib's
  actual monoidal representation tensor product.
* `ContinuousCupDimensionShift` and `ContinuousCupGradedCommutative`:
  the actual first coinduced representation, its constant functions,
  and their quotient provide the ordinary dimension-shift sequence.
  Pairing pointwise extends a coefficient pairing and descends to
  these quotients. The proved coinduced acyclicity, actual connecting
  identities, and degree-zero symmetry yield
  `nativeContinuousCup_graded_comm` by induction, giving the Koszul
  sign in 1.4.4.

The homogeneous cochain construction, native product, associativity,
coefficient/group naturality and projection formula are
universe-polymorphic. Connecting-map compatibility and the graded
commutativity proof use the existing universe-zero native long exact
sequence and coinduced acyclicity. Graded commutativity applies to
compact topological groups with locally constant orbits in the
discrete coefficient representations, in particular the standard
profinite-group setting. Tate cohomology in negative degrees is not
part of this construction.

The proofs use the existing continuous cohomology, Shapiro and
corestriction definitions, not a different group-cohomology model.
