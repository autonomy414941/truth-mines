# Native continuous cochain transfer and change of group

**Classical source.** Neukirch–Schmidt–Wingberg,
*Cohomology of Number Fields*, 2nd ed., §1.5, Proposition 1.5.2,
pp. 48–49 ([source](https://www.mathi.uni-heidelberg.de/~schmidt/NSW2e/NSW2.3.pdf#page=62)).
The usual group-change operations commute with the connecting
homomorphisms of the genuine continuous cohomology long exact
sequence, as does the finite-index corestriction. For inflation the
invariant coefficient sequence must itself be exact.

## Entry points

* `ContinuousTransferCochain.lean` constructs the explicit standard
  homogeneous transfer chain map `continuousTransferTupleMap`.
  Given a locally constant H-equivariant function on (n+1)-tuples,
  its value on a G-tuple is the sum over the actual right cosets H\G:
  translate each vertex by the selected representative, retract each
  to H with the existing normalized equivariant retract, then apply
  the inverse representative action to the value. The precise
  formula is `continuousTransferTupleMap_eval`.
  `continuousTransferTupleMap_homology` proves that the chain map
  induces the already defined native corestriction, by the actual
  coinduced tuple comparison and the Shapiro prism homotopy.
* `NativeContinuousGroupConnecting.lean` provides
  `nativeContinuousConnecting_group_natural` for an arbitrary
  continuous group homomorphism and a compatible morphism of short exact
  coefficient sequences. It compares the native group-and-coefficient
  cochain maps and homology, so in particular applies to restriction,
  conjugation, or inflation with exact invariant coefficients.
  `nativeContinuousConnecting_restriction` gives the direct
  specialization; `nativeRestrictedSequence_shortExact` proves
  exactness of restricted coefficients.
* `ContinuousCoinducedExact.lean` proves that the actual coinduction
  preserves short exact coefficient sequences, by pointwise exactness
  and uniqueness of lifts and the existing preservation of epimorphisms.
  Evaluation and finite trace give actual morphisms of the respective
  coefficient sequences.
* `NativeContinuousTransferConnecting.lean` compares the actual
  chain transfer on the native algebraic cochain complex, proves its
  coefficient naturality, and proves
  `nativeContinuousConnecting_corestriction` in every degree. The
  exact coinduced sequence, Shapiro evaluation, and finite trace
  commute with the genuine connecting maps by the preceding native
  group-and-coefficient naturality theorem. Exactness and continuity
  for the restricted sequence are established by the preceding lemmas.
The definitions extend the existing native continuous cohomology and
long exact sequence packages, and do not replace them with a proxy.
The group-and-connecting-map comparison uses the existing universe-zero
native long-exact-sequence API. The homogeneous tuple formula and its
comparison with native transfer are universe-polymorphic.
