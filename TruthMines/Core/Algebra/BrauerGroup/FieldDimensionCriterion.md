# Field cohomological dimension: Brauer and norm criteria

The three conditions, at a prime p different from the characteristic,
are equivalent:

* The actual absolute Galois group has `HasPCohomologicalDimensionLE p G 1`:
  continuous cohomology in every degree >1 vanishes for every discrete
  primary p-torsion module.
* The actual Brauer group of **every finite separable extension** of the
  ground field has trivial p-primary torsion.
* For every degree-p Galois extension of every such finite separable
  extension, the actual norm on units is surjective.

## Native interfaces and proof

* `FieldDimensionCriterion.lean`:
  `hasPCohomologicalDimensionLE_iff_finiteExtensionBrauer` and
  `hasPCohomologicalDimensionLE_iff_primeDegreeNorm` are the complete
  equivalences on any separable closure of the ground field.
  In the forward implication an arbitrary finite separable extension
  embeds in the closure; its Galois group is an actual open subgroup,
  and the dimension bound descends by continuous Shapiro.
  In the reverse implication, adjoining a primitive p-th root gives
  an open subgroup of index coprime to p; the Kummer criterion on its
  fixed field and restriction-transfer yield the constant Z/p H²
  test. This applies to every open subgroup, so the full previously
  established dimension criterion gives the result.
* `PrimeNormCriterion.lean`:
  `finiteExtensionBrauerPPrimaryTrivial_iff_primeDegreeNorm` is the
  Brauer-norm equivalence, valid even in the characteristic prime.
  A degree-p relative Brauer class is cyclic. Every primary Brauer
  class has a finite Galois splitting field. Pass to the Sylow fixed
  field, and split the remaining p-extension by induction along a
  tower of actual degree-p Galois extensions. The prime-to-p
  degree annihilation concludes the proof.
* `NativeUnitCohomology.lean`:
  `nativeUnitH2BrauerAddEquiv` is the actual H² unit-to-Brauer
  isomorphism on an arbitrary separable closure.
  `nativeRootH2_subsingleton_iff_brauer_pow` identifies triviality
  of root-of-unity H² with triviality of the genuine n-power
  kernel on the Brauer group via the native Kummer sequence.
* `Cohomology/TupleTransport.lean` strengthens the pre-existing
  vanishing transport to an additive isomorphism in every degree.
  `Cohomology/CohomologicalDimensionFunctorial.lean` proves topological
  group transport and open-subgroup inheritance.
  `Arith/GaloisSubgroupTransport.lean` gives the actual finite middle
  field open subgroup equivalence and shares the topology proof with
  the existing open-subgroup-to-fixed-field comparison.

The C1 and Tsen theorem at the non-characteristic prime now directly
uses the general Brauer criterion. Its separate characteristic-p
Artin–Schreier implication is unchanged.

## Classical references

* Gille–Szamuely, *Central Simple Algebras and Galois Cohomology*,
  first edition, Theorem 6.1.8 (Brauer, norm and cohomological-dimension
  criteria), [Chapter 6](https://www.math.ens.psl.eu/~benoist/refs/Gille-Szamuely.pdf#page=153).
* Ribes, *Introduction to Profinite Groups and Galois Cohomology*,
  Chapter V §3, Corollary 3.7 (the finite-separable-extension Brauer
  criterion), [text](https://www.tau.ac.il/~haran/Teaching/ProfiniteGroups/ribes.pdf).

The statements use the finite-separable-extension testing form; they
do not quantify over arbitrary infinite algebraic extensions. Only
the separate Brauer/norm equivalence, not the cohomological-dimension
equivalence, includes the characteristic prime. All field objects and
discrete coefficient modules have Lean universe zero, matching the
existing native continuous long exact sequence and dimension API.
