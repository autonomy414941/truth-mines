# Actual roots of unity and the geometric Tate coefficient comparison

Track 12.2, no new external mathematical result.

## Standard mathematical model

The roots-of-unity sheaf is the kernel of the power map of the
multiplicative group sheaf. On a scheme over a separably closed field
with invertible root order, the finite roots of unity give a constant
sheaf. A compatible sequence of primitive roots identifies the inverse
system with the residue system of the coefficient prime. Its inverse
limit is the integral Tate coefficient sheaf, and inverting the prime
gives the rational Tate coefficient sheaf.

The geometric Galois action is not defined on these roots by declaring
a scalar character. The action is induced by the pullback of sections
along the actual geometric scheme automorphisms and their base-change
projections. Under a chosen primitive root basis, the scalar appearing
in this action is the native cyclotomic character. The comparison
therefore intertwines the ordinary coefficient cohomology with twist
one and the cohomology of the actual Tate coefficient sheaf.

References for the standard constructions:

- The Stacks Project, [Section 59.28, Tag 03PK](https://stacks.math.columbia.edu/tag/03PK),
  for the roots-of-unity functor and its multiplicative-group kernel.
- P. Deligne, *Étale Cohomology: Starting Points*, in *Cohomologie
  étale*, SGA 4½, §II.4.5(b) for the natural Galois action on the roots
  of unity in the finite étale sheaf correspondence.
- B. Bhatt and P. Scholze, [The pro-étale topology for schemes](https://arxiv.org/abs/1309.1198),
  §§4.2, 6.8, for the pro-étale site and the actual continuous adic
  coefficient sheaves. The discrete and integral/rational comparison
  of these coefficient sheaves is the previously established
  [AdicCoefficientComparison](AdicCoefficientComparison.md).
- The Stacks Project, [Section 64.29, Tag 03VJ](https://stacks.math.columbia.edu/tag/03VJ),
  for the cyclotomic scalar convention of the Tate twist.

## Formal entry points

- [LocalRootUniqueness.lean](LocalRootUniqueness.lean),
  [GeometricRootSections.lean](GeometricRootSections.lean):
  a root of invertible order in a local ring is determined by its
  residue among roots of the same order. A root section of an actual
  scheme over a field with a primitive root is locally a scalar power
  of that root in the Zariski topology. The comparison uses actual
  global sections, residue fields, stalks and open immersions.
- [ProEtaleRoots.lean](ProEtaleRoots.lean):
  `gmProEtaleSheaf` is the already representable multiplicative group
  on Mathlib's actual small pro-étale site, in its lifted abelian
  coefficient category. `muProEtaleSheaf` is its categorical
  power-map kernel, with the actual root section and its faithful
  restriction map.
- [GeometricMuComparison.lean](GeometricMuComparison.lean):
  `geometricRootSepClosedIso` is the canonical isomorphism from the
  genuine constant root sheaf to that kernel, over a separably closed
  field of characteristic prime to the root order. It is induced by
  the actual base-field map into sections, not by an axiom of local
  constancy.
- [ProEtaleTateTower.lean](ProEtaleTateTower.lean):
  `finiteMuDiagram` uses the true power transitions. The canonical
  geometric constant comparison is an isomorphism of the whole
  inverse system, respecting every transition.
- [GeometricTateBasis.lean](GeometricTateBasis.lean):
  `integralTateSheaf` is the actual inverse limit;
  `rationalTateSheaf` is its sequential sheaf localization.
  `integralGeometricTateIso` and `rationalGeometricTateIso` identify
  these with the existing native adic coefficient sheaves, for any
  compatible primitive root basis. The finite basis uses Mathlib's
  primitive-root equivalence with the residue group.
- [ProEtaleTatePullback.lean](ProEtaleTatePullback.lean):
  actual restriction along every scheme morphism, with preservation
  of kernels by the right adjoint, compatibility of all finite power
  transitions, the genuine integral limit map and the rational
  localization map. The construction does not require a right adjoint
  to preserve colimits.
- [GeometricTateGalois.lean](GeometricTateGalois.lean):
  `finiteTateBasis_galois` compares the actual finite root pullback
  with the finite cyclotomic character in a primitive root basis.
  The base-change projection identity is proved on the actual
  schemes; the action on field roots is Mathlib's native cyclotomic
  character.
- [GeometricTateCohomology.lean](GeometricTateCohomology.lean):
  `integralGeometricTate_galois` and
  `rationalGeometricTate_galois` extend that comparison to the actual
  integral and rational sheaves, and
  `integralGeometricTateCohomology_galois`,
  `rationalGeometricTateCohomology_galois` give the comparison on
  genuine Ext sheaf cohomology in every degree. The fixed-class
  criterion `geometricTateInvariant_iff` identifies the existing
  invariant submodule for twist one with classes fixed by the
  geometric automorphisms on the true rational Tate cohomology.
- [GeometricTatePrimitiveBasis.lean](GeometricTatePrimitiveBasis.lean):
  uses the existing [arithmetic primitive Tate tower](../../NumberTheory/PadicHodge/TatePrimitiveTower.lean)
  to supply the compatible primitive roots in every separable closure,
  proving compatibility with all geometric power transitions.
  `geometricIntegralTateBasis_galois`,
  `geometricRationalTateBasis_galois`, and
  `geometricRationalTateBasis_invariant_iff` give the cohomology
  comparison and the fixed-class equivalence without assuming that
  the user supplies such a tower.

The initial finite root-sheaf construction and geometric constant
comparison are universe-polymorphic. The finite field power tower
and its scalar basis, and the resulting Tate Galois comparison, use
the universe-zero field API of the existing arithmetic Tate module.
No smoothness, properness, finite type, connectedness, or finite
cohomological dimension assumption is used. The base-field
characteristic must be different from the coefficient prime.

This does not construct the cycle-class map, prove higher twists by
tensor powers, prove proper/smooth base change or Poincaré duality, or
claim that higher cohomology commutes with a limit or localization.
It uses the native pro-étale cohomology, not a general comparison
with étale cohomology.
