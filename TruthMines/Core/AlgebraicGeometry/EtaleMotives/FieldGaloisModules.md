# Abelian field étale sheaves and discrete Galois representations

Foundation Track 12, item 2. This is the classical Galois interpretation
of abelian étale sheaves over a field, on the genuine small étale site.
For every field K and separable closure Ω, let G = Gal(Ω/K) have its
Krull topology. There is no perfection, characteristic, finite module,
or torsion restriction. The module category is the full subcategory of
Mathlib's integral representations whose orbit maps are locally
constant, precisely the continuity hypothesis of the existing
discrete-to-topological representation and continuous Galois cochain
package.

## Main results

* [FieldGaloisPoint.lean](FieldGaloisPoint.lean): the actual forgetful
  fibre of the finite continuous Galois site is a Mathlib site point.
  Finite cosets of open subgroups, pointed by the identity coset, form a
  small cofiltered initial system of its pointed neighbourhoods.
  Covering sieves are precisely jointly surjective on the finite fibres.
* [FieldGaloisStalk.lean](FieldGaloisStalk.lean): the point's genuine
  filtered abelian-group colimit has a native integral representation,
  with the Galois automorphism moving the point of a germ. Its orbit maps
  are locally constant. Sheaf morphisms give equivariant linear maps
  functorially.
* [FieldGaloisModuleSheaf.lean](FieldGaloisModuleSheaf.lean): for an
  arbitrary discrete continuous module, its inverse sheaf is the group
  of equivariant functions on each finite Galois set. The actual
  jointly-surjective topology gives effective descent: matching
  functions are independent of a lift by refinement to a common
  transitive coset, glue to an equivariant function, and glue uniquely.
* [FieldGaloisReconstruction.lean](FieldGaloisReconstruction.lean):
  the section-to-germ-function homomorphism is bijective for any
  abelian sheaf on the finite Galois site. The separated sheaf condition
  proves injectivity. Local representatives of equivariant germs on
  transitive cosets yield a covering sieve and compatible family.
* [FieldGaloisModuleEquivalence.lean](FieldGaloisModuleEquivalence.lean):
  evaluating germs of equivariant functions recovers any original
  module, using its vectors' open stabilizers and transitive
  neighbourhoods. The two natural isomorphisms satisfy the equivalence
  identity. The headline `fieldEtaleAbelianGaloisEquivalence` is the
  category equivalence from actual small étale abelian sheaves to
  native `Rep ℤ G` with locally constant orbit maps, via the accepted
  `fieldEtaleAbSheafGaloisSiteEquiv`.
* [FieldGaloisGeometricStalk.lean](FieldGaloisGeometricStalk.lean):
  the finite Galois neighbourhoods are realized as native étale schemes,
  with geometric fibres identified naturally and equivariantly.
  Cover density gives an initial fully faithful functor on pointed
  neighbourhood categories. Consequently `fieldEtaleStalkNatIso`
  is the canonical natural isomorphism of the actual stalk functors;
  `fieldEtaleStalkComparison_smul_germ` identifies the action with
  precomposition by the geometric Galois automorphism.
* [FieldGaloisGlobalSections.lean](FieldGaloisGlobalSections.lean):
  `fieldEtaleGlobalSectionsEquiv` identifies actual global sections
  with the invariant submodule of the discrete representation, by
  taking germs at the terminal neighbourhood. Its comparison is natural
  for all morphisms of abelian sheaves.
  `fieldEtaleHZeroGaloisEquiv` is the corresponding additive
  isomorphism for Core's native `etaleH` in degree zero.

These are the abelian comparison of Stacks 59.59.1, the global-section
assertion of Lemma 59.56.5 (04JM), and the degree-zero assertion of
Lemma 59.59.2(2) (03QU). In particular, the result is
not merely a correspondence between finite sets or finite coefficients.
It uses the existing native schemes, finite Galois actions, transported
topology, and geometric point. The [all-degree comparison](FieldEtaleContinuousCohomology.md) identifies
actual étale cohomology with the native continuous cochain model.
Geometric base change, duality, and cycle-class maps on general schemes
are separate results.

## References and formalization context

* [Stacks Project, Theorem 59.56.3 (03QT)](https://stacks.math.columbia.edu/tag/03QT),
  Galois interpretation of sheaves over a field.
* [Stacks Project, Section 59.59 (03QQ)](https://stacks.math.columbia.edu/tag/03QQ),
  especially Lemmas 59.59.1 and 59.59.2(2).
* [Stacks Project, Lemma 59.56.5 (04JM)](https://stacks.math.columbia.edu/tag/04JM),
  the global-sections comparison.
* [Core's finite étale Galois theory](FieldGalois.md), direct input.
* [AxiomMath/Stacks, StalkEquivalence/AbelianSheafStalk.lean at 0fda2261](https://github.com/AxiomMath/Stacks/blob/0fda2261/StacksFrontier/AlgebraicGeometry/EtaleCohomology/StalkEquivalence/AbelianSheafStalk.lean)
  registers a related formalization with its own small-site presentation
  and continuous-module encoding. The present contribution is an
  independent proof integrated with Core's existing Mathlib site and
  native integral representation types. It makes no claim of novelty
  of the mathematical theorem or priority of formalization, and does
  not incorporate that external implementation.
