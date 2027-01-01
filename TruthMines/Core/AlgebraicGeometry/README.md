# Algebraic geometry

## Hodge theory and Hochschild geometry

[Hodge/](Hodge/README.md) is the shared home for polarized complex tori
and Riemann period relations, Poincaré reducibility, Dolbeault and de
Rham calculus, Chern–Weil theory, graded Poincaré duality, geometric
HKR and Atiyah classes, and semiregularity. These modules retain their
existing theorem statements and proofs under the
`TruthMines.Core.AlgebraicGeometry.Hodge` namespace. This places Hodge
theory alongside the actual scheme-module infrastructure it uses (for
example, the [geometric Atiyah conormal kernel](Hodge/HKR/GeometricAtiyahConormalKernel.lean)
uses [scheme-module kernel sections](SchemeModuleKernelSections.lean)).
The relocation changes the canonical home, not the import graph. See
the Hodge catalog for the detailed module and declaration index.

## Étale cohomology, algebraic cycles, and motivic geometry

[EtaleMotives/](EtaleMotives/README.md) is the canonical home for the
existing étale and pro-étale sites, discrete and adic coefficient
cohomology, Kummer exactness and geometric Tate sheaves, integral Chow
groups and exterior products, flat pullback and proper pushforward,
Chern classes and projective bundles, deformation to the normal cone,
Segre classes, and refined Gysin and intersection theory. The modules
retain their existing definitions and proofs in the
`TruthMines.Core.AlgebraicGeometry.EtaleMotives` namespace. See the
linked catalog for the detailed module and theorem index.

## Blowups of closed subschemes

[Blowup](Blowup/README.md) constructs the Rees blowup of an arbitrary closed subscheme, proves its effective Cartier universal property and flat base change, and identifies its restriction away from the centre.

## Affine faithfully flat descent for quasi-coherent sheaves

[AffineQuasicoherentDescent.lean](AffineQuasicoherentDescent.lean) proves the
single-cover form of [Stacks Project, Lemma 35.5.1 (Tag 023S)](https://stacks.math.columbia.edu/tag/023S):
for any faithfully flat homomorphism of commutative rings, the actual
geometric pullback functor on quasi-coherent modules over the corresponding
affine schemes is an equivalence with the category of ordinary descent
data whose local module is quasi-coherent.

The headline is
`TruthMines.Core.AlgebraicGeometry.AffineModuleDescent.faithfullyFlat_geometricAffineQCDescent`.
The equivalent geometric hypotheses are accepted directly by
`flatSurjective_geometricAffineQCDescent`. The functor `affineGeometricQCComparison` has the genuine scheme-module
category as source and the full subcategory of Mathlib's native geometric
`Pseudofunctor.DescentData` as target. All test schemes and their spans are
allowed in the target, not just spectra of rings. The hypothesis is
faithful flatness of the actual ring map; no effectivity or coherence is
assumed. The equivalence itself is available as
`faithfullyFlat_geometricAffineQCEquivalence`. This is the one-cover case to which the cited lemma reduces the
finite affine-family case. The finite-family reduction and extension to
nonaffine base schemes are not asserted here.

The proof uses the following integrated components.

- [AffineQuasicoherentComparison](AffineQuasicoherentComparison.lean):
  the pullback and direct-image formulas for associated modules
  ([Stacks, Lemma 26.7.3, Tag 01I9](https://stacks.math.columbia.edu/tag/01I9)),
  and their comparison on the actual quasi-coherent full subcategories.
- `qcSectionExtend_isIso`: the extension-of-scalars comparison induced
  by the genuine scheme adjunction unit. Its value on a pure tensor with
  scalar one is specified by `qcSectionExtend_one`.
- `actualQC_baseChange`: the canonical Beck--Chevalley mate on every
  affine pullback is an isomorphism. The proof identifies its map on
  global sections with the existing actual module base-change map.
- `qcPullbackComonadic` and `faithfullyFlat_affineQCDescent`: faithful
  flatness gives the finite-limit preservation and conservativity needed
  for the comonadic comparison; the existing Bénabou--Roubaud theorem
  identifies it with ordinary descent over affine spans.
- [CechReindex](../CategoryTheory/CechReindex.lean): the comparison with
  genuine geometric descent data on all spans. The chosen double and
  triple intersections are carried to genuine pullbacks, and the
  geometric comparison functor is identified with the affine comparison,
  not merely an abstract equivalence of their target categories.

The generic constructions in
[RestrictedAdjunction](../CategoryTheory/RestrictedAdjunction.lean),
[DescentMates](../CategoryTheory/DescentMates.lean), and
[AffineSectionBaseChange](../CategoryTheory/AffineSectionBaseChange.lean)
are used by this proof. The starting module descent theorem is already
present in [ModuleDescent](../Algebra/ModuleDescent.lean), corresponding to
[Stacks, Proposition 35.3.9, Tag 023N](https://stacks.math.columbia.edu/tag/023N).

## Regularity of smooth algebras and schemes

`SmoothRegular.lean` proves that a smooth algebra over a regular ring is
regular (Stacks Project, [Algebra, Lemma 10.163.10](https://stacks.math.columbia.edu/tag/0336))
and that a scheme smooth over a field has regular local stalks
([Varieties, Lemma 33.25.3](https://stacks.math.columbia.edu/tag/056S)).
The proof uses standard étale polynomial charts and ascent through flat
unramified local maps; both the ring and scheme conclusions use Mathlib's
native regularity predicates.
