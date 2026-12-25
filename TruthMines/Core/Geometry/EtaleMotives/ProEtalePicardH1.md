# Geometric Hilbert 90 on the pro-étale site

For every scheme X, not assumed quasi-compact, separated, Noetherian,
normal, or over a field, the native group of isomorphism classes of
actual invertible X-module sheaves is isomorphic to

    H¹(X_proet, G_m).

The map is the already existing `lineBundleProEtaleClass`; it is not
a newly chosen isomorphism of the groups. The finite Kummer sequence is
then expressed on that actual Picard group using the existing root
sheaves and the existing first Chern class.

## Mathematical sources and declarations

- [Stacks, Definition 61.12.1](https://stacks.math.columbia.edu/tag/0989)
  (pro-étale covering), and §61.12, standard affine coverings:
  `PicardDescent.precover_refine`, `finite_affine_refine`,
  `single_affine_chart`. For an affine object the finite number of
  affine opens comes from the quasi-compact family property itself.
- [Stacks, Lemma 35.5.1](https://stacks.math.columbia.edu/tag/023S)
  (faithfully flat descent of quasi-coherent sheaves) and
  [Theorem 59.24.1](https://stacks.math.columbia.edu/tag/03P7)
  (Picard groups). The proof uses the effective affine case already
  formalized in Core. In `PicardDescent.proTorsorZariskiLocallyInhabited`,
  the pro-étale G_m torsor's genuine unit transition on double overlaps
  produces a descent datum on the trivial module; the descended module
  is Zariski locally free of rank one; the resulting unit coordinates
  match and glue the original torsor's sections. The argument uses
  genuine weakly étale morphisms, not an open-image assumption.
- The multiplicative-group case of the degree-one comparison with
  the étale site (cf. Stacks §61.19,
  [Lemmas 61.19.1 and 61.19.6–7](https://stacks.math.columbia.edu/tag/099R)):
  `PicardDescent.picardAddEquivProEtaleH1` and
  `etaleProEtalePicardComparison_lineBundle`. The direct proof above
  establishes Zariski-local triviality for this specific coefficient.
  The comparison of the degree-one groups is through Picard classes;
  no identification of the comparison with an independently constructed
  derived inverse-image functor, or all-degree comparison for general
  sheaves, is asserted.
- [Stacks §59.28](https://stacks.math.columbia.edu/tag/03PK)
  (Kummer theory), the degree-two short exact sequence for the
  multiplicative group and roots of unity:
  `PicardDescent.picardKummer_shortExact`, with modulus l^n and l
  invertible, including n = 0. The injection is exactly the finite
  Kummer first Chern class on actual Picard classes.

Bhatt–Scholze, *The pro-étale topology for schemes* (Astérisque 369,
2015), §4.1 and §5.1–5.2
([author's version](https://arxiv.org/abs/1309.1198)) provide the
general context for the pro-étale topology and the classical coefficient
comparison.

## Native implementation

The affine descent and unit-cocycle arguments already used for the
small étale Picard comparison are consolidated: `UnitCocycleDescent`
and `SiteUnitCocycle` contain the general descent machinery;
`EtaleTorsorOverlap`, `EtaleTorsorDescent`, `EtaleTorsorRebase`, and
`EtaleTorsorTriviality` specialize it to the existing étale API.

`ProEtaleZariskiTorsors` uses the actual ordinary opens functor into
the small pro-étale site. Although the adic coefficient category uses
a larger universe, the original torsor's fibers are small: if
inhabited, the unit group acts simply transitively, and otherwise the
fiber is empty. Mathlib's functor shrinking and sheaf invariance under
natural equivalence transport the actual restricted carrier.

The existing frame class equals the original pro-étale torsor class
by explicit refinement (`ProEtaleFrameTorsorComparison`); restriction
of an actual pro-étale coboundary shows injectivity
(`ProEtaleFrameCocycleRestriction`). The proof of surjectivity uses
the descended module with its genuine frame torsor, not a presentation
of an abstract H¹ group by assumption.

The degree-two Kummer short exact sequence uses the kernel and
connecting map of the existing actual finite Kummer short complex.

## Scope and prior art

Mathlib's existing scheme, small pro-étale site and precoverage,
finite coproduct, actual sheaf and Ext cohomology APIs are used
directly. Existing Core modules supply affine faithfully flat descent,
Zariski frame torsor classification, small étale Hilbert 90,
pro-étale frame cocycles, and the genuine finite Kummer sequence.
The new mathematical content is the pro-étale Zariski-local
triviality and full arbitrary-scheme Picard identification on the
native coefficient, including the Picard-group Kummer sequence.
No general comparison for unrelated coefficients or higher cohomology
is claimed.
