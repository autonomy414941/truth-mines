# Continuous cohomology as derived invariants

**Source.** J. S. Milne, *Class Field Theory*, Chapter II §4,
p. 87 (The Cohomology of Profinite Groups),
[course notes](https://www.jmilne.org/math/CourseNotes/CFT.pdf#page=96).
Compare the definition of derived invariants in
[Stacks Project, Definition 59.57.2](https://stacks.math.columbia.edu/tag/04JR)
and the discussion of continuous cochains in
[§59.58](https://stacks.math.columbia.edu/tag/0DVG).

The classical result constructs the abelian category of discrete
continuous G-modules with enough injectives and identifies cohomology
defined by continuous cochains with the right derived functors of
taking G-invariants. There is no finiteness or torsion restriction
on the discrete coefficient module. The comparison here works for
any compact locally compact topological group with integral
coefficients in the small universe; in particular it applies to
profinite groups. The discrete representation category and the
degreewise homogeneous resolution are universe-polymorphic.

Import `TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.DiscreteContinuousDerived`.

## Complete mathematical comparison

* `DiscreteContinuousRep G` is the full subcategory of the actual
  native integral representations whose orbit maps are locally
  constant. Its abelian structure and exact faithful inclusion
  are constructed from stability under subobjects, quotients and
  finite limits. `discreteContinuousForget G` is the exact ordinary
  underlying-module functor.
* `discreteContinuousCoinductionAdjunction` is the actual continuous
  coinduction right adjoint, with unit the inverse orbit map and
  counit evaluation at the identity. Coinduction is exact and
  preserves injectives; the adjunction gives enough injectives
  in the discrete continuous category.
* `discreteContinuousResolutionι_quasiIso` is the genuinely augmented
  homogeneous resolution. Its unaugmented term in degree n consists
  of the existing native continuous functions iterated n+1 times.
  Exactness is detected by the actual forgetful module functor,
  using the existing evaluation-at-identity contraction.
* `discreteContinuousDiagonalUntwist` identifies the diagonal action
  on the first homogeneous term with actual continuous coinduction
  from its underlying discrete module. Its inverse multiplies by
  the evaluation-argument action. Hence
  `discreteContinuousResolutionAcyclic` proves acyclicity of every
  unaugmented term for the actual right derived invariants, not
  just vanishing of a differently defined cochain model.
* `discreteContinuousDerivedInvariantsNaturalPlusIso` is the
  natural isomorphism in the native bounded-below derived category:
  total right derived invariants on a degree-zero object are
  represented by its actual continuous homogeneous cochain complex.
  It incorporates the native coefficient cochain maps.
* `discreteContinuousRightDerivedIso` and
  `discreteContinuousRightDerivedIso_hom_naturality` identify all
  ordinary higher right derived invariants with the actual
  `continuousCohomology n (discreteTopRep A.obj)` of Mathlib, after
  forgetting its topology. The latter proves naturality for
  Mathlib's genuine coefficient morphism in every degree.

## Reuse and scope

Mathlib's `TopRep`, `resolutionX`, `resolutionMap`,
`homogeneousCochains` and `continuousCohomology` remain the actual
cochain and cohomology constructions. The existing Core
`nativeDiscreteCochainsFunctor` is used directly. This is not a
different definition of continuous cohomology.

The existing field-specialized `DiscreteGaloisModule` and its
degreewise homogeneous resolution now specialize the universe-
polymorphic general definitions and retain their original public API.
The former general compact-source discreteness and native
augmentation-exactness facts are extracted unchanged into
`NativeDiscreteResolution` and used by the existing field comparison,
so the general construction need not import the field-site
equivalence. Thus there is one generic discrete coefficient category
and one generic homogeneous resolution, rather than duplicate
field-specific and topological-group definitions.

The generic total acyclic-resolution comparison uses the existing
bounded-below acyclicity and derived-composition machinery.
`DerivedPlusHigherNaturality` verifies naturality of the adopted
`derivedPlusHigherIso` comparison through actual
augmentation-compatible injective-resolution morphisms. It does not
introduce a second notion of derived functor or another resolution.

Mathlib already defines the continuous cohomology groups, and Core
already proves the field-specific étale comparison and native
coinduced cochain acyclicity. The additional theorem here concerns
the actual general abelian category of discrete continuous integral
representations, its actual enough-injectives structure, the
canonical right derived functors in that category, and their
natural comparison to the existing continuous cochain groups.
No assertion about nondiscrete coefficient modules or the continuous
Hochschild--Serre spectral sequence is made here.
