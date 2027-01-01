# Functorial pro-étale cohomology and geometric Galois actions

Track 12.2, on the native Mathlib small pro-étale site. This package gives
the actual inverse-image morphism of sites and its cohomological pullback
for all scheme morphisms. It is a classical infrastructure result.

## Interfaces

* `ProEtalePullback.lean`: `proBase f` is base change of weakly étale
  schemes, with proofs that it preserves finite limits and covering
  sieves. The resulting `invImage f` on abelian sheaves is an exact
  additive left adjoint of `pushImage f`. The proof handles the actual
  larger object than morphism universe of the small pro-étale site via
  pointwise filtered-colimit exactness in abelian groups. Mathlib's
  `lanEvaluationIsoColim` and `lan_preservesFiniteLimits_of_flat` concern
  small categories; the present pointwise argument handles the different
  object and morphism universes of the native site.
* `ProEtaleFunctoriality.lean`: the canonical isomorphisms `invId` and
  `invComp`, induced from the universal scheme pullbacks and the
  adjunction, and compatibility of adjoint transposition.
* `ProEtaleConstantPullback.lean`: pullback sends the constant integral
  generator of the Ext cohomology to the constant integral generator.
  `constantForward` and `constantBack` are mutually inverse; both are
  compatible with identities and composition. The comparison is derived
  from the actual constant presheaf's sheafification and terminal-object
  evaluation, not an additional assumption.
* `AdicCoefficientCohomology.lean`: for any topological commutative
  coefficient ring R, the sheaf U ↦ C(U,R) is Mathlib's continuous-map
  sheaf restricted to the small pro-étale site. `CoeffCohomology R X n`
  is its native Ext sheaf cohomology in degree n, with scalar
  multiplication induced by the scalar endomorphisms of this sheaf.
  The integral case is definitionally Mathlib's
  `AlgebraicGeometry.Scheme.ellAdicSheaf` and `Scheme.EllAdicCohomology`.
  `RationalEllAdicCohomology` uses the actual p-adic field Q_l.
  For R = ℤ the additive group's integer-module structure is unique
  (`AddCommMonoid.subsingletonIntModule`); no definitional equality of
  different presentations of that structure is asserted.
* `AdicCoefficientPullback.lean`: `coefficientForward R f` is obtained
  from precomposition with the first projection of the base-change
  square, by the exact inverse-image adjunction. It respects identity,
  composition, and coefficient scalars.
* `AdicExtTransport.lean` and `AdicCohomologyFunctor.lean`: the linear
  pullback `cohomPullback R f n : H^n(Y,R) →ₗ[R] H^n(X,R)` is defined
  by the actual exact functor on Ext and the constant and coefficient
  comparisons in degree zero. `proEtaleInverseImage_exact` states the
  exactness and additivity theorem, and `sheafCohomPullback` is the
  direct pullback for every abelian sheaf, without specialized coefficients.
  The endpoint transport is a general exact-functor construction with
  arbitrary endpoint maps, unlike the specialized HKR trace/transport
  constructions. The identity and composition laws give
  the contravariant functor to coefficient modules. The native
  integral specialization is `ellAdicPullback`.
* `AdicDegreeZero.lean`: the native Ext degree-zero equivalence is
  coefficient linear, identifying cohomology with C(X,R) and giving a
  nontriviality witness for nonempty X and nontrivial R. Under this
  equivalence the actual pullback becomes precomposition with the
  underlying continuous map of the given scheme morphism.
* `AdicChangeCoefficients.lean`: every continuous ring homomorphism
  R → S induces a semilinear map in all degrees by postcomposition
  on coefficient functions. These maps commute with every scheme
  pullback, including the native integral-to-rational map.
* `AdicGeometricGalois.lean`: `geometricScheme` is
  X ×_(Spec K) Spec Ω, and `geometricAutomorphism` acts by identity on
  the first factor and Spec(σ) on the second. The construction uses the
  geometric point and its actual morphisms in the existing finite
  étale Galois equivalence; degree-zero evaluation at these geometric
  points satisfies the expected permutation-action formula.
  Contravariant pullback gives the left algebraic Galois representation `geometricCohomologyRepresentation`, in every degree
  and for every K-scheme. For Ω a separable closure and l nonzero in Ω,
  the genuine cyclotomic character acts on l-power roots of unity and
  is continuous for the Krull topology (without asserting continuity of
  higher cohomology representations). The character interface is guarded
  by the separable-closure and invertible-prime assumptions; the native
  unrestricted character's fallback on fields missing enough roots is
  not used.
  `twistedGeometricCohomology` is the representation model of the Tate
  twist (using the scalar cyclotomic character); `geometricTateInvariants`
  is the native Mathlib `Representation.invariants` submodule. The zero
  twist and addition of twist exponents are verified, and the actual
  integral-to-rational change-of-coefficients map is Galois equivariant.

## Scope and remaining work

The rational coefficient sheaf here is the pro-étale sheaf of continuous
Q_l-valued functions, not the discrete constant sheaf on the étale site
and not a formal symbol for a vector space. The comparison with classical
finite-level inverse systems, commutation with rationalization (although
the natural coefficient map is proved), proper and smooth base change,
finite-dimensionality, higher Galois continuity,
Poincaré duality and a cycle-class map have not been established here.
The Tate twist is stated at the representation level; comparison to the
cohomology of a Tate-twisted coefficient sheaf is a further theorem.
Over a possibly imperfect ground field we use a separable closure rather
than silently using invariance under purely inseparable extension.

## References and existing formalizations

* Stacks Project, Lemmas 61.12.16(2) and 61.12.17,
  https://stacks.math.columbia.edu/tag/098T and
  https://stacks.math.columbia.edu/tag/098U (morphism of small pro-étale
  sites via base change and composition).
* Bhargav Bhatt and Peter Scholze, The pro-étale topology for schemes,
  https://arxiv.org/abs/1309.1198, Lemma 4.2.12 and Definition 6.8.1
  (native topological coefficient sheaves).
* Mathlib 4.35: the native pro-étale site, `continuousMapPresheafAb`,
  `Sheaf.H`, `Ext.mapExactFunctor`, and its cyclotomic character.

The external AxiomMath/Weil and AxiomMath/Stacks developments already
formalize substantial classical étale/pro-étale theory in their extended
framework, including
[site base change](https://github.com/AxiomMath/Stacks/blob/012108f61d7f92a6ffc35ec3f263b6da5d438125/StacksFrontier/AlgebraicGeometry/ProEtale/SiteFunctoriality/SmallBaseChange.lean),
[composition](https://github.com/AxiomMath/Stacks/blob/012108f61d7f92a6ffc35ec3f263b6da5d438125/StacksFrontier/AlgebraicGeometry/ProEtale/SiteFunctoriality/MorphismComposition.lean),
and the [classical finite-level cohomology systems](https://github.com/AxiomMath/Weil/blob/main/Weil/AlgebraicGeometry/EtaleCohomology/Trace/RationalCohomologyLevels.lean). They were checked as prior art, not imported as dependencies;
this contribution makes the established functorial construction available
directly on the native Mathlib Ext-based coefficient cohomology and its
existing Core field-site interfaces. No mathematical novelty external to
this repository is claimed.
