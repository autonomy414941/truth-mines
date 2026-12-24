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
  pointwise filtered-colimit exactness in abelian groups.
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
* `AdicCoefficientPullback.lean`: `coefficientForward R f` is obtained
  from precomposition with the first projection of the base-change
  square, by the exact inverse-image adjunction. It respects identity,
  composition, and coefficient scalars.
* `AdicExtTransport.lean` and `AdicCohomologyFunctor.lean`: the linear
  pullback `cohomPullback R f n : H^n(Y,R) →ₗ[R] H^n(X,R)` is defined
  by the actual exact functor on Ext and the constant and coefficient
  comparisons in degree zero. The identity and composition laws give
  the contravariant functor to coefficient modules. The native
  integral specialization is `ellAdicPullback`.
* `AdicDegreeZero.lean`: the native Ext degree-zero equivalence is
  coefficient linear, identifying cohomology with C(X,R) and giving a
  nontriviality witness for nonempty X and nontrivial R.
* `AdicGeometricGalois.lean`: `geometricScheme` is
  X ×_(Spec K) Spec Ω, and `geometricAutomorphism` acts by identity on
  the first factor and Spec(σ) on the second. The construction uses the
  geometric point and its actual morphisms in the existing finite
  étale Galois equivalence; the action on these points agrees with that
  equivalence. Contravariant pullback gives the left algebraic Galois
  representation `geometricCohomologyRepresentation`, in every degree
  and for every K-scheme. For Ω a separable closure and l nonzero in Ω,
  the genuine cyclotomic character acts on l-power roots of unity and
  is continuous for the Krull topology (without asserting continuity of
  higher cohomology representations).
  `twistedGeometricCohomology` is the representation model of the Tate
  twist (using the scalar cyclotomic character); `geometricTateInvariants`
  is its invariant submodule.

## Scope and remaining work

The rational coefficient sheaf here is the pro-étale sheaf of continuous
Q_l-valued functions, not the discrete constant sheaf on the étale site
and not a formal symbol for a vector space. The comparison with classical
finite-level inverse systems, commutation with rationalization, proper
and smooth base change, finite-dimensionality, higher Galois continuity,
Poincaré duality and a cycle-class map have not been established here.
The Tate twist is stated at the representation level; comparison to the
cohomology of a Tate-twisted coefficient sheaf is a further theorem.
Over a possibly imperfect ground field we use a separable closure rather
than silently using invariance under purely inseparable extension.

## References and existing formalizations

* Stacks Project, Section 61.12, Lemmas 61.12.16(2) and 61.12.17,
  https://stacks.math.columbia.edu/tag/0988 (morphism of small pro-étale
  sites via base change and composition).
* Bhargav Bhatt and Peter Scholze, The pro-étale topology for schemes,
  https://arxiv.org/abs/1309.1198, Sections 4.1 and 6.8 (native topological
  coefficient sheaves).
* Mathlib 4.35: the native pro-étale site, `continuousMapPresheafAb`,
  `Sheaf.H`, `Ext.mapExactFunctor`, and its cyclotomic character.

The external AxiomMath/Weil and AxiomMath/Stacks developments already
formalize substantial classical étale/pro-étale theory, including site
functoriality in their extended framework and the classical finite-level
adic systems. They were checked as prior art, not imported as dependencies;
this contribution makes the established functorial construction available
directly on the native Mathlib Ext-based coefficient cohomology and its
existing Core field-site interfaces. No mathematical novelty external to
this repository is claimed.
