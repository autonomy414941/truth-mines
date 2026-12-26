# Hypercohomology and the derived-composite spectral sequence

## Classical theorem

The hypercohomology spectral sequence is the second spectral sequence
in the Stacks Project, Lemma 13.21.3
([015J](https://stacks.math.columbia.edu/tag/015J)), with the indices
ordered as derived-functor degree p and input cohomology degree q:

```text
E₂^{p,q} = R^p F(H^q K)  ==>  H^{p+q}(RF K).
```

Here K is any object of the bounded-below derived category; F is
an additive functor between arbitrary abelian categories, with enough
injectives in the source category. In particular this includes the
classical left-exact-functor case. We use the standard Postnikov
construction, not a new spectral sequence or an assumed filtration.
The other spectral sequence in Lemma 13.21.3 (whose first page is
the termwise derived functor of a complex) is not claimed here.

## Interface

- DerivedFunctorConnectivity proves that the actual total right
  derived functor preserves lower cohomological bounds using the
  existing injective resolution in the same degrees. It identifies the
  actual single-degree truncation piece with the single embedding
  of the actual cohomology of K.
- DerivedHypercohomology constructs the spectral object by applying
  the native total right derived functor and cohomology functor to the
  existing t-structure spectral object. It gives the corresponding
  functor in the bounded-below derived object, both interval vanishing
  criteria, and the actual E₂-term and abutment isomorphisms.
- DerivedPlusHigherComparison directly compares the ordinary higher
  derived functors (indexed by natural numbers) with the cohomologies
  of the total derived functor on the degree-zero single complex.
  For every injective resolution, the comparison uses the same
  resolution, the canonical extension by zero to integer degrees,
  and the localization unit of the native total derived functor.
  No comparison axiom or independently stipulated R^p F is used.
- DerivedHypercohomologyConvergence provides
  derivedHypercohomologyE₂RightDerivedIso, the ordinary E₂ formula
  in every nonnegative functor degree and every integer input degree;
  the two vanishing regions on the second page; the actual finite
  increasing subobject filtration (derivedHypercohomologyFiltration,
  derivedHypercohomologyFiltration_finite); and
  derivedHypercohomologyConverges, the eventual graded-quotient
  identification and differential vanishing in both directions. For
  connective K the genuine natural-number first-quadrant sequence is
  available, with explicit stabilization r ≥ max(p,q)+2.

For the standard injective-preserving case of the Grothendieck
spectral sequence (Stacks Project, Lemmas 13.22.1–2,
[015L](https://stacks.math.columbia.edu/tag/015L)), the module
DerivedGrothendieckSpectralSequence uses the existing checked
DerivedLocalization.derivedCompIso. If F preserves injectives and
both source and intermediate abelian categories have enough
injectives, it gives

```text
E₂^{p,q} = R^p G(R^q F(A))  ==>  R^{p+q}(G ∘ F)(A).
```

The actual ordinary composite derived object is the abutment
(derivedGrothendieckAbutmentIso), and its filtration is transported
to that object with zero stage 0 and full stage n+1
(derivedGrothendieckFiltration_finite). The native pages identify
with the corresponding filtration quotient at the explicit
stabilization bound. We do not assume the existence of a
Grothendieck spectral sequence; it is an application of the full
hypercohomology construction above. We do not claim the weaker
acyclic-image criterion for composition in this module.

## Reuse

Mathlib supplies the bounded-below derived category, its actual
t-structure and spectral object, the homological and triangulated
functors on spectral objects, the triangulated total right derived
functor, injective resolutions in bounded-below complexes, and the
ordinary higher derived functors. Core supplies Verdier's stationary
convergence theorem and the injective-preserving composition
comparison. The present result is the actual derived-functor
spectral sequence, including its ordinary E₂ terms, full
convergence, and the composition application.
