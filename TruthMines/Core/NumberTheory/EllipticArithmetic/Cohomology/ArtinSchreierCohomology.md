# Artin–Schreier cohomology and characteristic-p cohomological dimension

This package proves the additive form of Hilbert's Theorem 90 in every
positive degree and the cohomological-dimension bound for characteristic-p
fields, in the existing native continuous cohomology model.

## Results

- [SemilinearGaloisAcyclic.lean](SemilinearGaloisAcyclic.lean):
  `semilinearGaloisCohomology_succ_subsingleton` proves positive-degree
  acyclicity for any semilinear representation of the Krull Galois group
  of a Galois extension. No finite-degree assumption on the extension
  or finite-dimensionality assumption on the coefficient is imposed.
- [ArtinSchreierSequence.lean](ArtinSchreierSequence.lean):
  `additiveGaloisCohomology_succ_subsingleton` specializes this to the
  additive group of the extension, with the actual algebra-automorphism
  representation. It also identifies the kernel of Frobenius minus
  identity with the prime field and proves surjectivity over any
  separably closed field of characteristic p.
- [ArtinSchreierH1.lean](ArtinSchreierH1.lean):
  `artinSchreierGaloisSequence_shortExact` is the short exact sequence
  of actual Galois representations with constant prime-field kernel.
  `artinSchreierH1Equiv` identifies H¹(Gal(L/K), F_p) with K/(F−1)K
  for a separably closed Galois extension in characteristic p.
  The accompanying computation on quotient classes proves that this
  isomorphism is induced by the canonical connecting homomorphism.
  The theorem `artinSchreierH1Equiv_cocycle` computes it explicitly
  as the class of g ↦ g(b) − b, where b solves b^p − b = a.
- [ArtinSchreierTensor.lean](ArtinSchreierTensor.lean) and
  [ArtinSchreierPPrimary.lean](ArtinSchreierPPrimary.lean):
  `primaryGaloisCohomology_succ_succ_subsingleton` proves H^{n+2}=0
  for every discrete p-primary torsion representation and every n.
  The coefficient need not be finite or killed by a single power of p.
- [ArtinSchreierEtale.lean](../../../AlgebraicGeometry/EtaleMotives/ArtinSchreierEtale.lean):
  `fieldEtalePPrimaryH_succ_succ_subsingleton` gives the corresponding
  vanishing for actual abelian sheaves on the small étale site of any
  characteristic-p field, using the existing field étale/Galois comparison.

All cohomology groups are the existing continuous tuple or derived
small-étale cohomology groups, not newly defined proxy groups. The
declarations use the same universe-zero representation and site
conventions as the existing native field comparison.

## Proof

A locally constant homogeneous cocycle on a compact Galois group
descends to a finite quotient by an open normal subgroup. Its finite
Galois fixed field has an element of trace one, by the separability
of the extension. The conjugates give equivariant weights summing to
one. Weighted insertion into the leading slot yields a homogeneous
continuous primitive with the correct equivariance and differential.
This directly proves semilinear acyclicity without comparing fixed
points of a diagonal tensor product to the tensor product of fixed
points.

For modules killed by p, tensor the Artin–Schreier sequence over the
prime field. Flatness gives exactness, and both tensor coefficient
modules are semilinear and acyclic. The native long exact sequence
therefore gives vanishing above degree one. Apply this successively
to the kernel and image of multiplication by p for bounded
p-primary coefficients. For an arbitrary p-primary coefficient, a
continuous homogeneous cocycle has finite image by compactness, so
its values lie in a single bounded p-power torsion subrepresentation.
Its primitive there maps to a primitive in the original representation.

The resulting bound is cd_p ≤ 1. It neither asserts vanishing for
torsion of order prime to p nor claims that the dimension is exactly
one for every field.

## Standard references

- P. Gille and T. Szamuely, *Central Simple Algebras and Galois
  Cohomology*, 1st ed., Proposition 4.3.10 (canonical Artin–Schreier
  isomorphism and root cocycle), Lemma 4.3.11 (additive Hilbert 90),
  and Proposition 6.1.9 (cd_p ≤ 1 in characteristic p).

- R. Sharifi, *Group and Galois Cohomology*, Chapter 2,
  [Theorem 2.4.5](https://www.math.ucla.edu/~sharifi/notes/groupcoh-ch02.html):
  higher-degree additive Hilbert 90. The semilinear weighted contraction
  above is a proof using the trace, rather than normal-basis freeness.
- Stacks Project, [Section 59.63 (0A3J)](https://stacks.math.columbia.edu/tag/0A3J),
  Lemma 59.63.1: the Artin–Schreier short exact sequence and affine
  vanishing. Here the formalized scope is the spectrum of a field
  via its absolute Galois group, with the actual connecting map.
- Stacks Project, [Section 59.67 (0A2M)](https://stacks.math.columbia.edu/tag/0A2M),
  Proposition 59.67.4: the characteristic-p case of the Galois
  cohomology dimension bound. Here it is proved for all discrete
  p-primary torsion coefficients through the above tensor and
  compactness argument.
