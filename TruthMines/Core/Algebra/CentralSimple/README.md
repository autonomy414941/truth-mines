# Skolem–Noether and inner automorphisms

The standard conjugacy theorem holds over any field: if the codomain
is a finite-dimensional central simple algebra and the domain is a
simple algebra, any two algebra homomorphisms are conjugate by a unit
of the codomain. The domain is not assumed central or finite-dimensional.

* `SimpleArtinianModules.lean`: two finite-dimensional modules over
  a finite-dimensional simple algebra, of equal dimension over the
  scalar field, are isomorphic. The proof reuses the native Artin–
  Wedderburn and isotypic decomposition, selecting a common simple
  module and comparing the multiplicities.
* `TensorSimple.lean`: the tensor product of a finite-dimensional
  central simple algebra and an arbitrary simple algebra is simple,
  without a centrality hypothesis on the second algebra. A nonzero
  tensor coefficient is isolated inside a two-sided ideal by the
  adopted canonical enveloping isomorphism.
* `EmbeddingBimodule.lean`: the actual left-domain/right-codomain
  action on the codomain, induced by each algebra homomorphism.
  An equivalence of these bimodules is multiplication by a unit;
  the intertwining equation is exactly the conjugacy identity.
* `SkolemNoether.lean`: the unconditional conjugacy theorem,
  its automorphism specialization, and uniqueness of an implementing
  unit modulo nonzero scalar multiplication.
* `InnerAutomorphism.lean`: the native conjugation action produces
  the homomorphism from the units to the algebra automorphisms. The
  scalar-unit inclusion is injective, its image is the kernel, and
  the conjugation homomorphism is surjective for a finite-dimensional
  central simple algebra.

## References

* Stacks Project, [Lemma 11.4.7](https://stacks.math.columbia.edu/tag/074G)
  (simplicity of the relevant tensor products), and
  [Theorem 11.6.1](https://stacks.math.columbia.edu/tag/074Q)
  (Skolem–Noether).
* Gille–Szamuely, *Central Simple Algebras and Galois Cohomology*,
  first edition, [Theorem 2.7.2 and its exact sequence](https://www.math.ens.psl.eu/~benoist/refs/Gille-Szamuely.pdf#page=54).

Unlike the existing result for endomorphism algebras of vector
spaces, the conjugacy theorem here holds for arbitrary finite
central simple algebras, which need not be split. It uses the
adopted central simple enveloping theorem in
`Core/Algebra/BrauerGroup/Enveloping.lean` directly.
