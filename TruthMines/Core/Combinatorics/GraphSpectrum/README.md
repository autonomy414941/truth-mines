# Graph spectrum in the distinguishability convention

Graph-spectrum mathematics in the distinguishability convention;
see de Boer, Buys and Zuiddam, [arXiv:2404.16763](https://arxiv.org/abs/2404.16763),
Sections 2 and 4. A bundled `Graph` stores the complement of a confusability graph.
Homomorphism existence, join, OR product, arbitrary finite palettes, and spectral
functions preserve the original definitions. The OR product uses the native
Mathlib graph supremum and pullbacks; both induced-graph callers use `Graph.induced`
over Mathlib's `SimpleGraph.induce`.

- Definitions and Basic: bundled graphs, graph comparison, eligibility, spectral points,
  and fractional colouring.
- Factor and Extension: finite-target factorization, greatest extension, and
  restriction/extension adjunction.
- GraphPowers: OR powers and shared zero/successor-power homomorphisms, independent of palettes.
- Palette, Operations, Powers and Estimates: finite palette costs, arithmetic,
  rounding via colour trials, and removal of the polynomial overhead.
- Maximum: the simultaneous maximum of the infinite graph spectrum, using finite palettes.

- Lexicographic: the lexicographic product and finiteness of its vertex set.
- FiniteSemiring, FiniteOrder and Catalyst: homomorphism-equivalence classes form a
  commutative semiring; compatible preorder separation gives spectral points;
  additive slack and a carried multiplicative auxiliary graph yield the amplification
  and witness theorems. See [SemiringSpectrum](../../Algebra/SemiringSpectrum/README.md)
  for the generic algebraic argument.

The running examples are GraphSpectrum, GraphCompleteness, LexicographicSpectrum,
FractionalSpectrum and StrictCircle.
