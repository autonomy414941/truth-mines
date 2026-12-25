# Cyclic algebras and the relative Brauer group

[Knapp, Advanced Algebra, digital second edition, Chapter III §6,
Corollary 3.34, p. 160](https://www.math.stonybrook.edu/~aknapp/download/a2-alg-clickable.pdf#page=190)
identifies the relative Brauer group of a finite cyclic Galois
extension with the quotient of the base field's units by field norms.
The cyclic-algebra realization has the usual generator relations,
also described in [Milne, Class Field Theory, Chapter VIII §2,
Theorem 2.6 discussion, p. 242 of the PDF](https://www.jmilne.org/math/CourseNotes/CFT.pdf#page=242).

The existing native finite relative Brauer isomorphism
`relativeBrauerH2Equiv` and marked crossed-product classification
are used directly. The new mathematical content is not another
calculation of the abstract finite-cyclic H² group: it identifies
actual algebras, their marked generators, their norm equivalences,
and their classes in the actual Brauer quotient.

For any finite Galois field extension L/K and a generator σ of
Gal(L/K), write d = ord(σ) and a ∈ Kˣ. For the representative
exponents i,j between 0 and d−1 the factor set is the image of
a raised to the carry floor((i+j)/d). Its normalized cocycle law
holds in the native Galois unit representation. The algebra is the
existing genuine crossed product, with the genuine copy of L.

## Classical presentation

In namespace `TruthMines.Core.Algebra.CentralSimple.CrossedProduct`:

- `cyclicFactorSet` is the carry factor set, with its cocycle law and
  parameter multiplication.
- `cyclicGeneratorUnit`, `cyclicGenerator_pow_order`,
  `cyclicGenerator_twists`, and `cyclicGenerator_leftFieldBasis` give
  a genuine unit U, U^d=a, Ux=σ(x)U, and the left-L basis
  1,U,...,U^(d−1), including degree one.
- `exists_cyclicParameter` extracts a ground-field unit from the
  degree power of the implementing unit of σ in any crossed product.
  Commuting with the embedded field puts that power in the identity
  homogeneous line; commuting with the implementing unit makes its
  coefficient Galois-fixed.
- `exists_cyclicPresentation` identifies every such crossed product
  with a carry-factor-set algebra by a field-preserving algebra
  equivalence. The homogeneous basis-change construction is reused.
- `cyclicNorm_of_markedAlgEquiv` and `cyclicAlgEquiv_of_norm` prove
  both directions of the norm classification. Replacing U with lU
  multiplies the degree power by the actual field norm of l;
  conversely a marked isomorphism must send U into the σ homogeneous
  line, with a nonzero field coefficient.

## All relative Brauer classes and splitting

In namespace `TruthMines.Core.Algebra.BrauerGroup`:

- `cyclicRelativeClass_eq_iff` is the corresponding classification
  of actual Brauer classes, using the existing Skolem–Noether and
  fixed-degree relative classification.
- `cyclicNormQuotientEquiv` is the group isomorphism from
  Kˣ / N(Lˣ) onto the kernel of genuine Brauer scalar extension
  to L. Its value on the class of a is precisely the cyclic
  algebra class (`cyclicNormQuotientEquiv_mk`).
- `cyclicAlgebra_matrix_iff_norm` is the exact split-matrix criterion
  for matrix size [L:K].
- `cyclicRelativeGroup_pow_degree` gives the degree exponent bound.

There is no assumption on the characteristic, presence of roots
of unity, or on any local or global class-field-theory result.
The scope does not assert that every central simple algebra over
an arbitrary field has a cyclic splitting extension.
