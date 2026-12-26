# Crossed-product algebras and marked-field classification

For a finite Galois extension L/K and a factor set in the native
second group-cohomology cocycles for Gal(L/K) acting on L-units, the
classical crossed-product construction gives a finite central simple
K-algebra of dimension [L:K]^2. It contains an actual copy of L and
has an actual left L-basis of units indexed by the Galois group, with
the defining conjugation and factor-set multiplication laws. Scalar
extension to L identifies it with the full matrix algebra indexed by
the Galois group. No normalization of the factor set or restriction on
characteristic is necessary.

The package uses the native Mathlib cocycles and H2 quotient (with
integer scalars lifted to the field universe). The algebra is the
faithful regular representation in matrices over L: in row i and
column j, the entry associated to a coefficient function x is
`i⁻¹ (x (i*j⁻¹) * factor z (i*j⁻¹) j)`. This is the standard left
multiplication in the right-field homogeneous basis. The column at
the group identity recovers every coefficient. The embedded field
acts by inverse-conjugate diagonals. The existing Galois tensor
isomorphism produces all diagonal matrices after scalar extension,
and the homogeneous matrices then produce every matrix unit.
Faithfully flat submodule base change reflects equality and order;
this descends centrality and simplicity from the full matrix algebra.

Main API in `TruthMines.Core.Algebra.CentralSimple.CrossedProduct`:

* `crossed_product_construction`, `centralSimple`, `splittingEquiv`,
  `leftFieldBasis`, and `basisUnit`: the complete construction and its
  usual algebraic properties.
* `H2_eq_iff_algEquiv`: two such algebras with their marked copies of
  the Galois field are isomorphic by a field-preserving K-algebra
  equivalence if and only if their native H2 classes coincide. In one
  direction use a unit-valued change of basis supplied by the native
  cohomology coboundary condition. In the other direction the actual
  twisted homogeneous subspaces are exactly the corresponding field
  lines; a field-preserving isomorphism must carry basis units to
  unit multiples, giving the native coboundary relation.

The reusable scalar-descent results `isCentral_of_baseChange` and
`isSimpleRing_of_baseChange` apply to arbitrary field extensions.
The marked classification alone does not prove the full relative
Brauer isomorphism. The later complete [finite relative comparison](../BrauerGroup/RelativeCohomology.md)
proves existence of crossed-product representatives and tensor
compatibility. The [absolute comparison](../BrauerGroup/AbsoluteCohomology.md)
then proves inflation compatibility for finite towers and identifies
the actual Brauer group with continuous absolute Galois cohomology.

## Reference

Anthony W. Knapp, *Advanced Algebra*, digital second edition,
Chapter III, §3, [Proposition 3.12 and its uniqueness remark, pp.
137–140; initial well-definedness part of the proof of Corollary 3.13,
pp. 140–141](https://www.math.stonybrook.edu/~aknapp/download/a2-alg-coverandinside.pdf#page=167).
