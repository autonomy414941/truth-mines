# Graded polynomial Hilbert and Artinian minor engine

This chapter uses actual homogeneous submodules of multivariate polynomials and
their generated ideals. It shares the proofs used by the five-variable quintic,
six-variable quartic, and integral Fröberg flag packages.

- [ArtinianMinorEngine](../ArtinianMinorEngine.lean): Fröberg coefficients,
  exponent enumeration, Koszul pairs, determinant and
  Macaulay rank infrastructure.
- [GradedDefinitions](GradedDefinitions.lean): finite exponent sets, homogeneous
  pieces, graded ideal subspaces and quotient Hilbert functions.
- [GradedHilbert](GradedHilbert.lean): homogeneous dimensions, the Macaulay
  multiplication map, its range and injectivity criteria, endpoint propagation,
  and the second Koszul differential and its injectivity.
- [PartialArtinian](PartialArtinian.lean): coefficient restriction modulo
  partial pure-power ideals, surjectivity, the exact kernel and the
  complete-intersection coefficient count.
- [ProjectedMinor](ProjectedMinor.lean): actual sparse polynomial columns,
  pure-power prefixes, characteristic-zero/characteristic-two determinant
  lifting and the Hilbert bound from a nonsingular projected minor.
- [MacaulaySpecialization](MacaulaySpecialization.lean): coefficient-space
  Macaulay matrices and principal open specialization from an actual witness
  and the certified lexicographic lower bound.

The generic literal checker, row/column traversal soundness and arithmetic
interpretation of exponent payloads are in
[IndexedBinaryTree](../../Verification/IndexedBinaryTree.lean),
[ColumnMinorChecker](../../Verification/ColumnMinorChecker.lean),
[ColumnMinorSoundness](../../Verification/ColumnMinorSoundness.lean),
[ExponentTuple](../../Verification/ExponentTuple.lean) and
[ExponentTupleSoundness](../../Verification/ExponentTupleSoundness.lean).
The fixed certificate encodings retain their original tuple layout, stored
row indices and powers, and the packed-key checks; the actual certificate
terms are unchanged.
