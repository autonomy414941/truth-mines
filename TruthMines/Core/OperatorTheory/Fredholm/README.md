# Fredholm operators and compact perturbations

This subtree proves the classical Atkinson theorem for bounded linear
operators between arbitrary real or complex Banach spaces. It uses Mathlib's
`ContinuousLinearMap.IsFredholm`, `LinearMap.index`, and `IsCompactOperator`
directly. It introduces neither a surrogate Fredholm predicate nor a
hypothetical compact inverse. There is no approximation-property or
Hilbert-space restriction.

## Main declarations

* `Atkinson.lean`:
  `isFredholm_id_sub_compact`,
  `isFredholm_of_compact_parametrices`,
  `isFredholm_iff_compact_parametrix`,
  `isFredholm_add_compact`,
  `index_add_compact`,
  `index_id_sub_compact`,
  `equivOfIndexZeroKer`.
  A left and a right bounded parametrix modulo compact operators may differ.
  The index is the actual signed difference between the dimensions of the
  kernel and quotient by the range.
* `Diagonal.lean`: `piMap_fredholm_index` proves the finite
  direct-sum theorem for Mathlib's actual `ContinuousLinearMap.piMap` on
  arbitrary families of Banach spaces. The native
  kernel and quotient by the range are identified by genuine linear
  equivalences with the products of the respective kernels and quotients.
* `BlockIndex.lean`: `isFredholm_lowerTriangular`,
  `index_lowerTriangular` prove the finite lower triangular theorem for
  homogeneous blocks (one Banach domain X and one codomain Y for all
  indices), with arbitrary bounded off-diagonal blocks. After taking a diagonal
  parametrix, the strictly lower triangular endomorphism is nilpotent.
  The index is constant along the path scaling the strict lower part.
* `FiniteBorder.lean`: `prodMap_fredholm_index` and
  `finiteBorder_fredholm_index` prove the product theorem and the effect
  of adding finitely many unknowns and constraints, with arbitrary bounded
  coupling blocks. The correction to the original index is the dimension
  of the added domain minus the dimension of the added codomain.

## Source and relationship to Mathlib

* F. V. Atkinson, [*The normal solubility of linear equations in normed
  spaces*](https://www.mathnet.ru/php/archive.phtml?jrnid=sm&option_lang=eng&paperid=5589&wshow=paper),
  Mat. Sb. 28(70):1 (1951), 3–14.
* S. Haller, [*The Atiyah–Singer index theorem*](https://www.mat.univie.ac.at/~stefan/files/ASIT/ASIT.pdf#page=11),
  lecture notes, Theorem I.3.1 (Atkinson), Lemma I.3.2 (identity minus
  compact), Corollary I.3.3 (compact perturbation and index).

For the classical triangular operator-matrix case, see G. S. Litvinchuk
and I. M. Spitkovskii, *Factorization of Measurable Matrix Functions*
(1987), [§1.1, Theorem 1.12, p. 23](https://api.pageplace.de/preview/DT0400.9783112471722_A46396798/preview-9783112471722_A46396798.pdf#page=23).
It gives the two-by-two endomorphism index formula with compact upper
block; when both diagonal entries are Fredholm, rank-nullity for the
off-diagonal map from the first kernel to the second cokernel reduces
that formula to the sum of the diagonal indices. The finite triangular
statement here uses a diagonal parametrix and index constancy, for
operators between possibly different homogeneous domain and codomain
spaces. See also P. Galindo, T. W. Gamelin and M. Lindström,
[*Spectra of composition operators on algebras of analytic functions on
Banach spaces*, §2, Lemma 2.2, equations (2.1)–(2.3), p. 3](https://www.math.ucla.edu/~twg/kor3.pdf#page=3),
for the finite triangular Fredholm criterion in the endomorphism case.
The finite-border formula is the direct index consequence of the
product rule applied to the original operator and the zero map between
the finite-dimensional border spaces, followed by Haller's Corollary
I.3.3 for the finite-rank coupling blocks.

Mathlib's `Analysis.Normed.Operator.Compact.FredholmAlternative` already
proves the spectral alternative for compact endomorphisms, and its
`Fredholm.Basic` and `Fredholm.Open` develop Fredholm packages, finite-range
quasi-inverses, composition and local index constancy. This subtree extends
those results to general compact parametrices and perturbations. For the
identity-minus-compact operator we prove finite kernel by compactness of the
restricted identity, closed range by a bounded-below estimate on a closed
complement to the kernel, and finite cokernel by compactness of the identity
on the quotient. The index theorem uses Mathlib's local constancy along a
continuous compact-perturbation path.
