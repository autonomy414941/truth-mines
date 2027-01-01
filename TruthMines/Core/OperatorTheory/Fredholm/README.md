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
* `Diagonal.lean`: `diagonalCLM_fredholm_index` proves the finite
  direct-sum theorem for arbitrary families of Banach spaces. The native
  kernel and quotient by the range are identified by genuine linear
  equivalences with the products of the respective kernels and quotients.
* `BlockIndex.lean`: `isFredholm_lowerTriangular`,
  `index_lowerTriangular` prove the finite lower triangular theorem for
  arbitrary bounded off-diagonal blocks. After taking a diagonal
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
