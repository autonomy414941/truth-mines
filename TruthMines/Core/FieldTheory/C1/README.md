# C1 fields, Tsen's theorem and vanishing of the Brauer group

References:

* Gille–Szamuely, *Central Simple Algebras and Galois Cohomology*,
  first edition, §6.2, [Theorem 6.2.8 (Tsen)](https://www.math.ens.psl.eu/~benoist/refs/Gille-Szamuely.pdf#page=157),
  Lemma 6.2.4 (preservation of C1 under finite field extension),
  [Proposition 6.2.3 (Brauer vanishing part)](https://www.math.ens.psl.eu/~benoist/refs/Gille-Szamuely.pdf#page=155)
  and Theorem 6.2.6 (Chevalley).
* Stacks Project, [Lemma 59.67.7](https://stacks.math.columbia.edu/tag/03RB)
  (projective homogeneous equations), and
  [Lemma 59.67.11](https://stacks.math.columbia.edu/tag/03RF)
  (Brauer group of the function field of a curve).

The standard C1 property is `IsC1Field`: every homogeneous polynomial
of any positive degree d in n>d variables has a nonzero zero.
There is no restriction on the characteristic or on the field's
cardinality. The native theorems include algebraically closed
fields, finite fields and all finite extensions of C1 fields.

## Nonzero common zeros

`ProjectiveZeros.lean` proves the stronger affine statement that a
family of fewer polynomials than variables over an algebraically
closed field, all vanishing at the origin, has a nonzero common zero.
The proof builds a genuine increasing chain of prime kernels obtained
by setting coordinates to zero, making the origin's evaluation kernel
have height at least the number of variables. If the only common
zero were the origin, the native Nullstellensatz would identify the
radical of the ideal spanned by the equations with the origin kernel.
Krull's height theorem for that actual minimal prime then contradicts
the assumed number of equations. No enumeration of points or
specialization of the degree is used.

`Basic.lean` proves the C1 property of an algebraically closed field
and of a finite field, the latter through Chevalley–Warning's
divisibility of the actual solution count. Renaming variables
identifies the C1 axiom on the usual finite tuple with its
application to arbitrary finite index types.

## Tsen's rational-function proof

`PolynomialParameterization.lean` implements the actual generic
polynomial coordinates `sum_j X_(i,j) t^j` of degree at most N.
A homogeneous form of degree d whose polynomial coefficients have
degree at most r becomes a univariate polynomial of degree at most
dN+r with scalar-parameter polynomial coefficients. Each coefficient
is itself a homogeneous form of degree d. Evaluation of the scalar
parameters commutes exactly with this polynomial substitution.

`RationalFunction.lean` uses the native localization denominator-
clearing operation to replace a homogeneous rational-function
equation by one with polynomial coefficients and the same zeros.
Choose N so the number dN+r+1 of actual coefficient equations is
strictly below n(N+1), the number of scalar parameters. The
dimension-theoretic nonzero-common-zero theorem supplies a nonzero
scalar vector. Vanishing of all the coefficients within the degree
bound gives zero of the entire substituted polynomial, and the
coordinate coefficient identity ensures the resulting vector of
polynomials, hence of rational functions, is nonzero. This proves
`isC1Field_ratFunc` for every algebraically closed field.

## All finite extensions and all function fields

`FiniteExtension.lean` takes a genuine basis of a finite field
extension and expands variables in basis coordinates. Form the
regular left-multiplication matrix of the homogeneous extension-
field polynomial with those coordinates, coefficient by coefficient.
A determinant of size m whose entries are homogeneous of degree d
is homogeneous of degree md, by the general
`determinant_isHomogeneous` theorem. This general determinant
argument is shared with the actual reduced norm form. Evaluation
of the matrix recovers the left multiplication operator of the
evaluated field element, so its determinant can vanish only when
that field element is zero. The C1 axiom over the base field applies
when n>d, since mn>md. A nonzero coordinate vector yields a nonzero
vector over the extension by basis uniqueness. This proves
`IsC1Field.finiteExtension`, including inseparable extensions.

`Tsen.lean` combines these results as
`isC1Field_functionField` for Mathlib's actual `FunctionField`
predicate, and `isC1Field_of_trdeg_one` for every essentially
finite-type field extension of transcendence degree one. The latter
chooses a genuine transcendental element, proves it is a
transcendence basis, identifies its simple intermediate field with
the rational function field, and uses the native finite algebraic
extension theorem. In particular it does not assume a rational
parameter as extra input.

## Brauer groups

`BrauerTriviality.lean` applies the adopted true reduced norm
construction to the central division representative of an actual
Brauer class. If its degree is d>1, its norm is a homogeneous
polynomial of degree d on its d²-dimensional vector space.
The C1 property would yield a nonzero element of norm zero,
contradicting the actual norm criterion for units in a division
algebra. Hence its index is one, and the period divides one, making
the class trivial. This gives
`brauerGroup_subsingleton_of_isC1Field`,
`brauerGroup_subsingleton_of_functionField`, and
`brauerGroup_subsingleton_of_trdeg_one`, as well as the corresponding
finite-field statement. These are the native Brauer groups, not
surrogate groups of polynomial or matrix expressions.

This package proves Tsen in transcendence degree one. It does not
assert the higher-dimensional C_r theorem or the cohomological
dimension criterion as a separate formalized conclusion.
