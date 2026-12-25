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

The finite-extension theorem in `FiniteExtension.lean` is the i=1
specialization of the general `IsCiField.finiteExtension` in
`CiFiniteExtension.lean`. Expanding variables in a genuine basis of
extension degree m and then taking the m basis components of the
form yields m homogeneous equations of degree d in mn variables.
Nagata's homogeneous-system theorem applies since mn>md. Basis
uniqueness makes the resulting extension-field vector nonzero.
This preserves the existing `IsC1Field.finiteExtension`, including
inseparable extensions.

`Tsen.lean` combines these results as
`isC1Field_functionField` for Mathlib's actual `FunctionField`
predicate, and `isC1Field_of_trdeg_one` for every essentially
finite-type field extension of transcendence degree one. The latter
is the one-dimensional specialization of the general field-tower
proof described below. It uses a genuine transcendence basis and
does not assume a rational parameter as extra input.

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

These Brauer-group conclusions concern C1 fields. The higher-dimensional
C_r theorem is formalized separately below.

## Cohomological dimension

`CohomologicalDimension.lean` formalizes the remaining
cohomological-dimension assertion of Gille–Szamuely, first edition,
[Proposition 6.2.3](https://www.math.ens.psl.eu/~benoist/refs/Gille-Szamuely.pdf#page=155).
The result `hasPCohomologicalDimensionLE_of_isC1Field` holds for each
prime p and every separable closure of a C1 field, and uses the actual
continuous cohomology with all discrete p-primary torsion
coefficients, without a uniform exponent restriction.
`hasPCohomologicalDimensionLE_of_trdeg_one` and
`hasPCohomologicalDimensionLE_functionField` give the
cohomological form of Tsen's theorem over algebraically closed
base fields.

For a prime distinct from the characteristic, the adopted Brauer
comparison is first transported from its canonical separable closure
and universe-lifted integer scalars to the actual ordinary-integer
unit representation on any separable closure. The transport
(`Cohomology/TupleTransport.lean`) acts on the genuine
homogeneous tuple complexes, commuting with the alternating
differential. It needs only additive equivariance of the coefficient
isomorphism, not equality of coefficient rings, and the actual
topological group equivalence.

The Kummer long exact sequence and continuous Hilbert 90 then identify
the vanishing consequence for H² of the finite root representation
(`Algebra/BrauerGroup/NativeUnitCohomology.lean`).
If the primitive root is fixed by the group, this representation is
identified with the constant Z/p representation by the native primitive
root equivalence.

`RootStabilizer.lean` makes the stabilizer of a primitive p-th root
in the actual Galois group open. Its index is the size of its orbit,
which omits the identity in the p-element root group. It is therefore
positive and less than p, hence prime to p. The fixed field of the
stabilizer is finite and remains C1. The actual Krull topological
group equivalence between an open subgroup and the Galois group over
its fixed field (`NumberTheory/Arith/GaloisSubgroup.lean`) transports
the constant-coefficient vanishing to this stabilizer; restriction
back to the base group is injective by the prime-to-p index.

The same argument applies to the finite fixed field of every open
subgroup. Thus the adopted open-subgroup criterion for
p-cohomological dimension yields the bound one at every prime
different from the characteristic. At the characteristic prime,
the previously proved Artin–Schreier theorem supplies the bound
directly. The shared tuple-boundary equivalence also replaces its
formerly repeated implementations in the abstract primary-torsion
and finite-coefficient reductions.

## Arbitrary diophantine dimension: Lang--Nagata

Nagata, "Note on a paper of Lang concerning quasi algebraic closure"
(1957), pp. 237–241, Theorems 1a and 2a, gives the homogeneous
system theorem without a normic-form hypothesis and the extension
theorem for arbitrary C_i fields.

* `DiophantineDimension.lean`, `NagataSystems.lean`:
  `IsCiField` is the standard single-form property. The actual
  repeated block substitution of anisotropic systems into
  anisotropic homogeneous forms proves
  `IsCiField.exists_common_zero` for every degree and every
  number of variables and equations satisfying n > r*d^i.
  The initial anisotropic binary form is the genuine homogenization
  of a rootless monic polynomial. A discrete growth bound handles
  the potentially discarded partial block.
* `RationalFunction.lean`, `CiFiniteExtension.lean`:
  the one-variable rational extension raises the index by one;
  all algebraic extensions preserve it. These use the actual
  polynomial parameterization, basis components of a form, and
  finite descent of its coefficients.
* `LangNagata.lean`: `IsCiField.of_trdeg` proves C_{i+r} for
  arbitrary extensions of finite transcendence degree r of a
  C_i field, using a genuine algebraically independent family and
  transcendence basis. The algebraically closed and finite ground
  field forms of the Tsen--Lang theorem follow. The previously
  adopted C1 results are recovered as the appropriate specializations.

The weighted homogeneous-system formulation is also included, with
each equation's own degree and the bound sum_j d_j^i < n. See the
standard exposition in Starr, *Brauer groups and Galois cohomology of function fields of varieties*,
Chapter 2, Definition 2.1 and Theorem 2.10
([source](https://www.math.stonybrook.edu/~jstarr/papers/Escola_07_08d_nocomments.pdf#page=39)).
`WeightedSystems.lean`, `WeightedExtensions.lean`, and
`WeightedTsenLang.lean` establish the actual weighted formulation
under entire algebraic extensions and arbitrary finite
transcendence-degree extensions. `hasWeightedCi_of_isAlgClosed_trdeg`
and `hasWeightedCi_of_finite_trdeg` give the weighted general
Tsen--Lang statements over the indicated constants. No equivalence
between the differently-degree weighted property and the single-form
C_i property over arbitrary fields is assumed. Both are propagated by
one shared actual transcendence-basis argument.
