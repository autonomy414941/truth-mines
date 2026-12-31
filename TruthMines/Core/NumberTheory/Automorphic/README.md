# Local automorphic foundations for GL(n)

This package implements the local structures for the maintainer-approved
`gln-automorphic` track. It reuses Mathlib's matrix general linear group,
valuations and representation invariants and Core's existing finite places
and adele ring.

- `LocalGL.lean` defines the upper triangular Borel, the embedded integral
  subgroup, the Iwasawa decomposition statement and the adelic evaluation map.
- `Spherical.lean` defines finite-place fixed vectors and the multiset
  convention for Satake eigenvalue data and its inverse Euler polynomial.
  The existence and uniqueness of the unramified parameters and the Satake
  isomorphism are proved in the normalized spherical modules below.

- `Iwasawa.lean` proves Iwasawa decomposition for all matrix ranks over an
  arbitrary valuation subring, and specializes it to each Core finite place.
  The proof follows the first-column induction of
  [Satake, §8.2](https://www.numdam.org/item/PMIHES_1963__18__5_0.pdf)
  for the local-field case, using a valuation-maximal pivot instead of a
  chosen uniformizer.
- `Cartan.lean` proves the Cartan decomposition for all matrix ranks over an
  arbitrary valuation subring, with the diagonal representative in dominant
  order (`d j / d i` integral for `i ≤ j`), and specializes it to each Core
  finite place. It instantiates the shared elimination framework of
  `Core.LinearAlgebra.GeneralLinear.Bruhat` with the valuation as pivot
  weight. For a Core finite place the ordered uniformizer exponents are
  unique by `Spherical.diagonal_exponents_unique`.
- [GL2Trace.lean](GL2Trace.lean) supplies the shared normalized adjoint, fourth-power and
  doubled-parameter trace polynomials for the fourfold and mixed tensor systems.
- `RankOne.lean` identifies the inverse Euler factor of the resulting
  rank-one parameter convention with the existing unramified
  `CFT.Hecke.eulerDen` from Core's Tate thesis modules.

Downstream coefficient formulas can use
`parameter.eigenvalues.map (fun z : ℂˣ => (z : ℂ))`; they do not need
an independent Satake type.

## Normalized unramified principal series

[LocalTopology.lean](LocalTopology.lean) proves that the standard integer
subgroup is compact and open in the actual finite-place matrix group.
[PrincipalSeries.lean](PrincipalSeries.lean) models normalized unramified
induction by the locally constant part of Mathlib coinduction. It uses
the existing finite-place order, residue cardinality, Borel, and spherical
invariants. The ordinary uniformizer values of the inducing torus
character are kept separate from the square-root modulus factor.

Evaluation at identity is a linear isomorphism from the hyperspecial
fixed space to the complex scalar line, the GL(n) case of
[Casselman, Corollary 2.2 (1980)](https://www.numdam.org/item/CM_1980__40_3_387_0.pdf#page=9).
`sphericalEvaluationEquiv` constructs the isomorphism, and
`sphericalValue_mul` computes any spherical vector on a Borel–integer
product, using the public `valueAt` map. For the normalized vector, the
checked rank-two calibration is `α₀ / √q` at `diag(π,1)`. The proof uses
the preceding Iwasawa decomposition. Compactness of the subgroup proves open
right stabilizers for all vectors in the locally constant model
(`unramifiedPrincipalSeries_isSmooth`). No Satake classification or
Hecke-algebra isomorphism is assumed here.

## Spherical standard intertwining integrals

[Intertwining/GindikinKarpelevich.lean](Intertwining/GindikinKarpelevich.lean)
proves `Intertwining.gindikinKarpelevich`: at every finite place, for every rank
and Weyl element `w`, the standard integral
`∫ f_α(w⁻¹ u g) du` on the existing normalized hyperspecial line converges
absolutely and is the product of `(1 - q⁻¹ r)/(1 - r)` times
`f_(α ∘ w⁻¹)(g)`. Each positive target root `(a,b)` with
`w⁻¹ b < w⁻¹ a` contributes `r = α_(w⁻¹ b)/α_(w⁻¹ a)`; the convergence
condition is `|r| < 1` for these roots. The integral is over the actual subgroup
`U ∩ w U⁻ w⁻¹`, with its intersection with the hyperspecial group of mass
one. This uses the standard complementary subgroup to the quotient in
[Casselman (1980), Theorem 3.1 and Remark 3.3](https://www.numdam.org/article/CM_1980__40_3_387_0.pdf#page=15).
The two-by-two corollary in [Intertwining/Calibration.lean](Intertwining/Calibration.lean)
checks the root direction at the identity. Casselman's §3 assumes a regular
inducing character; the directly convergent integral here needs only the
stated inequalities for the inverted roots.

The proof reuses `GeneralLinear.Gn.perm` and `Pattern.grp` over arbitrary
coefficient universes. It splits the genuine normalized Haar at each adjacent
Weyl step and applies Fubini only after proving absolute convergence. This
provides the unramified standard-intertwiner input to the registered
Rankin–Selberg direction: for a block interchange, the inverted roots are the
cross-block character pairs in the usual `GL(m+n)` construction. See
[Shahidi (1981), §2.3, Example 1](https://www.math.purdue.edu/~fshahidi/articles/Shahidi%20%5B1981%2C%2059pp%5D---On%20certain%20L-functions.pdf#page=29)
for the `GL(m) × GL(n)` (L)-factor setting. That spherical result concerns
only the convergence chamber. The following section adds local unramified
rational continuation; ramified and global continuation and the
Rankin–Selberg functional equation remain separate.

## Normalized smooth Weyl intertwiners

[Intertwining/Smooth/Theorem.lean](Intertwining/Smooth/Theorem.lean) builds a
Mathlib representation equivalence `normalizedWeylEquiv` between the existing
smooth unramified principal series with parameters `α` and `α ∘ w⁻¹`, for
every finite place, rank and Weyl element. This equivalence uses the uniform
domain that excludes `α_i/α_j = q` for ordered distinct indices. Equal
parameters are allowed. `normalizedWeylMap_mul` proves twisted composition on
this uniform domain for arbitrary Weyl products, not just reduced ones.

The individual `normalizedWeylMapOn` requires only the ratios of the inverted
roots for its own Weyl element to avoid `q`, not the full uniform condition.
`normalizedWeylMap_eq_integral` holds on the entire inverted-root convergence
chamber, which implies those specific inequalities without an independent
genericity hypothesis. It identifies the map on every vector with the genuine
inversion-unipotent Haar integral divided by the existing Gindikin–Karpelevich
product. `normalizedWeylMapOn_spherical` gives the normalized vector at the
twisted parameter on the whole individual nonpole domain.

[Intertwining/Smooth/JointRationality.lean](Intertwining/Smooth/JointRationality.lean)
gives finite-level polynomial numerators in all `α_i` and their inverses,
with the common nonzero denominator `∏_(inverted roots) (1 - q⁻¹ r)` on that
domain. The finite quotient is the actual compact group modulo any open right
level; the coefficient formula is not an Iwahori-only proxy.

The proof uses the genuine Iwasawa compact picture and the spherical
Gindikin–Karpelevich bound to obtain absolute convergence. For the
length-additive Haar change of coordinates and analytic dependence on the
regular locus, compare
[Casselman, §6.4, Theorem 6.4.4 and Remark 6.4.5](https://personal.math.ubc.ca/~cass/courses/seminar/casselman.pdf#page=64).
The absolute shell estimates and polynomial identity here do not require
distinct inducing characters. For normalization and the
full product law, compare the universal
Iwahori-fixed module of
[Haines–Kottwitz–Prasad, §2.2, (2.2.1)–(2.2.2)](https://www.math.umd.edu/~tjh/IHA.apr.09.pdf#page=9).
The proof here uses the exact integral on the two rank-two Iwahori cosets,
then the cyclicity of the actual flag vector to get the inverse on the whole
rank-two smooth representation. Restriction along each embedded rank-two
block gives the inverse in arbitrary rank. There is no claim about ramified
or global intertwiners, irreducibility, or an automorphic functional equation.

## Minuscule spherical Hecke eigenvalues

[Minuscule/Theorem.lean](Minuscule/Theorem.lean) computes the actual
finite-place double-coset operator on the normalized unramified principal
series for every rank and every minuscule degree. Write `K` for the
standard integral subgroup, `q` for the cardinality of the residue field,
and `a_I` for the diagonal with the existing uniformizer in the positions
`I`. The operator sums once over each class `xK` inside `Ka_IK`. The generic
`sphericalHeckeOperator` acts on the actual `K`-invariants of any complex
representation and does not depend on representatives.

The minuscule eigenvalue for `r = |I|` is
`(√q)^(r(n-r)) e_r(α)`, where `e_r(α)` is the signed coefficient of
the existing `SatakeParameter.eulerPolynomial`. See
[Macdonald, Chapter V, §§2–4](https://math.berkeley.edu/~corteel/MATH249/macdonald.pdf#page=311)
and [Li–Rapoport–Zhang, §3.4](https://doi.org/10.1007/s00229-024-01572-0) for the
usual Satake transform normalization. Their `q_F` is the residue
cardinality of the group field, denoted by `q` here. At rank two the
one-uniformizer double coset gives `√q (α₀ + α₁)`, not the individual
normalized vector value `α₀ / √q` at the diagonal.

The integral conjugation criterion identifies classes with the images
of the reduced matrices. The explicit Schubert charts then give a
bijection with the varying pivot pattern and its free residue
coordinates. Each cell has `q^d` representatives with the same Borel
weight. The root count cancels the pattern-dependent exponent; the
remaining square-free sum is the native Euler coefficient, including
when inducing values coincide. Evaluation at the identity is sufficient
by the existing fixed-line theorem. This elementary calculation feeds the
full normalized isomorphism below; it does not prove global multiplicity one.

## Normalized spherical Satake isomorphism

[Spherical/NormalizedSatake.lean](Spherical/NormalizedSatake.lean) gives
`Spherical.finitePlaceNormalizedSatake`: for every positive rank and every
finite place of a number field, the complex spherical Hecke algebra for
the actual standard integral subgroup is isomorphic to the algebra of
permutation-invariant Laurent polynomials. No Cartan-decomposition
hypothesis is required from callers: the proof applies the existing
`finitePlace_cartan` in uniformizer coordinates of the same finite place.

[CompactOpenHecke.lean](CompactOpenHecke.lean) shares the finite right-coset
sum with the existing minuscule operators. The opposite endomorphism
algebra of Mathlib's coset representation realizes finite convolution;
evaluation at the identity coset gives finitely supported coefficients on
true double cosets. The pinned Mathlib `HeckeRing` supplies the coset module,
not a convolution algebra. Valuations of the exterior minors bound the Cartan labels of
products; their top coefficient is a nonzero coset count. Induction in
the dominance filtration then identifies monomials of the minuscule
operators and the invertible central operator with a triangular basis.

A minuscule operator of degree `r` maps to `(√q)^(r(n-r)) e_r`; the
central uniformizer class maps to the product of the torus variables.
This is the normalization of
[Gross, Proposition 3.6 and (3.14)](https://people.math.harvard.edu/~gross/preprints/sat.pdf).
[Spherical/Satake.lean](Spherical/Satake.lean)'s `finitePlaceNormalizedSatake_eigenvalue` identifies evaluation
of the transform at the existing unramified inducing values with the
action of **every** convolution operator on the normalized
principal-series fixed line, not just the minuscule generators. This is
a spectral construction; identification with the unipotent orbital integral
in Gross (3.4) is not asserted.

[Spherical/AdelicParameter.lean](Spherical/AdelicParameter.lean) supplies
`Spherical.existsUnique_adelicSatakeParameter`. In an irreducible unitary
Hilbert representation of the actual adelic group, every finite place with
nonzero hyperspecial-fixed space has a unique unordered Core
`SatakeParameter`. The normalized transform evaluated on that multiset is
the eigenvalue of **every** spherical Hecke operator on the **entire**
fixed space. The minuscule and determinant double cosets give every signed
coefficient of its Euler polynomial, including the leading coefficient.
The predicate explicitly requires a nonzero fixed space. As a calibration,
`existsUnique_trivialAdelicSatakeParameter` proves in every rank that the
trivial representation on the complex line satisfies the hypotheses and
that every true double-coset eigenvalue is its right-coset count.
The **local** character-to-parameter correspondence is
[Gross, §6, (6.1)–(6.3)](https://people.math.harvard.edu/~gross/preprints/sat.pdf#page=11);
the adelic assertion follows separately by the direct argument below.

Restriction to one place is not assumed irreducible. Orthogonal compression
identifies a double-coset sum with the number of its right cosets times
the compressed translate. The complementary places commute with the local
action, so the operator is scalar by Hilbert-space irreducibility, even
when the single-place fixed space is infinite dimensional. The symmetric
Laurent character determines the nonzero roots with multiplicities;
repeated roots need no genericity assumption.

[Spherical/CofiniteParameter.lean](Spherical/CofiniteParameter.lean) proves
`Spherical.eventually_existsUnique_adelicSatakeParameter`: for a nonzero,
strongly continuous irreducible unitary adelic representation, **all but
finitely many finite places** have nonzero hyperspecial-fixed vectors and
the parameter above. Indeed every integral single-place translate tends
uniformly to the identity outside finite sets, so normalized compact Haar
averaging of a nonzero vector cannot vanish there. This conclusion does
not assert that the representation is automorphic, or that equality of
its parameters almost everywhere determines the global representation.

## Intrinsic twists and smooth contragredients

For every number field and positive rank,
[IntrinsicSatakeTwist](Global/IntrinsicSatakeTwist.lean) identifies the Hecke
action on the actual finite-order idele class determinant twist. If the
original action has a parameter and the character is unramified, the twist
has a parameter at that same place, obtained by multiplying each root by
the local character. No irreducibility, unitarity, or prior parameter on
the twist is required. The same twist preserves rational left invariance
and the vanishing of every proper rational parabolic constant term and carries the actual global Whittaker periods in
[HeckeDeterminantTwist](Global/HeckeDeterminantTwist.lean).

[UnitarySatakeRoots](Global/UnitarySatakeRoots.lean) proves that where a
unitary adelic action **already has a Satake parameter** (a single scalar
Hecke character on its whole nonzero hyperspecial-fixed space), its
complex-conjugated and reciprocal root multisets coincide, with
multiplicity. Nonzero fixed vectors alone do not imply a parameter: a
direct sum can have two different Hecke characters. For an irreducible,
strongly continuous unitary action on a nonzero Hilbert space, the original
and its global Hilbert contragredient have reciprocal parameters at almost
every finite place. No Ramanujan bound or local admissibility is assumed.
This does not construct a cuspidal representation, continue its global
Euler product, or prove strong multiplicity one.

[LocalContragredientParameter](Global/LocalContragredientParameter.lean)
proves the reciprocal-root theorem for **arbitrary smooth local
representations** with a native spherical parameter; unitarity is not
needed. [HilbertContragredient](Global/HilbertContragredient.lean) instead
constructs one global bounded action on the continuous dual, by inverse
precomposition. Its parameter is unique in the original
`IsAdelicSatakeParameter` interface. [CompareContragredients](Global/CompareContragredients.lean)
identifies the continuous dual fixed space with the continuous dual of
the original fixed space and embeds it into the full smooth algebraic dual.
This embedding is onto when the fixed space is finite dimensional, but we
do not assert surjectivity otherwise.

[RepresentedHermitian](RankinSelberg/RepresentedHermitian.lean) uses the
Satake parameters of any finite family of true unitary adelic actions and
their independently specified global Hilbert duals to prove positivity
of the corresponding local Rankin–Selberg coefficient matrices, in all
prime-power degrees and for varying ranks. The complex-conjugate
multisets arise as a conclusion from those input actions, not an
assumption on separately supplied Euler factors.

The proof identifies the compact-open fixed smooth dual with the full
algebraic dual of the fixed vectors, as in
[Casselman, *Introduction to the Theory of Admissible Representations
of p-adic Reductive Groups*, §2](https://www.math.utah.edu/~ptrapa/math-library/casselman/casselman-p-adic-book.pdf#page=22).
It compares actual inverse double cosets with Hilbert adjoints and proves
the complementary minuscule and determinant identities inside the native
convolution algebra. For the local dual-factor convention, see
[Rudnick and Sarnak, *Zeros of Principal L-functions and Random Matrix
Theory*, §2](https://empslocal.ex.ac.uk/people/staff/mrwatkin/zeta/rudnick-sarnak.pdf#page=9).

## Unramified Casselman–Shalika

[Casselman–Shalika](Whittaker/Spherical/CasselmanShalika.lean) proves the
Haar-normalized formula at every finite place and positive rank, including
repeated parameters and off-chamber vanishing
([Theorem 5.4 and Lemma 5.1](https://numdam.org/item/CM_1980__41_2_207_0.pdf#page=22)).

## Spherical Godement–Jacquet integral

[GodementJacquet/SphericalIntegral.lean](GodementJacquet/SphericalIntegral.lean)
proves the classical unramified standard local factor on the native
finite-place general linear group, at arbitrary rank. Write `q` for the
residue cardinality and `αᵢ` for the inducing parameters. The genuine
spherical coefficient against the characteristic function of integral
matrices, with determinant exponent `s + (n - 1)/2` and hyperspecial volume
one, is absolutely integrable whenever `|αᵢ q^(-s)| < 1` for every i. Its
integral is the reciprocal of the existing Satake Euler denominator
(`GodementJacquet.sphericalZeta_eq_inv_eulerDen`).

The proof identifies multiplicative Haar with the determinant density on
the actual additive matrix space, computes its hyperspecial mass, and
evaluates the integral by successive last-row shells. Each pivot is chosen
only after passing to a fixed Tonelli fibre. The zero extension at singular
matrices and the unaveraged-vector-to-coefficient Fubini step are explicit.
See [Godement–Jacquet, Lemma 6.10](https://doi.org/10.1007/BFb0070263) and
[Humphries, Eq. (1.1) and its spherical discussion](https://arxiv.org/pdf/1903.02031#page=1).
No ramified formula, completed global integral, or converse theorem is
claimed here.

## Finite-place Iwasawa integration

[The normalized unipotent quotient formula](RankinSelberg/README.md#finite-place-iwasawa-orbit-formula)
gives the full integer Iwasawa orbit partition and its explicit residue-cardinality
weights, for both nonnegative and Bochner integrals.

## Real Iwasawa factorization and Haar integration

[RealWhittaker/RealIwasawa.lean](RealWhittaker/RealIwasawa.lean) proves
existence of the upper-unipotent, strictly positive diagonal,
and orthogonal factors of every actual real invertible matrix. Its diagonal
is recovered from the trailing row Gram volumes used by the real spherical
inducing vector. The upper unipotent is the existing long-cell subgroup with
the ordinary strictly upper matrix entries as its coordinates.

[RealWhittaker/IwasawaHaar.lean](RealWhittaker/IwasawaHaar.lean) proves that
the normalized product pushes forward to genuine left Haar on the native
real matrix group. The compact factor is the existing probability Haar on
O(n). In positive diagonal coordinates the density against ordinary diagonal
and unipotent entry Lebesgue measure is
`(∏ᵢ 2/aᵢ) · (∏ᵢ<ⱼ aⱼ/aᵢ)`. Each 2 accounts for the signs placed in the
orthogonal factor; the second product is the inverse Borel modulus.
`realIwasawaMap_measurePreserving` states the full pushforward equality and
`realGLHaar_iwasawa_lintegral` gives the corresponding Tonelli formula. The
same normalization is available in ordinary positive upper-triangular
entries via `realPositiveBorel_raw_lintegral`, with weight
`2ⁿ ∏ᵢ aᵢ^{−(n−i)}` (zero-based indices).
`realIwasawaHomeomorph` gives uniqueness and continuous dependence of the
three factors; `realGLHaar_integrable_iff` and `realGLHaar_integral`
transport genuine Bochner integrability and integration.

[RealWhittaker/RealGLHaarSymmetry.lean](RealWhittaker/RealGLHaarSymmetry.lean)
proves right invariance, inversion invariance, and transpose invariance
for the same Haar normalization. For a left orthogonal-invariant integrand,
`realGLHaar_lower_lintegral` gives the transposed upper-entry formula.
The absolute determinant of multiplication
on the full matrix space is the same on both sides. The result uses the
probability compact-factor convention, not unscaled determinant-weighted
matrix Lebesgue measure. The [real completion interface below](#real-completions-matrix-fourier-transform-and-normalization)
uses `Place.Infinity.equivReal` and `Place.dx_real`.

This is the real case of
[Humphries, *Archimedean Newform Theory for GL(n)*, §2.1.4](https://www.cambridge.org/core/journals/journal-of-the-institute-of-mathematics-of-jussieu/article/archimedean-newform-theory-for-operatorname-mathrm-gln/5B8EF22457D0AAB4E6282B6ABEAC5032).
It supplies the measure normalization for subsequent archimedean
Godement–Jacquet and Whittaker/Stade integrals; it does not evaluate those
integrals or assert a global functional equation.

## The real spherical Jacquet integral

[Real spherical Whittaker functions](RealWhittaker/README.md) gives the
Gaussian radial formula for the actual Jacquet integral, its absolute
convergence on the strict chamber, and its joint entire continuation
at every real invertible matrix.

[`realGroupStade`](RealWhittaker/GroupStade.lean) evaluates the true
equal- and adjacent-rank real spherical Rankin–Selberg integrals on
the unipotent quotient, including their absolute convergence, the
simple-root-coordinate formulas and the full product of real gamma factors.

## The real spherical Godement–Jacquet integral

[GodementJacquet/RealSphericalIntegral.lean](GodementJacquet/RealSphericalIntegral.lean)
proves the real spherical case of
[Humphries, Theorem 4.23 and Proposition 8.20](https://www.cambridge.org/core/journals/journal-of-the-institute-of-mathematics-of-jussieu/article/archimedean-newform-theory-for-operatorname-mathrm-gln/5B8EF22457D0AAB4E6282B6ABEAC5032).
For every rank and every parameter family with Re(s + aᵢ) > 0, the true
Godement–Jacquet integral of the normalized compact-picture coefficient
against the matrix Schwartz Gaussian is absolutely convergent and equals
∏ᵢ Γℝ(s + aᵢ). The measure is the same real Iwasawa Haar probability
normalization on the compact factor described above.

[RealWhittaker/SphericalVector.lean](RealWhittaker/SphericalVector.lean)
uses the existing positive Gram diagonal for the inducing section.
[GodementJacquet/RealGaussian.lean](GodementJacquet/RealGaussian.lean) turns
the existing Euclidean Schwartz Gaussian into the actual matrix Gaussian
and proves the upper-entry Mellin product. On the positive Borel, the
determinant, normalized inducing character, and Haar powers leave exactly
the exponent s + aᵢ − 1 on each positive diagonal. The off-diagonal
Gaussians integrate to one. Finally, an absolutely integrable compact
average gives the normalized matrix coefficient identity. The argument
does not claim the nonspherical or complex-place case, or a global
functional equation.

### Real completions, matrix Fourier transform, and normalization

[GodementJacquet/RealCompletion.lean](GodementJacquet/RealCompletion.lean)
transports the spherical integral to each real completion of a number field,
on the same local type used by the adelic restricted product. It uses
the existing real-place equivalence, additive Haar, module character, and
standard additive character from [Arith](../Arith). It places the Gaussian
in the actual Schwartz space over the completion.

On real matrices,
[GodementJacquet/RealMatrixFourier.lean](GodementJacquet/RealMatrixFourier.lean)
proves that the singular locus has zero entry Lebesgue measure and that
the normalized Gaussian is fixed by Fourier transform for the trace
pairing. The singular-locus argument slices along the identity; every
slice is the zero set of a monic characteristic polynomial. The
Fourier proof uses the existing scalar Gaussian transform in each entry
and the exact matrix trace identity.

[GodementJacquet/RealHaarDensity.lean](GodementJacquet/RealHaarDensity.lean)
identifies the real Iwasawa Haar with the determinant-density measure
on the actual group, with explicit scale
∏_{j=1}ⁿ Γℝ(j). The density is |det X|⁻ⁿ relative to entrywise self-dual
additive Haar. To compute the scale, the trivial spherical coefficient
and an exact Gaussian determinant moment cancel the density. This is
compatible with the probability Haar on the compact factor, not a claim
that the orthogonal subgroup has full-group Haar mass one.
The Iwasawa Haar follows [Humphries, §§2.1.2–4](https://arxiv.org/abs/2008.12406).
The matrix Fourier character in §2.4.4 there uses the entrywise pairing,
equivalently the trace pairing with the second argument transposed.
Our pairing is Tr(XY), and transposition fixes this Gaussian. The
scalar in the matrix density formula is derived from Humphries,
Theorem 4.23, at the trivial inducing section. The same scalar follows
from the square QR Jacobian and the orthogonal-group volume in
[Edelman, §3](https://math.mit.edu/~edelman/publications/eigenvalues_and_condition_numbers.pdf#page=32):
the probability Haar factor compares the geometric frame volume
2ⁿ/∏ Γℝ(j) with the positive-torus measure factor 2ⁿ.

The self-dual entry measure uses the scalar arithmetic additive Haar in
every coordinate. At a finite place the existing spherical zeta measure
instead uses additive Haar with integer-ring mass one; the two entry
measures need not agree at places dividing the different. The
completion-level zeta theorem transports the already evaluated real
spherical integral. See [adelic matrix Poisson summation](#adelic-matrix-poisson-summation)
for the use of the same trace kernel on translated Schwartz–Bruhat tests.

## Adelic matrix Poisson summation

[GodementJacquet/AdelicPoisson/Poisson.lean](GodementJacquet/AdelicPoisson/Poisson.lean)
proves `AdelicPoisson.matrix_poisson` over every Core number field and in every
rank: the two sums over the full rational matrix lattice agree and both
converge absolutely. The transform is the actual Bochner integral on the
matrix adele space, with character `ψ(-Tr(XY))` and the product of the
self-dual additive entry measures. Its local factors use the same
[arithmetic matrix transform](GodementJacquet/ArithmeticMatrixFourier.lean)
as the real-place normalization above, not the finite spherical measure with
integer-ring mass one.

The test space is the finite span of restricted tensors with one joint
archimedean Schwartz factor and arbitrary locally constant, compactly
supported finite factors. At almost every finite place the factor is the
indicator of the integral matrices. The infinite-place factor is not
required to separate across entries or embeddings.
[Translated.lean](GodementJacquet/AdelicPoisson/Translated.lean) applies the
formula to actual left and right adelic general-linear translates of any
such test. The theorem uses the Fourier transform of the translated test;
it does not yet rewrite it as a dual translate times a determinant factor.
Elimination of singular-rank terms and the completed zeta functional equation
are not claimed.

This is the matrix Poisson input of
[Godement–Jacquet, *Global Theory*](https://doi.org/10.1007/BFb0070265);
see also
[Strassberg, Prop. 3.5, pp. 27–28](https://gdz.sub.uni-goettingen.de/download/pdf/PPN235181684_0245/PPN235181684_0245.pdf#page=35),
where the formula for translated tests precedes the removal of singular
matrices. The scalar arithmetic normalization comes from
[Core's Tate theory](../Arith/Thesis/Poisson.lean).

## Unramified Hecke automorphic induction and its Galois-orbit fiber

[HeckeInduction.lean](HeckeInduction.lean) extends
`SatakeParameter.ofUnramifiedHecke` to arbitrary number-field extensions
`e : F ≤ L` (`SatakeParameter.induceUnramifiedHecke`) at finite base places `v`
that are unramified in `L / F` (`∑ w ∈ Artin.above e v, w.relF (inc e) = Module.finrank F L`)
and at every extension `w ∈ Artin.above e v` of which the finite-order Hecke
character `ψ : CFT.Hecke L` is unramified. It proves the local Euler-factor
identities `eulerPolynomial_induceUnramifiedHecke_eq_comp_rankOne` and
`eulerDen_induceUnramifiedHecke`, forward Galois invariance
`induceUnramifiedHecke_baseChange_gal`, and the unconditional automorphic-induction
Galois-orbit fiber equivalence `induceUnramifiedHecke_eventually_eq_iff`: for any
finite Galois extension `e : F ≤ L` and any `ψ₁, ψ₂ : CFT.Hecke L`, the induced
unramified Satake parameters agree above all but finitely many rational primes
(`∀ᶠ p : Nat.Primes in cofinite`) if and only if
`ψ₂ = ψ₁.baseChange σ.toRingHom` for some `σ : Gal(L/F)`. This formalizes
automorphic induction and its `Gal(L/F)`-orbit fiber at the level of local
unramified `SatakeParameter` families and `CFT.Hecke` characters (distinct from
the base-change character-twist descent fiber); it does not construct global
cuspidal `GL_n(𝔸_F)` representations or prove the Satake isomorphism.

## Unramified local base change, Mackey projection formulas, and Hecke base-change fibers

[BaseChange.lean](BaseChange.lean) adds local unramified base change
`SatakeParameter.baseChange` (raising Satake eigenvalues to the relative
residue degree `w.relF i`), character twists `twist` / `twistHecke`, finite
isobaric direct sums `finsetDirectSum`, complex conjugation `conj`,
Rankin–Selberg tensor products `tensor` (bridged to
`RankinSelberg.eigenProducts` via `complexEigenvalues_tensor_conj`), and
all-rank unramified automorphic induction `SatakeParameter.induce` (recovering
`induceUnramifiedHecke` at rank one). It proves all-rank Galois Mackey
restriction `baseChange_induce_eq_finsetDirectSum` (with rank-one Hecke
specialization `baseChange_induceUnramifiedHecke_eq_finsetDirectSum`), the
Artin-reciprocity base-change kernel isomorphism
`galCharEquivHeckeBaseChangeKer : (Gal(L/F) →* (↥qbar)ˣ) ≃* heckeBaseChangeKer e`
(agreeing with `CFT.Descent.ann χ` when `L = χ.H`,
`heckeBaseChangeKer_eq_descentAnn`), exact cardinality
`card_heckeBaseChangeKer` (`Nat.card (Abelianization Gal(L/F))` for arbitrary
finite Galois extensions, and `Module.finrank F L` when abelian),
unramifiedness at base places unramified in `L / F`
(`unramified_of_mem_heckeBaseChangeKer`), the all-rank
principal-series global base-change fiber equivalences for finite-order Hecke
character families (`Fin n → CFT.Hecke F`)
`finsetDirectSum_ofUnramifiedHecke_baseChange_eventually_eq_iff` and
`finsetDirectSum_ofUnramifiedHecke_baseChange_eventually_eq_iff_galChar`
(`Equiv.Perm (Fin n) ⋉ (heckeBaseChangeKer e)^n`, specializing at `n = 1` to
`ofUnramifiedHecke_baseChange_eventually_eq_iff`), and the all-rank abelian
projection formula `induce_baseChange_eq_finsetDirectSum_twists` with local
`L`-factor and Rankin–Selberg corollaries
`eulerDen_baseChange_prod_above_eq_prod_twists` and
`rankinSelberg_eulerDen_baseChange_prod_above_eq_prod_twists`. As in
`Spherical.lean` and `HeckeInduction.lean`, these results cover the unramified
local `SatakeParameter` side and global finite-order `CFT.Hecke`
principal-series fibers. The Petersson realization below constructs the actual
cuspidal Hilbert space and its unramified parameters on irreducible closed
subrepresentations. Discrete spectral decomposition, Strong
Multiplicity One for `n ≥ 2`, and the Arthur–Clozel trace-formula base-change
lift remain separate work.

The pure class-field arithmetic of the Hecke norm kernel, its
Artin-reciprocity isomorphism and cardinality, and the all-place
scalar Artin Euler projection now live in the lightweight module
[HeckeBaseChangeKernel.lean](HeckeBaseChangeKernel.lean). The
existing `BaseChange` module reexports the same declarations,
without changes to their namespace, statements or instances. This
lets elliptic arithmetic use the kernel without importing
principal-series or Rankin–Selberg machinery.

## The global cuspidal Petersson realization

[Global/CuspidalSummand.lean](Global/CuspidalSummand.lean) uses the actual
norm-one adelic automorphic quotient, not a prescribed Hilbert model.
[NormOne](Global/NormOne.lean) splits the determinant-module sequence by
the same positive scalar at every infinite place, with no choice of place.
[CuspidalQuotient](Global/CuspidalQuotient.lean)
constructs its counting-fiber Weil measure from the original left Haar measure.
[AdelicUnimodular](Global/AdelicUnimodular.lean) proves that both the full
adelic general linear group and the determinant-module-one subgroup are
unimodular, so the same normalization is also right invariant. The quotient
measure is locally finite, is invariant under right translations, and has
full support. [CuspidalPetersson](Global/CuspidalPetersson.lean) identifies
the Petersson pairing of square-integrable continuous cuspidal functions
with their quotient integral. Their defining periods vanish along **every**
proper rational parabolic. [CuspidalFixedCharacter](Global/CuspidalFixedCharacter.lean)
identifies the image for any continuous unitary character of the diagonal
real central splitting: restricting to norm one is injective at fixed character
and gives the same image before completion. The whole adelic group acts
strongly continuously and unitarily on the resulting closed cusp space.

In rank one this space is all of the norm-one quotient L², and a nonzero
compactly supported quotient vector exists at every such character. In arbitrary
positive rank each **nonzero irreducible closed subrepresentation**, when
given, has an intrinsic unramified Satake parameter at almost every finite
place; its actual Hilbert contragredient has the reciprocal parameter.
Integrability is not inferred for arbitrary continuous cuspidal functions.
This is the classical Hilbert realization underlying Borel–Jacquet,
*Automorphic forms and automorphic representations* (1979), using the
invariant quotient-measure construction of Folland, *A Course in Abstract
Harmonic Analysis*, 2nd ed., §2.6. The closure here is defined from continuous cuspidal functions, not
identified with an independently defined almost-everywhere kernel. The
Hilbert realization does not itself prove discrete spectral decomposition,
strong multiplicity one or analytic continuation of Rankin–Selberg integrals.

[Global/Reduction/README.md](Global/Reduction/README.md) proves finite
covolume for the actual rational norm-one adelic GL quotient in every
rank over every number field, for arbitrary Haar normalization. Its exact
finite-measure Borel domain and quotient finiteness are the classical
finite-volume conclusion of Goldfeld–Jacquet, §5, p. 23. The stronger
finite-intersection theorem for Siegel sets and spectral decomposition
are not asserted.

## The finite residue Shintani norm

[Shintani/FiniteWeights.lean](Shintani/FiniteWeights.lean) proves the
general-linear case of [Shintani (1976), Lemma 2-6](https://www.jstage.jst.go.jp/article/jmath1948/28/2/28_2_396/_pdf#page=6)
in its Lang form, as in
[Vinroot, Proposition 2.1](https://www.math.wm.edu/~vinroot/ShintaniRealMM.pdf#page=3).
For every extension of finite fields `K/k` and every rank,
`Shintani.residueShintaniNorm` is a bijection from the q-Frobenius
twisted conjugacy classes of the actual `GL(n,K)` to the
ordinary conjugacy classes of `GL(n,k)`. It identifies the
finite stabilizers and preserves normalized class sizes. The
representative theorem matches the ordered product
`X F(X) … F^(d−1)(X)`, where `d = [K:k]`, by conjugacy already over `K`.
Our convention is `U⁻¹ X F(U)` and the forward ordered product;
inverting the source matrix and target representative gives the
reverse-product convention in Shintani's original paper.

[Shintani/FiniteMatrixConjDescent.lean](Shintani/FiniteMatrixConjDescent.lean)
proves the intrinsic converse: if a matrix over the base field is
conjugate to the ordered norm over the finite extension, its ordinary
base-field class is exactly the one returned by the bijection.
For fields the proof now invokes the general reflection theorem from
ordered cyclic factors. The stronger finite-free ring extension theorem
retains its restriction-of-scalars argument: counting injections from
finite polynomial test modules cancels a common direct power.

The proof derives matrix Hilbert 90 from linear independence of the
distinct Frobenius homomorphisms and a basis of fixed columns, without
division by the residue characteristic. A common coefficient period
and the finite order of the first norm block give the two actual Lang
surjections. To descend the norm conjugator from the algebraic closure
to the extension field, a second Lang equation is solved in the units
of the commutative algebra generated by the base norm. This does not
assume semisimplicity or a prime-to-characteristic extension degree.

[Shintani/FinitePlaceNorm.lean](Shintani/FinitePlaceNorm.lean) applies
this package to the existing `finitePlaceIntegralSubgroup`, the
minuscule `reduceIntegralGroup` map, and
`Arith.Local` residue fields for compatible local completions. Every
base residue class is obtained from an actual integral matrix. The
fibers are precisely twisted conjugacy after reduction, with the
conjugating matrix itself liftable to the extension integral subgroup.
[Shintani/FinitePlaceCompatibility.lean](Shintani/FinitePlaceCompatibility.lean)
uses the canonical Core embedding of completions for places lying over
one another. Its reduction square is the one induced by the actual
number-field inclusion; it also commutes with reduction on global
integers. These are residue-level statements, not a norm on local
integral points before reduction.

The closest checked Lean predecessor is the
[FLT development's `Def_TwistedNormClasses.lean`](https://github.com/TianyiPeng/fermats-last-theorem/blob/9e5f05a13048588eeef806e16f4cb2161801bc8a/Definitions/Def_TwistedNormClasses.lean).
It already has ordered norm identities and a `GL(2)`
cyclic-extension norm-class map. The result here is the bijection,
centralizer and counting comparison for all ranks over finite fields,
and its connection to the native integral subgroups. This is a
finite residue input to Track 1.3, not Shintani's irreducible character
lifting theorem, an identity of local-field orbital integrals, or
Arthur–Clozel's automorphic base change theorem.

## The principal-congruence Shintani norm

[Shintani/Congruence](Shintani/Congruence/README.md) gives the cyclic norm
bijection for every positive congruence depth at an actual unramified
finite place of a Galois number-field extension. It identifies
stabilizers and normalized class weights and commutes with reduction
between levels. The quotient is the principal congruence quotient of the
existing finite-place integral group.

## The Shintani norm for integral orders

[Shintani/Order](Shintani/Order/README.md) treats arbitrary finite-index
two-sided ideals of integral matrix orders at unramified finite places.
It proves intrinsic norm and stabilizer matching on the native quotients,
compatibility with all finite reductions of the compact order norm, and
equality of normalized Haar coset averages for finite-quotient class tests.

## Closed discrete rational subgroup, parabolic constant terms, and rank-two Whittaker periodization

The `Global/` subpackage builds the global adelic `GL_n(𝔸_K)` closed discrete
rational subgroup, parabolic constant-term, right-translation representation on
continuous cuspidal functions, and rank-two Fourier–Whittaker periodization
layer on top of `AdelicGL n K` and Core's `Adele.dx K` / `Adele.psi` Haar and
Fourier theory:

- [Global/CyclicBaseChange/RationalNorm.lean](Global/CyclicBaseChange/RationalNorm.lean)
  proves [Arthur–Clozel, *Simple Algebras, Base Change, and the Advanced
  Theory of the Trace Formula*, I §1, Lemma 1.1(i)–(ii)](https://www.math.toronto.edu/arthur/pdf/30.pdf):
  the actual cyclic field norm is conjugate to a unique rational class
  for every finite cyclic Galois extension, and ordinary norm conjugacy
  is equivalent to twisted conjugacy over an infinite base field (in
  particular, over every number field), without a regularity or
  semisimplicity restriction. The proof uses Mathlib's PID module structure
  theorem through the independent monic cyclic-factor existence and
  uniqueness in [CyclicModules](../../LinearAlgebra/Matrix/CyclicModules.lean)
  and the coefficient-extension-compatible actual matrices in
  [CyclicMatrixForm](../../LinearAlgebra/Matrix/CyclicMatrixForm.lean).
  It also supplies the actual twisted centralizer algebra, its
  inclusion into the ordinary norm centralizer
  (`twistedCentralizer_le_normCentralizer`), the scalar
  extension isomorphism from its fixed algebra
  (`twistedCentralizerAlgebra_baseChange`), the centralizer-unit
  isomorphism, and an exact-representative reformulation of norm-class membership
  (`rationalNormClasses_mem_range_iff_exactRepresentative`): the chosen
  representative itself is an ordered norm of a commuting element, not
  just conjugate to one. It is not an arithmetic norm-solvability test.
  The cycle length is recorded by `cyclicNorm_cycleLength` and the
  scalar-extension compatibility of the class map by
  `rationalNormClasses_extension`.
  [FiniteCompatibility](Global/CyclicBaseChange/FiniteCompatibility.lean)
  identifies the finite Frobenius twisted setoid, centralizer subgroup,
  and rational representative with the existing Shintani constructions; the existing finite-field
  conjugacy descent now invokes the general reflection theorem while
  the stronger finite-ring descent remains intact. Both descent routes
  use the same commutative-ring polynomial-module conjugacy criterion.
  The native matrix-unit entry-lifting criterion `Gn.mem_range_map` in
  [GeneralLinear/Basic](../../LinearAlgebra/GeneralLinear/Basic.lean) is used directly by
  Shintani fixed groups and adelic descent. No first-formalization claim
  is made: compare the field-level theorems in
  [Langlands-lib, revision 20124de5, CyclicNormLemma](https://github.com/math-yiluo/Langlands-lib/blob/20124de54138ba3e96c8689cdaaf934ff299d2ba/Langlands/BaseChange/CyclicNormLemma.lean)
  and the [CslibFrontier rational canonical form](https://github.com/cslib-community/cslib-frontier/tree/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf/CslibFrontier/Foundations/LinearAlgebra).
  This implementation uses native Mathlib cyclic quotients and independent
  MIT proofs rather than importing or adapting those implementations.
- [Global/CyclicBaseChange/EllipticNorm.lean](Global/CyclicBaseChange/EllipticNorm.lean)
  proves Arthur–Clozel I §1 Lemma 1.3(i)–(ii) using the actual
  characteristic field of an invertible matrix with irreducible
  characteristic polynomial. Its centralizer after extension is
  the genuine cyclic étale tensor algebra (`extensionCentralizerEquiv`),
  and its actual group of units is identified by `ellipticCentralizerUnitsEquiv`.
  The specified matrix has an exact ordered cyclic norm preimage precisely
  when the characteristic root is a tensor-algebra norm; if the characteristic
  field contains the extension by an F-embedding, such a preimage exists;
  in particular the isomorphism hypothesis stated in Lemma 1.3(ii), p. 8, suffices.
  [TensorNorm](Global/CyclicBaseChange/TensorNorm.lean) compares the actual
  determinant norm with the ordered Galois product, and decomposes the
  scalar-extension algebra into the compositum factors via normal bases.
  [LocalNormReciprocity](../Arith/CFT/LocalNormReciprocity.lean)
  derives local norm compatibility from the existing class field
  theory and globalization of finite-order local Galois characters.
  Its arithmetic interface is parameterized by the existing `CFT.Reciprocity`;
  `PadicEllipticNorm` instantiates it with the already proved class field
  theory when establishing the unconditional local criterion.
  [FieldTransport](Global/CyclicBaseChange/FieldTransport.lean) transports
  ordered matrix norms and scalar norms along compatible field isomorphisms,
  directly using the universe-polymorphic existing
  [`Square.gal`](../ExtendedRiemannHypothesis/LFunction/Galois.lean)
  and `Square.gal_apply_top` from the Artin infrastructure.
  [PadicEllipticNorm](Global/CyclicBaseChange/PadicEllipticNorm.lean) and
  [ArchimedeanEllipticNorm](Global/CyclicBaseChange/ArchimedeanEllipticNorm.lean)
  prove the regular elliptic Lemma 1.4 for arbitrary abstract finite extensions of a p-adic field
  and of the real field respectively, including ramified and non-disjoint
  characteristic fields (characteristic-zero local fields only). In each case an actual matrix is an exact ordered
  norm if and only if its determinant is an actual scalar field norm.
  [CompletionEllipticNorm](Global/CyclicBaseChange/CompletionEllipticNorm.lean)
  applies the criterion to the actual `PlaceGL` and scalar `Place.normMap`
  at every finite and infinite number-field place, using the canonical
  decomposition-group equivalence. It also proves the determinant characterization
  of the image of the full ambient adelic ordered norm on any regular
  elliptic completion component, including split and partially split
  places (`adelic_padicComponent_norm_iff_det`,
  `adelic_infinityComponent_norm_iff_det`). The first return of the
  global generator yields its decomposition-group generator; the witness
  is embedded at that place in the genuine restricted product. These
  results are for cyclic extensions (or for a cyclic decomposition group
  in the local criteria), not simultaneous rational norm membership at
  all places.
  For norm classes use the existing `rationalNormClasses_mem_range_iff_exactRepresentative`
  directly with these exact criteria, without a second class-map interface.
  These are classical local results (also compare the regular tensor and
  elliptic criteria of [Langlands-lib, revision 20124de5](https://github.com/math-yiluo/Langlands-lib/tree/20124de54138ba3e96c8689cdaaf934ff299d2ba/Langlands/BaseChange));
  this implementation connects them through independent proofs to the
  native Core cyclic norm, CFT, and completions. These local results alone
  do not establish the global norm criterion.
- [Global/CyclicBaseChange/PrimeGlobalNorm.lean](Global/CyclicBaseChange/PrimeGlobalNorm.lean)
  proves Arthur–Clozel I §1 Lemma 1.2 in prime cyclic degree over number
  fields: `prime_exact_norm_iff_adelic_components`,
  `prime_exact_norm_iff_completion_norms`, and
  `prime_exact_norm_iff_adelic_norm` give equivalent actual rational,
  completion and simultaneous adelic norm criteria for arbitrary
  invertible matrices, with no semisimplicity or regularity restriction.
  This uses the native grouped primary-power decomposition and full
  polynomial-module commutant, not just individual eigenspaces.
  [HasseNorm](../Arith/CFT/HasseNorm.lean) proves the scalar cyclic norm
  theorem from the exact S-unit index product and the established upper
  norm bound. [LocalPrimaryHasse](Global/CyclicBaseChange/LocalPrimaryHasse.lean)
  transports the original matrix norm to each full decomposition group of
  the compositum and projects to primary residue determinants; at trivial
  decomposition groups the scalar norm is onto.
  [GlobalPrimaryNorm](Global/CyclicBaseChange/GlobalPrimaryNorm.lean)
  applies the scalar theorem to every place and transports the result to
  the actual cyclic tensor algebra. The nilpotent lifting and scalar matrix
  criterion in [PrimaryLifting](Global/CyclicBaseChange/PrimaryLifting.lean)
  recover every positive primary length and multiplicity, including the
  nonsemisimple part. Both primary and Shintani polynomial algebras use
  the extracted [coefficient action](../../Algebra/Polynomial/CoefficientAction.lean);
  the tensor lifts use the existing relative-order unit reduction. The rational class version reuses the existing
  exact-representative equivalence. This is the prime-degree part of the
  classical local–global theorem, not its composite-degree generalization,
  orbital matching, or automorphic induction/descent existence.
- [Arith/Adele/GaloisDescent.lean](../Arith/Adele/GaloisDescent.lean)
  proves the actual restricted-product adele-ring map and fixed-element
  characterization `A_E^{Γ} = A_F` for finite Galois number-field
  extensions, and identifies the induced unit-group map and Galois
  action with the established idelic maps. [AdelicAction](Global/CyclicBaseChange/AdelicAction.lean)
  lifts this to the actual `AdelicGL` (both a matrix and its inverse
  descend), proves faithful scalar extension (`adelicGLMap_injective`),
  gives the continuous Galois action on the genuine rational
  automorphic quotient, and identifies the rational norm with the
  ambient adelic norm. The all-place formula `adelicGLEval_twistedNorm`
  retains the ordered product of transported local components also at
  split places, and `adelicGLEval_twistedNorm_fixed` gives the genuine
  completion-automorphism norm at a fixed place.
  [AdelicOrbit](Global/CyclicBaseChange/AdelicOrbit.lean) constructs the
  actual closed twisted stabilizer and continuous injective orbit map
  on its quotient, identifies the rational points in each rational
  twisted orbit (`rationalGL_mem_adelicTwistedOrbit_iff`), and proves
  that finite Galois automorphisms preserve every ambient Borel Haar
  normalization (`adelicGalois_preservesHaar`). The shared
  [AdelicGroup/Measure](AdelicGroup/Measure.lean) instances use the actual
  locally compact, second-countable unit topology and its Borel sigma
  algebra. [DiscreteQuotient](../../MeasureTheory/DiscreteQuotient.lean)
  uses the common tiling theorem for exact Borel domains and the
  existing fiber average with counting measure. On the actual rational automorphic
  quotient, `automorphicMeasure` is independent of the fundamental
  domain; `automorphicMeasure_Weil` gives the counting-fiber Weil
  integral, and `galQuotientAction_preservesMeasure` proves the Galois
  action preserves this actual quotient measure. These results establish
  the algebraic and measured ambient-group geometry entering the global
  twisted trace calculation (on the full rational quotient, not a finite-volume
  central reduction); they do not assert the local-global norm criterion
  of I §1, Lemma 1.2, orbital-integral matching, the twisted trace identity, or
  global automorphic induction or descent.
- [Global/CyclicBaseChange/UnramifiedUnitTransfer.lean](Global/CyclicBaseChange/UnramifiedUnitTransfer.lean)
  proves the **regular semisimple unit-element unramified cyclic
  fundamental lemma** for
  the actual finite-place `GL_n` groups (Kottwitz, *Base change for unit
  elements of Hecke algebras*, Compositio Math. 60 (1986), p. 239 (which
  cites the already-known GL case via Kottwitz's earlier Lemma 8.8);
  Arthur–Clozel, Chapter I §4, p. 32, with the orbital normalization of §3).
  For every unramified extension of the chosen completions, every
  generator of its decomposition group, and every regular semisimple
  rational norm class, `unit_fundamental_lemma_complex_for_compatible_transport` identifies the
  normalized, absolutely convergent hyperspecial unit orbital integrals.
  `unit_fundamental_lemma_complex` constructs a norm conjugator and identifies the ordinary centralizer with
  the actual twisted centralizer by scalar extension and conjugation;
  the latter Haar is precisely the pushforward of the former.
  Regular-centralizer commutativity makes the matching independent of
  the chosen norm conjugator. `unit_fundamental_lemma_for_regular_twisted`
  also supplies a rational representative of any regular norm. The
  explicit nonnorm clause `ordinaryUnitOrbital_complex_zero_of_not_norm`
  gives an absolutely convergent zero ordinary orbital integral.
  The existing finite-depth polynomial norm theorem is strengthened to
  expose both unit and inverse coefficients, then compactness lifts the
  exact norm to the complete integer ring. Integral Galois descent and
  the genuine lattice/coset correspondence identify the supported
  ordinary and twisted double cosets, with exact stabilizer Haar weights
  in [WeilDoubleCoset](../../MeasureTheory/WeilDoubleCoset.lean). Closed
  semisimple orbit convergence gives genuine Bochner integrability.
  This covers the regular semisimple unit test only. The extension to
  singular semisimple classes (part of Kottwitz’s theorem), the full
  spherical base-change fundamental lemma (Arthur–Clozel I Theorem 4.5),
  and global automorphic-induction/base-change existence remain open in
  this development. No new or first formalization claim is made.
- [Global/CyclicBaseChange/NonInertTransport.lean](Global/CyclicBaseChange/NonInertTransport.lean)
  proves Arthur–Clozel I §5, pp. 48–50, the actual non-inert cyclic
  orbital-integral reduction (equations (5.1)–(5.2)). The first-return
  block of the cyclic place action is exactly the set of all places
  above the base place. The established completed-tensor extension
  decomposes as their actual completion product, and scalar transport
  intertwines coefficient action with a cyclic shift and its return
  automorphism. `tensorTwistedConj_iff_chainNorm` identifies actual
  twisted classes and `ProductOrbital.cycleTwistedConj_normalForm`
  supplies the corresponding one-component normal representative.
  The centralizers, Haar factors (normalized hyperspecial
  at finite places, existing real Haar, a common complex Haar), and
  canonical Weil quotient measures are transported without assumed
  measure compatibility. [ProductOrbital](Global/CyclicBaseChange/ProductOrbital.lean)
  identifies the product-group orbital integral of a tensor of tests
  with the one-component orbital integral of their ordered convolution.
  Its complex identity includes the exact absolute-integrability
  criterion. [Global.CyclicBaseChange.integral_aboveOrbitalCompact](Global/CyclicBaseChange/NonInertTransport.lean)
  gives both absolute convergences and exact equality for continuous
  compactly supported tensor tests and true semisimple return norm,
  using a separable annihilator of that norm and the prescribed
  bi-invariant centralizer Haar. For a regular semisimple return norm,
  `integral_aboveOrbitalCompact_regular` derives the right invariance
  of any chosen left Haar from actual centralizer commutativity,
  so no right-invariance hypothesis remains. The result is on the genuine
  completion groups and actual above-place product, not a finite-level
  group or merely a formal orbital label. It does not assert transfer
  for arbitrary nonfactorizable tests, inert full spherical matching,
  or global spectral trace and automorphic-induction existence.
- [Global/CyclicBaseChange/AmbientOrbitalTrace.lean](Global/CyclicBaseChange/AmbientOrbitalTrace.lean)
  proves the norm-one regular-elliptic geometric diagonal identity
  underlying Arthur–Clozel I §2, Lemma 2.6 (p. 15), on actual cyclic
  number-field adelic matrix groups. The actual global row Fourier
  Jacobian gives `CyclicBaseChange.map_vectorEquiv` and norm-one additive
  Haar invariance; Blichfeldt's argument gives a uniform short vector
  for every genuine covolume-one rational vector lattice. The regular
  elliptic condition (irreducible rational norm characteristic
  polynomial) gives a cyclic basis and hence compact uniform support
  of the regular elliptic kernel on the actual norm-one rational
  quotient. Only finitely many rational twisted classes have nonzero
  support for a fixed compact test. On each regular elliptic class
  the genuine rational stabilizer is the intersection with the
  actual ambient twisted centralizer, and its norm-one quotient is
  compact. Thus the centralizer covolume is positive and finite and
  the actual Bochner orbital integral is absolutely convergent.
  `integral_regularEllipticKernel_ambient_compact` expresses the
  integral of the genuine diagonal kernel as the sum of those
  ambient orbital integrals times their actual rational covolumes,
  using arbitrary compatible Haar normalizations.
  This is the regular-elliptic geometric term for compact continuous
  tests on the norm-one group, not the singular/general central-
  character trace formula, spectral trace identity or automorphic
  induction/descent existence.
- [Global/CyclicBaseChange/CuspidalFibreRecognition.lean](Global/CyclicBaseChange/CuspidalFibreRecognition.lean)
  proves the genuine global cuspidal fibre recognition theorem of
  [Arthur--Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the
  Trace Formula*, Chapter III, Theorem 3.1, p. 201](https://www.claymath.org/library/cw/arthur/pdf/30.pdf).
  The cited cyclic theorem extends here to finite abelian extensions through
  the established abelian Euler projection formula.
  `cuspidalConstituents_baseChange_fibre_iff_normKernel_twist` works for
  an arbitrary finite abelian extension of number fields in the existing
  number-field model, in every positive rank. For actual nonzero minimal
  closed cuspidal constituents of the unitary adelic right action with
  continuous split-center characters, equality of the native residue-degree
  base-change Satake multisets at every place above almost every finite
  place is equivalent to a single determinant twist by an actual global
  norm-kernel Hecke character. The result is thus stated before existence
  of a lifting, as in the classical theorem.
  [CuspidalDeterminantTwist](Global/CuspidalDeterminantTwist.lean) and
  [CuspidalDeterminantConstituent](Global/CuspidalDeterminantConstituent.lean)
  implement the actual unitary twist on the quotient and closed cuspidal
  space, its covariance under right translation, and the twisted full
  central action and intrinsic Satake parameter. The central-ratio argument
  derives the finite-order hypothesis needed by the real-one partial
  Rankin--Selberg theorem; it is not an extra hypothesis of fibre
  recognition. The genuine abelian projection formula, absolute Euler
  product convergence and global meromorphic identity principle then
  identify the sums of orders of the two finite families of continuations.
  The unchanged self constituent supplies a simple pole, so one actual
  cross constituent must agree with a norm-kernel twist. The converse is
  the actual idelic norm-character relation at the unramified places.
  This does not prove existence of a global lift, descent, or automorphic
  induction; nor does it assert uniqueness of the twisting character in
  the presence of self-twists.
- [Global/RationalLattice.lean](Global/RationalLattice.lean) defines the
  diagonal rational embedding `rationalGL n K : GeneralLinearGroup (Fin n) K →* AdelicGL n K`
  and the continuous single-place inclusion `placeGLEmbed n v : PlaceGL n v →* AdelicGL n K`
  (`continuous_placeGLEmbed`, via `RestrictedProduct.mulSingleMonoidHom`), and proves
  injectivity (`rationalGL_injective`), local-evaluation compatibility
  (`adelicGLEval_rationalGL`, `adelicGLEval_placeGLEmbed_same`,
  `adelicGLEval_placeGLEmbed_ne`), and discreteness and closedness of the rational
  subgroup `GL_n(K)` inside `AdelicGL n K` (`discreteTopology_rationalGLRange`,
  `isClosed_rationalGLRange`). It uses the shared
  [`mirabolicSubgroup n R`](MirabolicSubgroup.lean) (`P_n`) and proves over every field `F` that `GL_n(F)`
  is generated by `P_n(F)` and the single last adjacent transposition
  `lastAdjacentSwap` for all `n ≥ 2` (`mirabolic_and_lastSwap_closure_eq_top`),
  and at rank two by `P_2(F)` and `weylElement2 F = ((0, 1), (-1, 0))`
  (`mirabolic2_and_weyl2_closure_eq_top`).
- [Arith/Thesis/SelfDualCovolume.lean](../Arith/Thesis/SelfDualCovolume.lean) proves
  covolume-one normalization `adele_dx_domain_eq_one` for every additive fundamental
  domain of `K` in `𝔸_K`. [Global/ConstantTerm.lean](Global/ConstantTerm.lean) uses
  this normalization to prove existence of compactly bounded exact fundamental domains
  `exists_compact_exact_adele_domain`, and `Kˣ`-dilation Haar invariance
  `adele_measurePreserving_mul_rationalUnit` (by comparing covolume-one fundamental
  domains under `Kˣ`-scaling). For every upper-unitriangular root pattern
  `r : Pattern n` (including all parabolic unipotent radicals `Pattern.ofLT f` and
  maximal parabolic radicals `maximalParabolicPattern n p`), it constructs the
  bi-invariant adelic Haar measure `PatternUnipotent.adelicHaar r K` via inductive
  triangular shears, proves `PatternUnipotent.isHaarMeasure_adelicHaar` and
  `PatternUnipotent.adelicHaar_fundamentalDomain_eq_one`
  ($\operatorname{vol}(U_r(K) \backslash U_r(\mathbb{A}_K)) = 1$ modulo the unipotent
  lattice `PatternUnipotent.rationalSubgroup r K`), defines
  `PatternUnipotent.constantTerm r` and the continuous function-level cuspidality
  predicate `IsCuspidalAutomorphicFunction` (with right-translation representation
  `cuspidalRightAction n K` on `cuspidalFunctionSubmodule n K` and rank-one nonzero
  witness `exists_ne_zero_isCuspidalAutomorphicFunction_rankOne`; no nonzero cuspidal
  witness for `n ≥ 2` is constructed here), and proves the all-rank maximal-parabolic
  cuspidality equivalence `isCuspidalAutomorphicFunction_iff_maximalConstantTerms_eq_zero`
  (vanishing of constant terms along all `GL_n(K)`-conjugates of all proper standard
  parabolic unipotent radicals reduces to the `n - 1` standard maximal parabolics;
  compare [Cogdell–Piatetski-Shapiro (1994), §6, p. 189](https://www.numdam.org/item/PMIHES_1994__79__157_0.pdf)).
- [Global/WhittakerPeriod.lean](Global/WhittakerPeriod.lean) constructs the
  all-rank canonical global generic character
  `globalGenericChar n K : Gn.N n (Adele K) →* ℂˣ` (`continuous_globalGenericChar`,
  trivial on `N_n(K)`, non-degenerate on every simple root via
  `exists_globalGenericChar_simpleRoot_ne_one`, and agreeing via
  `globalGenericChar_comp_finitePlaceInversionEmbed` with
  `Whittaker.StandardCharacter.standardGenericCharacter` on local inversion
  unipotents at every finite place) and the right-translation-compatible global
  Whittaker coefficient `globalWhittakerCoeff` (`globalWhittakerCoeff_mulRight`),
  and derives the all-rank mirabolic-Weyl cuspidality criterion
  `mirabolic_and_lastSwap_isCuspidal_iff` from generation and maximal-parabolic
  reduction. At rank two, it proves the Fourier–Whittaker expansion
  `rankTwo_fourierWhittaker_expansion` under pointwise absolute summability over
  `Kˣ`, Whittaker injectivity on continuous cuspidal functions
  `rankTwo_cuspidal_eq_zero_iff_whittaker_eq_zero` (via the Fourier–Whittaker
  expansion on `K \ 𝔸_K` with trivial zero-term summability, requiring no analytic
  summability hypothesis; compare Jacquet–Langlands, *Automorphic Forms on GL(2)*,
  LNM 114 (1970), §11, Proposition 11.1.1), Whittaker recovery
  `globalWhittakerCoeff_mirabolicWhittakerPeriod` and the mirabolic Whittaker
  periodization criterion `mirabolicWhittakerPeriod_isCuspidal_iff` for generic
  Whittaker functions `IsGlobalRankTwoWhittakerFunction` satisfying local normal
  `Kˣ`-summability (`locally_normal_summable`: a neighborhood-uniform summable
  majorant along `diag(α, 1)`; compare Jacquet–Langlands, LNM 114 (1970), §11,
  proof of Theorem 11.3), the one-directional cuspidal-to-Whittaker recovery
  `isGlobalRankTwoWhittakerFunction_of_cuspidal` under the same local normal
  summability hypothesis, and an explicit nonzero satisfiability witness
  `exists_ne_zero_isGlobalRankTwoWhittakerFunction`.

Smooth/moderate-growth/$Z(\mathfrak{g})$-finite/$K$-finite automorphic-form
conditions, topological continuity of the right-translation action, automatic
rapid decay of cusp forms, global $L$-function functional-equation converse
theorems (`[JL70, Theorem 11.3]`, `[CPS94, Theorem 1]`), higher-rank
Shalika–Piatetski-Shapiro pointwise expansions for `n ≥ 3` remain separate.
[Global/Whittaker/StrongMultiplicityOne.lean](Global/Whittaker/StrongMultiplicityOne.lean)
proves `strongMultiplicityOne_cuspidalConstituents` at every positive rank and
over every number field (cofinite native Satake equality identifies the two
actual cuspidal constituents and their split central characters).

## Minimal-parabolic Whittaker uniqueness

[Whittaker/PrincipalSeries.lean](Whittaker/PrincipalSeries.lean) proves the
minimal-parabolic Rodier theorem for the actual smooth normalized unramified
principal series. At any Core finite place and rank, every smooth character of
the upper unipotent subgroup that is nontrivial on each simple root has a
one-dimensional twisted Jacquet quotient. The induced representation may be
reducible. The equivalence `Whittaker.whittakerCoinvariantsEquiv` is identified
with the normalized Haar integral on the compactly supported open-cell
vectors by `Whittaker.whittakerCoinvariantsEquiv_openCell`. The callable
`Whittaker.whittakerFunctional` has the actual character covariance and is
unique up to scalar. `Whittaker.StandardCharacter.standardGenericCharacter`
gives a genuine smooth generic character at every finite place by reusing the
arithmetic local additive character and its bounded dual unit ball.

The argument uses the original Bruhat decomposition and the actual compact
flag quotient, not a finite model of it. Southwest ranks separate the cells;
a compact unipotent exhaustion and Mathlib's open-orbit theorem control compact supports
on each locally closed cell. Compact averaging reuses
[the existing fixed-vector theorem](CompactInvariants/Exactness.lean).
Nonlongest cells are removed by a simple-root stabilizer whose character is
nontrivial, and the free longest orbit is handled by the existing normalized
unipotent Haar measure. See
[Casselman–Shalika (1980), Corollaries 1.7–1.8](https://numdam.org/item/CM_1980__41_2_207_0.pdf#page=8).
This is uniqueness and existence, not the explicit Casselman–Shalika
spherical value formula or a claim of absolute convergence on arbitrary
principal-series vectors.


## Local mirabolic compact Whittaker tests

[Whittaker/README.md](Whittaker/README.md) describes compact test realization
on the shared mirabolic subgroup at finite places of number fields. The
local API gives compact tests in arbitrary smooth generic representations
and a common identity-normalized test whose two Whittaker evaluations
agree on the whole mirabolic. The compact induction is irreducible and
is contained in every nonzero smooth subrepresentation of the full
algebraic Whittaker coinduction. Essentiality here concerns smooth
subrepresentations only. The adopted global character restricts to the
same standard finite-place character.

## Local mirabolic exact sequence

[Whittaker/README.md](Whittaker/README.md)
describes the Bernstein–Zelevinsky exact sequence on the native smooth
mirabolic representations at each finite place of a number field. The
ordinary column quotient is the actual inflated lower-rank quotient,
and its kernel is canonically identified with compact induction of the
actual theta-coinvariants, naturally in the representation. This neither adds a second local field or
representation model nor assumes the GL-to-mirabolic restriction
injectivity theorem.

## Global mirabolic Eisenstein series

[The global functional equation](Global/MirabolicEisenstein/FunctionalEquation.lean)
identifies the adelic Eisenstein series with that of the Fourier-transformed
vector test on the transpose inverse, inverse character, and complementary
parameter. It agrees on the initial half-plane with the actual Mellin
integral of the nonzero-rational-vector theta series. This holds for all
number fields, positive ranks and arbitrary finite-order central Hecke characters ω: no
rank-th root of ω is required. Translation by a scalar idèle c contributes ω(c)⁻¹.
For ω(t)|t|^(iτ), τ real, the actual shifted Mellin integral and contragredient
functional equation are also proved. General infinite-order characters on the norm-one
idèle class group are not included. The
[constant residue](Global/MirabolicEisenstein/Residue.lean) at the trivial
character is independent of the adelic matrix; an [explicit standard
test](Global/MirabolicEisenstein/StandardTest.lean) gives a simple pole
at one. For every scalar Tate test tensor, including the existing Hecke standard
test, rank one at the identity equals the original `Thesis.Z` on the whole plane. The
rank-n residue at one is Φ̂(0)/n times the rank-one residue for
`standardVectorTest` (whose Fourier value at zero is one); the residue at zero is the negative of the same constant times Φ(0)/n.
The proof generalizes the [existing Tate inversion argument](../Arith/Thesis/Functional.lean)
to integral weights while retaining its weight-one specialization. The underlying [matrix Fourier covariance](Global/MirabolicEisenstein/RowFourier.lean)
and [theta transformation and rapid decay](Global/MirabolicEisenstein/Theta.lean)
use the shared self-dual vector measure and determinant modulus. This
Eisenstein result is analytic input for an integral pairing; it is not yet
the completed Euler product of a pair of cuspidal representations.

References: [Jacquet and Shalika, *On Euler products and the classification
of automorphic representations I*](https://www.math.columbia.edu/~hj/On%20Euler%20products%20I.pdf)
and Jacquet's [classical Gaussian Epstein zeta integral](https://mathweb.tifr.res.in/Documents/Publications/Studies/SM_10-Automorphi-Forms-Representation-Theory-and-Arithmetic.pdf#page=188).
The analytic proof is adapted from the
[MIT-licensed source](https://github.com/autonomy414941/truth-mines/blob/3c6fb717cd2b2e3564ee78ec2c31c21de7f97818/TruthMines/Core/NumberTheory/Automorphic/Global/MirabolicEisenstein.lean).

## Global Rankin–Selberg integral and its two Petersson residues

[Global/RankinSelberg](Global/RankinSelberg/README.md) treats the equal-rank
global integral on the actual quotient by rational matrices and the adelic
center, its functional equation and both residues for rationally invariant inputs
continuous on the norm-one group and with all square height moments. Cuspidal corollaries in higher rank explicitly assume
decay; this does not identify a completed Euler product.

## Archimedean Weil groups, representations, and local factors

[ArchimedeanWeil/](ArchimedeanWeil/README.md) (MIT) formalizes the archimedean
Weil groups `W_ℂ` and `W_ℝ`, the classification of their irreducible and
semisimple continuous finite-dimensional complex representations (and
`d`-dimensional semisimple archimedean Langlands parameters, alongside
non-semisimple counterexamples), Tate–Langlands local `L`-, `ε`-, and
`γ`-factors built on Mathlib's `Complex.Gammaℝ` and `Complex.Gammaℂ` (with
representation-level functoriality and uniqueness), and Tate's archimedean
local zeta integrals and functional equation on the convergence strip.
