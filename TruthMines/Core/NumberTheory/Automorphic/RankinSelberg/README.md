# Local Rankin–Selberg integrals and coefficients

## Unramified coefficient positivity

**Foundation track:** [gln-automorphic, stage 2](../../../FOUNDATIONS.md).
This is classical infrastructure, not a new result on an open problem.

For finite local multisets of complex Satake eigenvalues, the `localMatrix`
entries in degree $k$ are
$$
[T^k]\prod_{a\in A_i}\prod_{b\in A_j}(1-a\overline b T)^{-1}.
$$
Repeated eigenvalues count separately. For a nonzero integral ideal $I$ of
a number field, `idealMatrix` takes the entrywise product of these matrices at
the finite places dividing $I$, with the prime-power exponent given by the
multiplicity of that prime in $I$. It uses `Arith.FinPlace` rather than a new
type of places. Ordinary Satake parameters consisting of complex units enter
by forgetting the unit structure; different ranks can occur in one family.

**Exact scope.** At every prime dividing the ideal, the local factor for
the pair of representations must have the displayed unramified shape for
the result to apply. No temperedness is required. We do not construct
representations from arbitrary input, model ramified tensor products, or
assert analytic continuation or a functional equation. The second multiset
is complex conjugated, not inverted entry by entry. In the unitary
automorphic normalization, the conjugate multiset equals the Satake
multiset of the contragredient, up to permutation; this identification
is not asserted for arbitrary multisets or derived from a representation
in this module.

**Proof.** Put $p_r(A)=\sum_{a\in A}a^r$.
The logarithmic derivative of the genuine local Euler product gives
$$
(k+1)L_{k+1}(i,j)=\sum_{r=0}^k
p_{r+1}(A_i)\,\overline{p_{r+1}(A_j)}\,L_{k-r}(i,j).
$$
Each summand is the entrywise product of a positive semidefinite rank-one
matrix and an earlier coefficient matrix. The constant coefficient is the
all-ones matrix, not the identity. Induction and the Schur product theorem
give local positivity. Applying that same theorem to the finite prime
factorization of the ideal gives the desired global coefficient matrix.

**Lean statements.** `localMatrix_posSemidef` proves positivity for every
prime-power degree; `idealMatrix_posSemidef` proves it at every nonzero
integral ideal. The global theorem uses Mathlib's prime-ideal multiplicity
and the existing number-field finite-place type. The resulting two-entry
and weighted-family Cauchy–Schwarz bounds are `norm_idealMatrix_sq_le` and
`weighted_idealMatrix_sq_le`. The polynomial identity
`eulerSeries_mul_polynomial` clears the genuine unramified Satake
denominator. None of these results uses a conjectural analytic input.

**Shared interface.** The local GL(n) interface in [the common foundation
draft](https://github.com/tomato414941/truth-mines/pull/1000) defines
`SatakeParameter n` with `a.eigenvalues : Multiset ℂˣ`. Its input here
is exactly `a.eigenvalues.map (fun z : ℂˣ => (z : ℂ))`. The same map is
applied at each `Arith.FinPlace K`. The arithmetic-Frobenius convention is
the convention of the shared interface; this coefficient module introduces
no new Satake, representation, or place type.

**Literature.** Humphries–Thorner, *Zeros of Rankin–Selberg L-functions in
families*, Compositio Math. 160 (2024), [equations (3.14)–(3.15)](https://arxiv.org/pdf/2103.05634#page=10),
express the unramified coefficients in terms of Schur polynomials. This is
the unramified positivity used in their proof of the mean-value Theorem 4.1,
not the statement of Theorem 4.1. Pascadi–Thorner,
[§4, Proposition 4.7 and the following remark](https://arxiv.org/html/2508.14888v1#S4),
prove a stronger positive-semidefinite cover statement covering ramified
primes and coefficients of the inverse and logarithm. Here the cover and
the covered function are the unramified Rankin–Selberg product itself.


## Equal-rank local unit test

[EqualRankUnit.lean](EqualRankUnit.lean) proves the unit integral in
Jacquet–Piatetski-Shapiro–Shalika,
[*Rankin–Selberg Convolutions*, §2.7(ii), proof on p. 393](https://www.math.columbia.edu/~hj/Rankin%20Selberg%20convolutions.pdf#page=28).
For every finite place of a Core number field and every positive rank,
a pair of genuine smooth representations with nonzero Whittaker
functionals for the standard character and its inverse admits a single
choice of vectors and a Schwartz–Bruhat test on the last row. Their
equal-rank integral with the normalized Haar measure on the integral
orbit is absolutely convergent and equals one for **every** complex exponent (`exists_equalRank_JPSS_unit`).

The proof uses the actual mirabolic compact-test theorem, not a
spherical or unramified assumption. The descended integrand is supported
on the integral orbit in the Mathlib coset space for the genuine upper
unipotent subgroup, represented by inversion as in the existing left
flag convention. Its probability measure is the pushforward of
normalized Haar restricted to the integral subgroup. The identity
`restrict_weilMeasure_eq_map_integralSubgroup` identifies this local
normalization (with the corresponding group Haar) with the restriction
of any true quotient measure satisfying Weil's formula and
\(\operatorname{vol}(N\cap K)=1\). The theorem
`exists_equalRank_JPSS_unit_of_weil` gives the unit integral directly
for such a full quotient measure. No global quotient measure
construction, spherical Euler factor evaluation, or rationality of
arbitrary zeta integrals is asserted here.

The external [`LocalGelfand.lean` deplete theorem](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Modularity/Aut/LocalGelfand.lean#L517-L528)
gives a level-controlled diagonal unit indicator in the rank-two
Kirillov model over $\mathbb Q_p$. It does not give a paired equal-rank
quotient integral. The present proof does not claim its quantitative
level bound.


## Laurent-polynomial subspace

[EqualRankLaurent.lean](EqualRankLaurent.lean) defines the genuine zeta
integral on the left unipotent quotient. For a right-invariant quotient
measure satisfying the normalized Weil formula, every Laurent monomial
\(q^{-ks}\), \(k\in\mathbb Z\), is the integral of a single test triple
that is absolutely convergent at every complex exponent. The proof
translates the unit test on the right and uses an actual diagonal
matrix with determinant a uniformizer to power \(-k\). It follows that
evaluations at \(q^{-s}\) of Laurent polynomials belong to the complex
span of genuine, everywhere absolutely convergent test integrals
(`finitePlaceLaurentEvaluate_mem_entireEqualRankZetaSpan_of_weil`).

Here \(q=\#\mathcal O_v/\mathfrak m_v\). The exponent uses the Tate
module \(q^{-\operatorname{ord}_v(\det g)}\), i.e. the multiplier on
additive Haar, through the existing `Place.moduleCharacter`. The
topology norm, whose uniformizer has norm `v.step⁻¹`, is used only for
matrix and row neighborhoods. These two normalizations need not agree.
The change-of-variables theorem `exists_equalRank_JPSS_translate`
applies to any absolutely convergent test at the indicated exponent,
not just the unit test.

The group-side input is the unimodularity of the actual finite-place
\(\mathrm{GL}_n\): the left and right matrix Jacobians cancel against the
same determinant density, so every left Haar measure on this group is
right invariant. The local quotient-measure hypotheses remain explicit.
This does not establish the rationality of arbitrary test integrals,
their full fractional ideal, or the local Euler denominator.

### Genuine chamber reduction and paired series (work in progress)

The simple-root and central translations are the actual matrices in
`FinitePlaceGL`.  The common annihilator of their action on the
positive Jacquet quotient yields a recurrence uniform in all other
torus coordinates. At the final cut the radical is trivial, so the
annihilator is a genuine polynomial in the central representation
operator. `WhittakerGrid.lean` and `WhittakerGridSupport.lean` establish
these recurrences and the one-sided support using smoothness and
the nontrivial local additive character.

`ChamberRowTest.lean` proves the integer torus reindexing and the actual
last-row formula; compact locally constant row tests vanish below a
central cutoff and are constant above a second cutoff, uniformly over
compact families of nonzero rows. `WhittakerPairSeries.lean` feeds these
facts into the finite grid theorem: every such actual paired series,
with arbitrary initial integer origin and arbitrary polynomial
specializations of zero constant term, is absolutely summable on one
uniform convergence disk and has one common polynomial denominator
with constant coefficient one (depending only on the representations
and specializations). This is still a statement about the series, not
the full completed quotient integral or the principal fractional
ideal. The adopted normalized quotient measure and its countable
Iwasawa decomposition must be connected without redefining either.
