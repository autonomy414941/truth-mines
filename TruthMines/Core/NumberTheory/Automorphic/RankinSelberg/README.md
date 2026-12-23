# Unramified Rankin–Selberg coefficient positivity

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

## The actual unipotent quotient and its normalization

`WeilQuotient.lean` specializes the compact-open case of the Weil formula to
the actual matrix group at every finite place of every number field and in
every rank. It uses the existing `Gn.N` subgroup in the quotient
`FinitePlaceGL n v ⧸ Gn.N n (Place.fin v).Completion`, with inversion for the
left-coset convention. It uses the existing longest-inversion Haar measure
for the unipotent subgroup, not a new coordinate-class model. The group
measure gives `GL_n(O_v)` mass one and agrees with the determinant-weighted
matrix measure used by Godement–Jacquet.

`lintegral_unipotentWeil` is the full quotient integration identity for
nonnegative measurable functions. `leftUnipotentQuotientMeasure_restrict_integralGroup`
identifies the restriction to the hyperspecial image with the pushforward of
group Haar restricted to the hyperspecial. In particular the image has mass
one. The general construction in `Core/MeasureTheory/WeilIntegration.lean`
gives uniqueness and, for a right-invariant group measure, invariance under
right translation. It uses one compact-open slice in each double coset and
the reciprocal of its unipotent stabilizer volume. Compare Folland, *A
Course in Abstract Harmonic Analysis*, second edition, Lemma 2.49 and
Theorem 2.51. This package does not evaluate a local Euler integral or
assert a Cartan or Casselman–Shalika formula.
