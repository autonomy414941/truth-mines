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

## Normalized Weil integration on the actual unipotent quotient

[WeilQuotient.lean](WeilQuotient.lean) specializes the compact-open Weil
formula to every finite place of every number field and every rank. It uses
the existing unitriangular subgroup `Gn.N` and Mathlib's actual coset space,
with inversion for left quotients. The quotient measurable structure is
the Borel structure of the quotient topology, and its measure is regular
and invariant under the right group action without assumptions on
unimodularity in the concrete statement.

The unipotent Haar measure is transported from the existing longest-Weyl
inversion measure, with an integral transport theorem. Group Haar gives
the hyperspecial subgroup mass one and agrees with the determinant-weighted
matrix measure from Godement–Jacquet. Its right invariance uses the same
native left and right matrix Jacobians and one determinant density.

- `lintegral_unipotentWeil` and `integral_unipotentWeil` integrate,
  respectively, every nonnegative measurable test and every measurable
  integrable complex test.
- `leftUnipotentQuotientMeasure_restrict_integralGroup` identifies the
  measure on the hyperspecial image, of mass one, with the restricted
  group-Haar pushforward.
- `integral_leftUnipotentQuotient_hyperspecialOrbit` integrates on every
  hyperspecial orbit by Haar averaging on that subgroup with the reciprocal
  unipotent stabilizer mass. The test need not be right fixed.

The compact-open proof is in
[WeilIntegration.lean](../../../MeasureTheory/WeilIntegration.lean):
a single translated slice per double coset, weighted by the reciprocal
stabilizer mass, has fiber integral one. Tonelli and Bochner Fubini give
the integration identities; uniqueness shows independence from the
auxiliary compact-open subgroup. The common inverse-coset projection and descent are also the ones used by
the existing compact homogeneous Peter–Weyl construction. For a left
N-invariant local zeta integrand on the group, use
`InverseCoset.descend` and `InverseCoset.measurable_descend`;
`InverseCoset.descend_inverseCoset` identifies its values on the group.
The Haar transport equation lets this integrand use the existing
longest-Weyl Haar convention, while the matrix-density identity matches
the group-Haar convention used by Godement–Jacquet.

See Folland, *A Course in Abstract Harmonic Analysis*, second edition,
Lemma 2.49 for the averaging map and Theorem 2.51 for the invariant-measure
criterion and formula for G/H. Here inversion presents H\G, and the proof
constructs the compact-open quotient measure. General right invariance is
proved only for right-invariant group Haar, as is verified for finite-place
GL. This does not claim the Iwasawa sum over all diagonal orbits, or the
evaluation of a local Euler integral. For the modulus convention, in rank two
the stabilizer of diag(ϖ,1)K has upper-right entry in ϖO and mass 1/q,
so the orbit weight is q, the residue cardinality, not the norm-step
parameter of the local topology.

## Equal-rank local zeta integrals (JPSS)

[EqualRankUnit.lean](EqualRankUnit.lean) constructs one actual test triple
with absolutely convergent unit integral at every complex exponent, for
arbitrary positive rank and any pair of smooth representations admitting
nonzero standard and inverse-standard Whittaker functionals. It uses the
adopted normalized full quotient of [WeilQuotient.lean](WeilQuotient.lean)
directly, by its hyperspecial restriction. The test is supported on that
orbit. [LocalZetaKernel.lean](LocalZetaKernel.lean) defines the genuine
descended continuous kernel and the arithmetic variable. [EqualRankLaurent.lean](EqualRankLaurent.lean) proves actual
simultaneous right translation of arbitrary convergent tests, giving all
Laurent monomials by translating the unit test. Here the actual determinant
factor is the Tate modulus `Place.moduleCharacter`, not the topology norm.
The prior rank-two diagonal-unit construction in
[LocalGelfand.lean](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Modularity/Aut/LocalGelfand.lean#L517-L528)
does not establish these paired all-rank local integrals; no quantitative
level bound from that theorem is claimed.

The intended full result is the convergence and rationality theorem and
fractional ideal in Jacquet–Piatetski-Shapiro–Shalika,
[*Rankin–Selberg Convolutions*, §2.7(i)–(ii), pp. 390–393](https://www.math.columbia.edu/~hj/Rankin%20Selberg%20convolutions.pdf#page=28).
`JacquetChamberFinite.lean` supplies a genuine positive Jacquet
translation annihilator, independent of the vector, for actual smooth
admissible finitely generated representations. The full simple-root
and central coordinate recurrence follows in `WhittakerGrid.lean`;
`WhittakerGridSupport.lean` gives the true lower support. The central
row test has a uniform finite transition interval on compact families
of nonzero rows. `ChamberRowTest.lean` constructs the integer coordinate
equivalence and this row formula.

`RecurrenceGridAnalytic.lean` gives the true absolutely convergent
separated grid after arbitrary zero-constant polynomial substitution;
`WhittakerPairSeries.lean` uses it on the actual paired Whittaker
coefficients and Schwartz test. `CompactChamberData.lean` proves
finiteness of the whole right-compact Schwartz profile together with
both translated representation vectors. The Haar integral of any
function of these data uses a single finite measurable partition.

`ChamberWeights.lean` identifies the exact determinant exponent
(sum_i (i+1)b_i) and inverse modular exponent
(sum_i(i+1)(n-i)b_i) for integer simple-root/central coordinates.
The arithmetic parameter is (q^{-s}), (q) the residue cardinality.
`ChamberAveraging.lean` proves lower support, integrability on each
actual compact orbit representative, absolute summability of the
weighted Haar integrals of norms, and one uniform denominator with
constant one for all such weighted compact-average series.

`RationalGerm.lean` embeds the genuine rational function field in
eventual germs on the positive real parameter axis.
`ZetaRationalSpan.lean` defines the ordinary complex span of rational
continuations of the actual local integrals. `LaurentIdeal.lean` proves
the algebraic normalization and uniqueness of a cleared Laurent ideal
containing the common denominator, using the ordinary polynomial PID
and localization.

The proof in `IwasawaConnection.lean` integrates the genuine nonnegative
norm over the whole quotient and then obtains the complex integral on a
common right half-plane, using the shared countable Iwasawa orbit
identities as explicit inputs. `ZetaFractionalIdeal.lean` proves stability
of the ordinary complex span under Laurent multiplication by real
right translation, and `EqualRankLFactor.lean` proves the unique
normalized inverse-polynomial generator by feeding in that rationality
theorem. The shared Iwasawa proofs are not yet adopted at this checkpoint;
their application, not an assumed classical theorem, is the remaining
integration. This development does not assert a local functional
equation, a Langlands factor comparison, or a global converse theorem.
