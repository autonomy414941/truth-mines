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
GL. The normalization at the base orbit is the one used below.

## Finite-place Iwasawa orbit formula

[IwasawaOrbitGeometry.lean](IwasawaOrbitGeometry.lean) proves, at every
finite place and rank, that the true left quotient is the disjoint union
of its open hyperspecial orbits $N(F_v)a_\ell K$, with
$\ell\in\mathbb Z^n$ and $a_\ell=\operatorname{diag}(\varpi_v^{\ell_i})$.
Existence uses the adopted Borel–hyperspecial factorization and uniqueness
uses the integral overlap.

[IwasawaStabilizerMass.lean](IwasawaStabilizerMass.lean) identifies the
normalized unipotent Haar with the entry product and evaluates the actual
stabilizer $N(F_v)\cap a_\ell K a_\ell^{-1}$. Its mass is
$q_v^{\sum_{i<j}(\ell_j-\ell_i)}$, where $q_v$ is the residue-field
cardinality, not the step of the topological norm. The inverse mass is
the inverse Borel modulus. In rank two the stabilizer for
$\operatorname{diag}(\varpi,1)$ has upper-right entry in $\varpi\mathcal O$
and mass $1/q_v$, so the orbit weight is $q_v$.

[IwasawaQuotientIntegral.lean](IwasawaQuotientIntegral.lean) uses those
weights to sum the hyperspecial compact averages. The nonnegative formula
`lintegral_leftUnipotentQuotient_iwasawa_arithmetic` works before integrability
is known. The complex Bochner formula
`hasSum_integral_leftUnipotentQuotient_iwasawa_arithmetic` requires a measurable
integrable test. Neither assumes right $K$-invariance. To unfold a local zeta
integrand, use `InverseCoset.descend` for its genuine left-invariant function
and then the relevant formula.

This is the complex-coefficient, discrete torus form of
[Kurinczuk–Matringe, Corollary 2.6](https://doi.org/10.1007/s00029-016-0258-6).
Normalize $\operatorname{vol}(A_n(\mathcal O))=\operatorname{vol}(K)
=\operatorname{vol}(N\cap K)=1$. Decompose the diagonal torus as
$\bigsqcup_{\ell\in\mathbb Z^n} a_\ell A_n(\mathcal O)$.
The diagonal units have modulus one and are absorbed into the
$K$-average by its Haar invariance, after the torus averaging which allows
one to lift the probability average on $(K\cap B_n)\backslash K$.
Thus the diagonal integral becomes counting measure in $\ell$ with the
inverse modulus above. The formal result goes beyond compactly supported
locally constant tests in its analytic class; it does not assert
arbitrary-coefficient integration or evaluate a Rankin–Selberg local factor.

The root coordinate shear proof in
[UnipotentCoordinates.lean](../UnipotentCoordinates.lean) is shared by the
finite-place comparison and the previously established adelic
[constant terms](../Global/ConstantTerm.lean). The real-specific
[longest-cell chart](../RealWhittaker/UnipotentCoordinates.lean) has its
own existing upper-index interface and is unchanged.
