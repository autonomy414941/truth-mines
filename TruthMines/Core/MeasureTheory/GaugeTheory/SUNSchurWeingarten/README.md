# Schur–Weyl commutant and balanced unitary Weingarten calculus

This foundation extends the native fundamental-representation identities in
[the parent module](../SUNSchurWeingarten.lean) to every tensor degree and
every positive rank. The normalized Haar measure remains the existing
`sunHaar N` of the actual compact special-unitary matrix group.

The external theorem is the unitary Weingarten integration formula:
B. Collins, *Moment methods on compact groups: Weingarten calculus and
its applications*, Proc. ICM 2022, vol. 4, pp. 3142–3164,
[DOI 10.4171/ICM2022/114](https://doi.org/10.4171/ICM2022/114),
Theorems 2.2–2.3 (pseudoinverse Gram formulation and the unitary permutation
basis); see also B. Collins and P. Śniady, *Integration with respect to the
Haar measure on unitary, orthogonal and symplectic group*, Comm. Math. Phys.
264 (2006), 773–795, [arXiv:math-ph/0402073](https://arxiv.org/abs/math-ph/0402073),
Proposition 2.2 and Corollary 2.4, equation (11).

For `i,i',j,j' : Fin k → Fin N`, the theorem evaluates the actual integral

```text
∫_SU(N) (∏_t U_{i(t),j(t)}) conj(∏_t U_{i'(t),j'(t)}) dU
 = ∑_{σ,τ∈S_k} δ_{i, i'∘σ⁻¹} Wg_N(σ⁻¹τ) δ_{j, j'∘τ⁻¹}.
```

The matrix of the coefficients is the Moore–Penrose inverse of
`G_{σ,τ} = N^(# cycles of σ⁻¹τ)`. Cycles include singleton fixed points.
It is the ordinary inverse when `k ≤ N`; the inverse-permutation convention here
agrees with Collins–Śniady (11) by inverting the two summation permutations
and using its class-function property (a permutation is conjugate to its inverse); the full theorem also covers
`k > N`, where the synthesis columns need not be independent. The reciprocal
functional calculus is zero at zero. No truncation or rank restriction on
the tensor degree is used.

The unitary formula transfers to balanced special-unitary moments because
each unitary matrix is a phase times a special-unitary matrix, and the phases
cancel between the k defining and k conjugate factors. The formal proof
works directly with special-unitary Haar: it proves the tensor-power
commutant is unchanged on passing from SU(N) to U(N), identifies its entire
space with place permutations, and evaluates the existing Haar orthogonal
projection on the resulting invariant space. There is no assumed commutant
theorem, assumed independence, or unproved Haar moment in the definitions.
The theorem is the commutant form of Schur–Weyl duality, not its full
irreducible highest-weight decomposition.

| Module | Main content |
|---|---|
| `TensorPower.lean` | Unitary specialization of the existing tensor-power matrices and actual place-permutation action |
| `UnitaryCommutant.lean` | Scalar-phase transfer, root-of-unity separation of occupations, Hermitian diagonalization and polynomial extension to all matrix powers |
| `Polarization.lean` | Inclusion–exclusion polarization of mixed symmetrized tensor products (Ryser inclusion–exclusion) |
| `SchurWeyl.lean` | `schurWeyl_commutant`: exact two-way equality of the commutant and permutation span; finite-dimensional application of the existing von Neumann bicommutant theorem |
| `Gram.lean` | `gram_entry`, spectral pseudoinverse and `weingartenProjection` with both Penrose triple identities and Hermitian orthogonal-projection properties |
| `Moments.lean` | `balanced_projection` identifies the existing compact Haar invariant projection with this Gram projection; `balanced_haar_weingarten` evaluates the balanced integral |
| `WeingartenFunction.lean` | `weingartenMatrix_eq_inverse` for `k ≤ N`, `weingartenMatrix_eq_function`, `weingarten_conj` (class function), and `balanced_haar_weingarten_function` (scalar permutation-sum formula) |

The construction reuses Core's existing `MatrixApprox.piKronecker`,
the neutral `LinearAlgebra.TensorPower.tmat` (entry, identity and scalar laws),
and the additional multiplication, adjoint and diagonal laws, Mathlib's ordinary matrix algebra, permutation matrices,
same-cycle relation, Hermitian spectral calculus and Euclidean representation
machinery, and Core's existing compact-group tensor/conjugate representation
operations and `matrixRep_starProjection`. No alternative gauge-group or Haar definition is introduced. The
unbalanced determinant sectors are handled by the extensions below;
scalar-kernel character expansions and other classical groups are
separate topics. No four-dimensional mass-gap conclusion is claimed.


## Mixed tensors: all special-unitary determinant sectors

The classical first fundamental theorem for special-linear mixed
tensors says that the duality pairing and the oriented determinant
tensor generate all mixed tensor invariants. Here the theorem is
proved on the genuine compact SU(N) fundamental representation
with its Hermitian-dual (complex-conjugate) factors. Compare Traves,
[Invariant Theory and Differential Operators](https://www.usna.edu/Users/math/traves/_files/documents/gbsa.pdf),
Theorem 6.2, and the SU(N) polynomial Haar integrations in Borisenko,
Voloshyn and Chelnokov, [arXiv:1812.06069](https://arxiv.org/abs/1812.06069),
section 2, eqs. (19)–(21). The latter uses compressed generalized
special-unitary Weingarten coefficients; this implementation uses
an explicit augmented ordinary balanced Gram inverse.

For any positive N and degrees r,s≥0, the actual mixed representation
is the r-fold defining tensor power times the s-fold conjugate power.
If N does not divide r−s, its entire invariant space and every
matrix-entry Haar moment vanish by the primitive central scalar.
If r=s+qN, write ε(i) for the genuine rank-N oriented Levi-Civita
coefficient, the determinant of the coordinate matrix with column
basis vectors indexed by i. For σ∈S_r and pair multi-index (i,j),
let z be the inverse place-permuted i. The synthesis coefficient is

```text
C[(i,j),σ] = δ_(z restricted to its first s slots, j)
             ∏_(b=0)^(q−1) ε(z restricted to its b-th remaining N-slot block).
```

The entire invariant subspace is exactly the complex span of these
columns (no linear-independence or rank restriction). Its Haar
orthogonal projector is

```text
P_(r,s) = ((N!)^q)^(-1) C Wg_N,r Cᴴ .
```

Here Wg_N,r is the existing true Moore–Penrose inverse of the
ordinary balanced permutation Gram matrix at the larger tensor degree.
Every mixed matrix-entry monomial Haar integral is the corresponding
entry of this projector; equivalently it is the double permutation sum
with the existing ordinary convolution kernel Wg_N(σ⁻¹τ). The negative
sector s=r+qN is the conjugate of the formula after swapping the two
sets of tensor slots. This includes q=0, both pure determinant sectors,
and all singular Gram ranges.

| Module / declaration | Content |
|---|---|
| `Moments.lean` | `mixedRep`: actual unitary mixed tensor representation; the previous balanced representation is its specialization |
| `VolumeTensor.lean` | true determinant tensor, full matrix transformation law, q-fold product and exact squared norm (N!)^q |
| `DeterminantSector.lean` | `insertion_intertwines`, `insertion_adjoint_mul`, `positive_sector_projection_gram`, `chargedSynthesis_entry`, `positive_sector_invariants` |
| `MixedMoments.lean` | `mixed_invariants_zero`, `negative_sector_invariants`, `mixed_sector_cases`, `mixedMoment_zero`, and `positive_sector_mixedMoment_function` / `negative_sector_mixedMoment_function` |

The insertion into the balanced tensor space is the actual tensoring
with q invariant determinant vectors, of squared norm (N!)^q.
The existing Haar projector and Schur–Weyl permutation Gram projection
are compressed along this intertwiner; the invariant-space equality
is proved in both directions. All tensor index splits are native finite
type equivalences. No representation, invariant, or Haar evaluation
is assumed as a hypothesis.

## Deterministic Haar rotation and asymptotic freeness

**Source:** J. A. Mingo and R. Speicher, *Free Probability and Random
Matrices*, Springer (2017), Chapter 4, Theorem 9, p. 111
([authors' text](https://rolandspeicher.com/wp-content/uploads/2019/02/mingo-speicher.pdf)).

The rank parameter is `n+1` (so every ordinary normalized trace is
defined). Two separately convergent deterministic matrix sequence
star-subalgebras `S,T` have limiting normalized traces for every element
of each algebra, including all noncommutative star-polynomials in any
chosen generating families. No joint convergence is assumed for the
unrotated pair. The actual Haar unitary `U(n+1)` multiplies the second
family by conjugation. The theorem establishes:

* existence of every mixed normalized trace moment, in expectation and
  almost surely, with unchanged separate marginal distributions
  (`haar_rotation_asymptotic_freeness`);
* zero limit for all alternating words with zero limiting marginal
  means, including odd lengths (`alternating_centered_limit`,
  `odd_alternating_limits`);
* joint convergence on a single full-measure set for **every** word of
  any countable (in particular finite) two generating families
  (`haar_rotation_joint_moments`). Including adjoints gives the joint
  star-distribution. The common probability space has actual normalized
  unitary Haar marginals, with no cross-rank independence assumption.

The even alternating estimates use the existing balanced Haar
Weingarten integration and the actual unitary Haar measure: scalar
phase invariance transfers this balanced formula from special unitary
Haar. The scaled finite permutation Gram tends to identity, so its
inverse is uniformly bounded at high rank. Centered permutation
contractions are bounded by the product of the Frobenius norms, whose
squared norms are controlled by the separate star-moments. Doubling a
word with its adjoint bounds its genuine normalized trace second moment
by a constant times rank to the power minus two. Summability gives
almost-sure convergence, and Jensen gives expectation convergence.
Exact centering expansion, cyclicity and merging a neighboring block at
an inserted unit give the all-word induction. Cyclic merging and
subtracting the limiting scalar mean of the merged block also proves
the odd alternating criterion.

| Module | Content |
|---|---|
| `AsymptoticGram.lean` | Scaled native Weingarten inverse asymptotic |
| `TraceContraction*.lean` | Exact permutation trace splicing, Frobenius bound, ordinary trace and adjoint/disjoint-sum recovery |
| `HaarConjugation*.lean` | Native Haar contraction formula, centered expectation and squared-trace bounds, summable almost-sure limit |
| `HaarMarginalMoments.lean`, `HaarWordLimits.lean` | Deterministic star-marginals, actual alternating words, normalized matrix means |
| `HaarCenteringExpansion.lean`, `HaarWordReduction.lean` | Exact expansion and cyclic unit reduction |
| `HaarAsymptoticFreeness.lean`, `HaarAlternatingOdd.lean` | Full joint moment convergence and tracial freeness criteria |

This is ordinary convergence in noncommutative distribution, not
strong convergence in operator norm or any continuum gauge-theory
existence or mass-gap assertion.
