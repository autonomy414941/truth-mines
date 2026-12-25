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

The construction reuses Core's existing `MatrixApprox.piKronecker` and
`TPower.tmat` (including the multiplication, identity, adjoint, scalar and
diagonal laws), Mathlib's ordinary matrix algebra, permutation matrices,
same-cycle relation, Hermitian spectral calculus and Euclidean representation
machinery, and Core's existing compact-group tensor/conjugate representation
operations and `matrixRep_starProjection`. No alternative gauge-group or
Haar definition is introduced. Unbalanced SU(N) moments (including nonzero
determinant sectors), character expansions of the scalar kernel, other
classical groups, and any four-dimensional mass-gap conclusion are outside
this package.
