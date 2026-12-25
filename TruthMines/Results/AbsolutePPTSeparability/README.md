# Absolutely PPT Quantum States: All-Dimension Werner Characterization and Trace-Norm Covariance Matrix Non-Detection

This directory formalizes in Lean 4 two results addressing open problems from S. Arunachalam,
N. Johnston, and V. Russo, *"Is Absolute Separability Determined by the Partial Transpose?"*,
*Quantum Information & Computation* **15**(7&8) (2015), 0694–0720 (`arXiv:1405.5853v3`):

1. **All-dimension Werner state APPT characterization** (resolved; `arXiv:1405.5853v3`,
   Section 6.1, Theorem 5 & p. 13): for every dimension $n \ge 2$ and every $\alpha \in \mathbb{R}$,
   the $n \otimes n$ Werner operator $\rho_n(\alpha) = (n^2 - n\alpha)^{-1}(I_{n^2} - \alpha S_n)$
   is **absolutely PPT** ($(U \rho_n(\alpha) U^\dagger)^{\Gamma_B} \succeq 0$ for all
   $U \in U(n^2)$) if and only if
   $$-\frac{1}{n - 1} \le \alpha \le \frac{1}{n}.$$
2. **All-dimension non-detection of absolutely PPT states by the trace-norm Covariance Matrix
   Criterion** (partial progress on `arXiv:1405.5853v3`, Section 7): for all local dimensions
   $m, n \ge 2$, every absolutely PPT state $\rho$ on $\mathbb{C}^m \otimes \mathbb{C}^n$, and all
   finite Hilbert–Schmidt orthonormal Hermitian observable families $\{A_i\}$ on $\mathbb{C}^m$ and
   $\{B_j\}$ on $\mathbb{C}^n$, the Gittsovich–Gühne–Hyllus–Eisert trace-norm consequence of the
   Covariance Matrix Criterion (*Phys. Rev. A* **78**, 052319 (2008), `arXiv:0803.0757v3`,
   Proposition IV.2, Eq. (42))
   $$\|C(\rho, A, B)\|_{\mathrm{Tr}}^2 \le \bigl(1 - \operatorname{Tr}(\rho_A^2)\bigr)\bigl(1 - \operatorname{Tr}(\rho_B^2)\bigr)$$
   holds unconditionally, where
   $C(\rho, A, B)_{i,j} = \operatorname{Re}\operatorname{Tr}(\rho(A_i \otimes B_j)) - \operatorname{Re}\operatorname{Tr}(\rho_A A_i)\operatorname{Re}\operatorname{Tr}(\rho_B B_j)$.

## Background and Literature Comparison

### 1. Werner states (`WernerStatesAPPT.lean`)
In Theorem 5 of `arXiv:1405.5853v3` (Section 6.1, p. 13), Arunachalam, Johnston, and Russo proved
that $\rho_n(\alpha)$ is absolutely separable (hence absolutely PPT) when $-1/n \le \alpha \le 1/n$
and is *not* absolutely PPT when $\alpha < -1/(n - 1)$ or $\alpha > 1/n$, leaving open whether
$\rho_n(\alpha)$ is absolutely PPT on $[-1/(n - 1), -1/n)$ for general $n$. We settle the full
equivalence uniformly for all $n \ge 2$ via sharp partial-transpose bounds for
sub-antisymmetric-rank Hermitian effects (`effect_partialTransposeB_bounds` in
`WernerProjectionPT.lean`).

### 2. Trace-norm Covariance Matrix Criterion on APPT states (`CovarianceMatrixAPPT.lean`)
In Section 5.1 (Theorem 1) of `arXiv:1405.5853v3`, Arunachalam, Johnston, and Russo showed that
the realignment / CCNR criterion $\|R(\rho)\|_{\mathrm{Tr}} \le 1$ cannot detect entanglement in
any absolutely PPT state, and in Section 7 (Outlook) posed the broader open question:

> "For instance, are there other separability criteria that can be shown to be incapable of
> detecting entanglement in absolutely PPT states? There are separability criteria such as those
> based on covariance matrices [55] and symmetric extensions [56] for which we still do not know
> the answer."

Here [55] is O. Gittsovich, O. Gühne, P. Hyllus, and J. Eisert (`arXiv:0803.0757v3`), whose general
Covariance Matrix Criterion (Proposition III.1) is the block-matrix condition
$\gamma(\rho) \ge \kappa_A \oplus \kappa_B$ (which can be strengthened further by local filtering),
and whose Proposition IV.2, Eq. (42) is the trace-norm consequence
$\|C(\rho, A, B)\|_{\mathrm{Tr}}^2 \le (1 - \operatorname{Tr}(\rho_A^2))(1 - \operatorname{Tr}(\rho_B^2))$.
Unlike CCNR—where the realignment map $R$ is linear and its trace norm $\|R(\rho)\|_{\mathrm{Tr}}$
is bounded by the constant $1$ (`Corollary IV.11` of `arXiv:0803.0757v3` derives CCNR from
Proposition IV.2)—the trace-norm CMC has a nonlinear, local-purity-dependent right-hand side and
detects PPT bound entanglement that CCNR misses. We prove that Eq. (42) nevertheless holds on
every absolutely PPT state across all bipartite dimensions $m, n \ge 2$. Since APPT coincides with
absolute separability for $\min(m, n) = 2$ (Hildebrand 2007; Johnston 2013), the new mathematical
content lies in $m, n \ge 3$. The full block-matrix CMC $\gamma(\rho) \ge \kappa_A \oplus \kappa_B$
and its locally filtered strengthenings are *not* proved here and remain open on APPT states.

Proof outline:

1. **Zero-loss Legendre witness family** (`LegendreCovarianceWitness.lean`):
   Singular-value basis rotation (`exists_orthonormal_diag_sum_eq_nuclearNorm`), shifting by the
   traceless reduced states $X_A = \rho_A - I_m / m$ and $X_B = \rho_B - I_n / n$, and introducing a
   Legendre scale $\alpha > 0$ produces a family of block-positive Hermitian operators
   $W(\alpha) = \text{cmcLegendreWitness}(\alpha, X_A, X_B, A', B')$ whose nonnegativity on
   product states yields Proposition IV.2 for all separable states
   (`nuclearNorm_crossCovarianceMatrix_sq_le_of_isSeparableState`) and whose nonnegativity on $\rho$
   for all $\alpha > 0$ recovers Eq. (42) with zero algebraic loss
   (`diag_sum_sq_le_of_cmcLegendreWitness_nonneg`).
2. **All dimensions $(m, n) \ne (2, 2)$ via Frobenius witness cap**
   (`FrobeniusWitnessBound.lean`, `cmcLegendreWitness_frobenius_le_three`):
   Using the internal APPT purity bound $mn \operatorname{Tr}(\rho^2) \le 3/2$
   (`purity_mul_dim_le_three_halves_of_isAbsolutelyPPT`; note that sharper APPT purity bounds such
   as $\operatorname{Tr}(\rho^2) \le 4/(3mn)$ for $mn \equiv 0 \pmod 4$, $mn \ge 8$ are already
   known in A. T. Tran, `arXiv:2608.09832`, Theorem 1, and our weaker bound is purely an internal
   helper), every Hermitian operator $W$ with $\operatorname{Tr} W > 0$ and
   $mn \operatorname{Tr}(W^2) \le 3 (\operatorname{Tr} W)^2$ satisfies $\operatorname{Tr}(\rho W) \ge 0$
   on all $\rho \in \mathrm{APPT}_{m,n}$ (`trace_mul_nonneg_of_isAbsolutelyPPT_of_frobenius_le`).
   For $2 \le m \le n$ with $(m, n) \ne (2, 2)$, orthogonal decomposition of $W(\alpha)$ together
   with $m + 3 \le 2n$ (which implies $2(m - 1)(n - 1) \ge m^2 - 1$) establishes
   $mn \operatorname{Tr}(W(\alpha)^2) \le 3(\operatorname{Tr} W(\alpha))^2$ for every $\alpha > 0$;
   $n < m$ follows by bipartite subsystem swap (`swapBipartite`).
3. **Internal $2 \otimes 2$ step via exact rank-1 + PT-rank-1 decomposition**
   (`TwoQubitCovariancePPT.lean`, `twoQubit_nuclearNorm_crossCovarianceMatrix_sq_le_of_isPPT`):
   Although $2 \otimes 2$ is already classically implied by Horodecki's PPT = separable theorem,
   the Frobenius condition $m + 3 \le 2n$ fails at $(2, 2)$. To state the Lean theorem uniformly
   for all $m, n \ge 2$ without importing Horodecki's theorem, $W(\alpha)$ for the orthonormal
   Pauli basis is decomposed identically as
   $|\psi_P\rangle\langle\psi_P| + (|\psi_Q\rangle\langle\psi_Q|)^{\Gamma_B}$
   (`cmcLegendreWitness_pauli3_eq_proj_add_pt`), proving Eq. (42) for all $2 \otimes 2$ PPT states
   via 3D singular-value decomposition and $O(3)$ Pauli reflection/unitary implementation.
   Non-vacuity of entanglement detection is certified on the 2-qubit Bell state
   (`bellState_violates_covarianceMatrixCriterion`, $9/4 > 1/4$).

## Verification

The public definitions and four settled `Claim.*` propositions live in [`Statement.lean`](Statement.lean), with their proofs exported in [`Solution.lean`](Solution.lean).

```bash
lake build TruthMines.Results.AbsolutePPTSeparability.Solution
python3 -E -B tools/verify_lean.py --compiled --require-compiled TruthMines/Results/AbsolutePPTSeparability/*.lean
python3 -E -B -O tools/check_submission.py --diff upstream/main
```

All proofs are pure Lean 4 kernel-checked (`propext`, `Classical.choice`, `Quot.sound`), with zero
`sorry`, zero `native_decide`, and zero external certificates. Whether $\rho_n(\alpha)$ is also
*absolutely separable* on $[-1/(n - 1), -1/n)$ for $n \ge 3$, whether the full block-matrix CMC
$\gamma(\rho) \ge \kappa_A \oplus \kappa_B$ (and its locally filtered versions) can detect
entanglement in APPT states, and the general $\mathrm{APPT}_{m,n} = \mathrm{ASEP}_{m,n}$ problem
remain open.
