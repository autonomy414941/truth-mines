# Absolutely PPT Quantum States: Werner Characterization, Covariance Matrix Non-Detection, and Two-Copy Bose-Symmetric Extensions

This directory formalizes in Lean 4 three families of results addressing open problems from
S. Arunachalam, N. Johnston, and V. Russo, *"Is Absolute Separability Determined by the Partial
Transpose?"*, *Quantum Information & Computation* **15**(7&8) (2015), 0694–0720 (`arXiv:1405.5853v3`):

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
3. **All-dimension absolute two-copy Bose-symmetric extendibility of APPT Werner and boundary
   singular APPT states** (partial progress on `arXiv:1405.5853v3`, Section 7, for the first level
   $k = 2$ two-copy Bose-symmetric extension criterion of A. C. Doherty, P. A. Parrilo, and
   F. M. Spedalieri, *Phys. Rev. A* **69**, 022308 (2004), `arXiv:quant-ph/0310075`, Section II,
   Eq. (3)):
   - **APPT Werner states (`wernerState_isAbsolutelyTwoBoseExtendible_of_isAbsolutelyPPT`)**: for
     every local dimension $n \ge 2$ and every $\alpha \in [-\frac{1}{n-1}, \frac{1}{n}]$ —
     including the entire open Section 6.1 interval $[-\frac{1}{n-1}, -\frac{1}{n})$ for $n \ge 3$
     — every global unitary conjugate $U \rho_n(\alpha) U^\dagger$ ($U \in U(n^2)$) admits an
     explicit positive semidefinite two-copy Bose-symmetric extension $\sigma_{A B_1 B_2}$ on
     $\mathbb{C}^n \otimes \operatorname{Sym}^2(\mathbb{C}^n)$ with
     $\operatorname{Tr}_{B_2}(\sigma) = U \rho_n(\alpha) U^\dagger$.
   - **Boundary singular APPT states (`isAbsolutelyTwoBoseExtendible_of_isAbsolutelyPPT_of_det_eq_zero`)**:
     for all $m, n \ge 2$, every singular ($\det \rho = 0$) absolutely PPT state $\rho$ on
     $\mathbb{C}^m \otimes \mathbb{C}^n$ equals $(mn - 1)^{-1}(I_{mn} - |u_0\rangle\langle u_0|)$
     for a unit vector $|u_0\rangle$ and is absolutely two-copy Bose-symmetric extendible across all
     $U \in U(mn)$.
   - **Separable soundness and strict separation beyond PPT (`isTwoBoseExtendible_of_isSeparableState`,
     `exists_isPPT_not_isTwoBoseExtendible`)**: every separable state across arbitrary finite
     dimensions admits a two-copy Bose-symmetric extension, whereas an explicit rational $3 \otimes 3$
     Choi–Horodecki PPT bound-entangled state $\rho_{\mathrm{Choi}}$ is certified as non-extendible
     ($\operatorname{Re}\operatorname{Tr}(\rho_{\mathrm{Choi}} W_{\mathrm{Choi}}) = -5/421 < 0$) by
     an integer dual Bose-symmetric witness $W_{\mathrm{Choi}}$.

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
We prove that Eq. (42) holds on every absolutely PPT state across all bipartite dimensions
$m, n \ge 2$ via a zero-loss Legendre witness family (`LegendreCovarianceWitness.lean`), an
all-dimension $(m, n) \ne (2, 2)$ Frobenius witness cap (`FrobeniusWitnessBound.lean`), and an
exact $2 \otimes 2$ rank-1 + PT-rank-1 decomposition (`TwoQubitCovariancePPT.lean`), with
non-vacuity certified on the 2-qubit Bell state (`bellState_violates_covarianceMatrixCriterion`).
The full block-matrix CMC $\gamma(\rho) \ge \kappa_A \oplus \kappa_B$ and its locally filtered
strengthenings remain open on APPT states for $m, n \ge 3$.

### 3. Two-copy Bose-symmetric extensions on APPT Werner and singular APPT states (`SymmetricExtensionAPPT.lean`, `SymmetricExtensionIdentityMinusPure.lean`)
Reference `[56]` in Section 7 of `arXiv:1405.5853v3` is A. C. Doherty, P. A. Parrilo, and
F. M. Spedalieri (`arXiv:quant-ph/0310075`), whose hierarchy tests whether $\rho_{AB}$ admits a
$k$-copy Bose-symmetric extension on $\mathcal{H}_A \otimes \operatorname{Sym}^k(\mathcal{H}_B)$
(Section II, Eq. (3) for bare Bose-symmetric extensions; Eq. (4) with additional PPT constraints).
Even at the first level $k = 2$ without PPT constraints on the extension, `IsTwoBoseExtendible`
strictly separates separable states from PPT bound entanglement already in $3 \otimes 3$
(`exists_isPPT_not_isTwoBoseExtendible`), and unlike linear witness families with
$mn \operatorname{Tr}(W^2) \le 3 (\operatorname{Tr} W)^2$, dual two-Bose witnesses
(`boseSymmetrize W ≥ 0`) violate the Frobenius witness cap (`mn \operatorname{Tr}(W^2) / (\operatorname{Tr} W)^2`
grows linearly with $n$). Compared with recent non-detection results for generalized Choi map
witnesses on APPT states, symmetric extensions form an SDP feasibility hierarchy rather than a
fixed positive-map witness cone.

Our proof constructs **explicit primal two-copy Bose-symmetric extensions** through three ingredients:

1. **Affine right-inverse lift (`SymmetricExtensionDefs.lean`,
   `isTwoBoseExtendible_of_two_mul_succ_smul_sub_kron_posSemidef`)**:
   Computing $4 \operatorname{Tr}_{B_2}(\text{boseSymmetrize } A) = (n + 2) A + \operatorname{Tr}_B(A) \otimes I_n$
   (`four_smul_partialTraceB_boseSymmetrize`) shows that any $\rho$ on
   $\mathbb{C}^m \otimes \mathbb{C}^n$ satisfying $2(n + 1)\rho - \rho_A \otimes I_n \succeq 0$
   admits an explicit two-copy Bose-symmetric extension. This immediately resolves the upper Werner
   APPT endpoint $\alpha = 1/n$ for all $n \ge 2$ (`isTwoBoseExtendible_upperEndpoint`) and the
   lower Werner APPT endpoint $\alpha = -1/(n - 1)$ for all $n \ge 4$
   (`isTwoBoseExtendible_lowerEndpoint_ge_four`).
2. **Universal rank-$(mn - 1)$ extension and singular APPT characterization
   (`SymmetricExtensionIdentityMinusPure.lean`, `isTwoBoseExtendible_one_sub_pureStateProj`,
   `eq_smul_one_sub_pureStateProj_of_isAbsolutelyPPT_of_det_eq_zero`)**:
   Using Schmidt decomposition $|u\rangle = \sum_k s_k |\hat{w}_k\rangle \otimes |v_k\rangle$ and
   the Bose-symmetric tripartite vectors
   $|\Phi_{k,l}\rangle = s_l |\hat{w}_k\rangle \otimes (|v_k, v_l\rangle + |v_l, v_k\rangle) - s_k |\hat{w}_l\rangle \otimes |v_l, v_l\rangle$,
   every $I_{mn} - |u\rangle\langle u|$ ($\|u\| = 1$) across arbitrary dimensions $m, n$ admits an
   explicit two-copy Bose-symmetric extension. Combining this with Hildebrand's $2 \times 2$
   eigenvalue inequality at a zero eigenvalue proves that every singular ($\det \rho = 0$) APPT
   state on $\mathbb{C}^m \otimes \mathbb{C}^n$ ($m, n \ge 2$) equals
   $(mn - 1)^{-1}(I_{mn} - |u_0\rangle\langle u_0|)$ and is therefore absolutely two-copy
   Bose-symmetric extendible (`isAbsolutelyTwoBoseExtendible_of_isAbsolutelyPPT_of_det_eq_zero`),
   also settling the $n = 2, \alpha = -1$ Werner endpoint.
3. **Sharp $3 \otimes 3$ sub-rank-3 operator bound (`SymmetricExtensionAPPT.lean`,
   `three_by_three_affine_bose_posSemidef`)**:
   At the critical three-qutrit lower endpoint $n = 3, \alpha = -1/2$, where the naive identity
   margin $(n^2 - 2n - 4)/2 = -1/2$ becomes negative, we prove
   $\frac{15}{2} I_9 + (P_A \otimes I_3) - 8 P \succeq 0$ for every $3 \otimes 3$ orthogonal
   projection $P$ ($P^2 = P = P^\dagger$) of trace $3$ by combining reduced-state eigenbasis
   sorting, slice Cauchy–Schwarz $p \mu_i \ge E_i$, $\mu_0 + \mu_1 + \mu_2 = 3$, and the rational
   harmonic cap $\frac{y_0}{15/2 + 3 y_0} + \frac{y_1}{15/2 + y_1 + 2 y_0} + \frac{y_2}{15/2 + y_2 + 2 y_0} \le \frac{1}{8}$.

## Verification

```bash
lake build TruthMines.AbsolutePPTSeparability.Questions
python3 -E -B tools/verify_lean.py --compiled --require-compiled TruthMines/AbsolutePPTSeparability/*.lean
python3 -E -B -O tools/check_submission.py --diff upstream/main
```

All proofs are pure Lean 4 kernel-checked (`propext`, `Classical.choice`, `Quot.sound`), with zero
`sorry`, zero `native_decide`, and zero external certificates. Open problems remaining beyond these
theorems include: (i) two-copy Bose-symmetric extendibility of general full-rank non-Werner APPT
states for $m, n \ge 3$, (ii) PPT-constrained symmetric extensions (`[DPS04]` Eq. (4), $k \ge 2$)
and higher $k \ge 3$ Bose-symmetric extensions on APPT states, (iii) the full block-matrix
Covariance Matrix Criterion $\gamma(\rho) \ge \kappa_A \oplus \kappa_B$ on APPT states, and (iv)
whether $\rho_n(\alpha)$ is absolutely separable on $[-1/(n - 1), -1/n)$ for $n \ge 3$ (and the
general $\mathrm{APPT}_{m,n} = \mathrm{ASEP}_{m,n}$ problem).
