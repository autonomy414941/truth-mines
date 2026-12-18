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
3. **All-dimension absolute two-copy Bose-symmetric extendibility of APPT Werner states**
   (partial progress on `arXiv:1405.5853v3`, Section 7, across the Section 6.1 APPT Werner family
   for the bare $(1, 2)$ two-copy Bose-symmetric extension criterion of M. Navascués, M. Owari,
   and M. B. Plenio, *Phys. Rev. A* **80**, 052306 (2009), `arXiv:0906.2731`, Definition 1 — the
   base non-PPT Bose-symmetric extension condition of A. C. Doherty, P. A. Parrilo, and
   F. M. Spedalieri, *Phys. Rev. A* **69**, 022308 (2004), `arXiv:quant-ph/0308032`, Section II,
   Eqs. (5)–(6)):
   - **`wernerState_isAbsolutelyTwoBoseExtendible_of_isAbsolutelyPPT`** (`SymmetricExtensionAPPT.lean`):
     for every local dimension $n \ge 2$ and every $\alpha \in [-\frac{1}{n-1}, \frac{1}{n}]$ —
     including the unresolved subinterval $[-\frac{1}{n-1}, -\frac{n}{n^2-2})$ for $n \ge 3$
     outside the Gurvits–Barnum separable ball — every global unitary conjugate
     $U \rho_n(\alpha) U^\dagger$ ($U \in U(n^2)$) admits an explicit positive semidefinite
     two-copy Bose-symmetric extension $\sigma_{A B_1 B_2}$ supported on
     $\mathbb{C}^n \otimes \operatorname{Sym}^2(\mathbb{C}^n)$ with
     $\operatorname{Tr}_{B_2}(\sigma) = U \rho_n(\alpha) U^\dagger$.

## Background and Literature Comparison

### 1. Werner states (`WernerStatesAPPT.lean`)
In Theorem 5 of `arXiv:1405.5853v3` (Section 6.1, p. 13), Arunachalam, Johnston, and Russo proved
that $\rho_n(\alpha)$ is absolutely separable (hence absolutely PPT) when $-1/n \le \alpha \le 1/n$
and is *not* absolutely PPT when $\alpha < -1/(n - 1)$ or $\alpha > 1/n$, leaving open whether
$\rho_n(\alpha)$ is absolutely PPT on $[-1/(n - 1), -1/n)$ for general $n$. We settle the full
APPT equivalence uniformly for all $n \ge 2$ via sharp partial-transpose bounds for
sub-antisymmetric-rank Hermitian effects (`effect_partialTransposeB_bounds` in
`WernerProjectionPT.lean`). Note that since
$\operatorname{Tr}(\rho_n(\alpha)^2) = \frac{n(1 + \alpha^2) - 2\alpha}{n(n - \alpha)^2}$ is
invariant under global unitary conjugation, the Gurvits–Barnum separable-ball theorem (*Phys. Rev. A*
**66**, 062311 (2002), `arXiv:quant-ph/0204159`, Corollary 3, $\operatorname{Tr}(\rho^2) \le \frac{1}{n^2 - 1}$)
guarantees absolute separability on the larger subinterval
$-\frac{n}{n^2 - 2} \le \alpha \le \frac{1}{n}$ (covering all of $[-1, 1/2]$ for $n = 2$ and
reaching $-3/7$ for $n = 3$), leaving $[-\frac{1}{n-1}, -\frac{n}{n^2 - 2})$ for $n \ge 3$ (e.g.,
$[-1/2, -3/7)$ for $n = 3$) unresolved for absolute separability.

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

### 3. Two-copy Bose-symmetric extensions on APPT Werner states (`SymmetricExtensionAPPT.lean`)
Reference `[56]` in Section 7 of `arXiv:1405.5853v3` is A. C. Doherty, P. A. Parrilo, and
F. M. Spedalieri (*Phys. Rev. A* **69**, 022308 (2004), `arXiv:quant-ph/0308032`), whose Section II
formulates $k$-copy Bose-symmetric extensions on $\mathcal{H}_A \otimes \operatorname{Sym}^k(\mathcal{H}_B)$
via swap/projector support and partial-trace constraints (Eqs. (5)–(6)) together with PPT
constraints on the extension (Eqs. (7)–(8)). The bare $(1, k)$ Bose-symmetric extension hierarchy —
requiring $\sigma \succeq 0$, $(I_A \otimes P_{\operatorname{Sym}^k})\sigma = \sigma = \sigma(I_A \otimes P_{\operatorname{Sym}^k})$,
and $\operatorname{Tr}_{B_2 \dots B_k}(\sigma) = \rho$ without additional PPT constraints on $\sigma$ —
is studied directly in M. Navascués, M. Owari, and M. B. Plenio (*Phys. Rev. A* **80**, 052306
(2009), `arXiv:0906.2731`, Definition 1). At level $k = 2$, bare Bose-symmetric extendibility
(`IsTwoBoseExtendible`) is incomparable with ordinary PPT in general (it rules out families of PPT
bound-entangled states, while bare two-copy Bose-symmetric extendibility alone does not imply PPT),
and its dual witnesses violate the $mn \operatorname{Tr}(W^2) \le 3 (\operatorname{Tr} W)^2$
Frobenius cap used for linear/CMC criteria.

For unrotated ($U \otimes U$-invariant) Werner states, P. D. Johnson and L. Viola (*Phys. Rev. A*
**88**, 032323 (2013), `arXiv:1305.1342`) determined exact ordinary $k$-extendibility thresholds.
Those thresholds do not settle the *absolute* Bose-symmetric problem, because conjugating
$\rho_n(\alpha)$ by an arbitrary global unitary $U \in U(n^2)$ breaks $U \otimes U$ Werner symmetry
and deforms the reduced marginal $\operatorname{Tr}_B(U \rho_n(\alpha) U^\dagger)$ away from
$\frac{1}{n} I_n$.

By affine interpolation between the APPT Werner endpoints $\alpha = 1/n$ and $\alpha = -1/(n - 1)$,
our proof constructs explicit primal two-copy Bose-symmetric extensions across all $U \in U(n^2)$:

1. **Affine right-inverse lift (`SymmetricExtensionDefs.lean`,
   `four_smul_partialTraceB_boseSymmetrize`,
   `isTwoBoseExtendible_of_two_mul_succ_smul_sub_kron_posSemidef`)**:
   Computing $4 \operatorname{Tr}_{B_2}(\text{boseSymmetrize } A) = (n + 2) A + \operatorname{Tr}_B(A) \otimes I_n$
   shows that any $\sigma$ on $\mathbb{C}^m \otimes \mathbb{C}^n$ satisfying
   $2(n + 1)\sigma - \sigma_A \otimes I_n \succeq 0$ admits an explicit two-copy Bose-symmetric
   extension. This directly handles the upper endpoint $\alpha = 1/n$ for all $n \ge 2$ and the
   lower endpoint $\alpha = -1/(n - 1)$ for all $n \ge 4$ (where the identity margin
   $(n^2 - 2n - 4)/2 \ge 2$ is non-negative).
2. **Two-qubit lower endpoint $n = 2, \alpha = -1$ (`SymmetricExtensionIdentityMinusPure.lean`,
   `isTwoBoseExtendible_one_sub_pureStateProj`,
   `isTwoBoseExtendible_unitaryConj_one_sub_pureStateProj`)**:
   For $n = 2$, $[-1, 1/2]$ already lies inside the Gurvits–Barnum separable ball (and Johnston's
   2013 $2 \otimes n$ `APPT = ASEP` theorem); to keep our all-dimension Lean theorem self-contained
   without formalizing the Gurvits–Barnum ball, we give a direct Schmidt-pair sum-of-squares
   Bose-symmetric extension of $I_{mn} - |u\rangle\langle u|$ covering $1 + S_2 = 2(I_4 - |\Psi^-\rangle\langle\Psi^-|)$.
3. **Sharp $3 \otimes 3$ trace-3 projection operator bound (`SymmetricExtensionAPPT.lean`,
   `three_by_three_affine_bose_posSemidef`)**:
   The genuinely critical case outside known absolute-separability bounds is the three-qutrit
   subinterval $\alpha \in [-1/2, -3/7)$, controlled by the lower endpoint $n = 3, \alpha = -1/2$
   where the naive identity margin $(n^2 - 2n - 4)/2 = -1/2$ becomes negative. We prove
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
states for $m, n \ge 3$, (ii) PPT-constrained symmetric extensions (`[DPS04]` Eqs. (7)–(8),
$k \ge 2$) and higher $k \ge 3$ Bose-symmetric extensions on APPT states, (iii) the full
block-matrix Covariance Matrix Criterion $\gamma(\rho) \ge \kappa_A \oplus \kappa_B$ on APPT
states, and (iv) whether $\rho_n(\alpha)$ is absolutely separable on
$[-\frac{1}{n - 1}, -\frac{n}{n^2 - 2})$ for $n \ge 3$ (and the general
$\mathrm{APPT}_{m,n} = \mathrm{ASEP}_{m,n}$ problem).
