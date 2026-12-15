# Exact All-Dimension Characterization of Absolutely PPT Werner States

This directory resolves in Lean 4 the all-dimension Werner state open problem from
S. Arunachalam, N. Johnston, and V. Russo, *"Is Absolute Separability Determined by the Partial
Transpose?"*, *Quantum Information & Computation* **15**(7&8) (2015), 0694–0720
(`arXiv:1405.5853v3`, Section 6.1, Theorem 5 & p. 13): for every dimension $n \ge 2$ and every
$\alpha \in \mathbb{R}$, the $n \otimes n$ Werner operator
$\rho_n(\alpha) = (n^2 - n\alpha)^{-1}(I_{n^2} - \alpha S_n)$ is **absolutely PPT**
($(U \rho_n(\alpha) U^\dagger)^{\Gamma_B} \succeq 0$ for all $U \in U(n^2)$) if and only if

$$-\frac{1}{n - 1} \le \alpha \le \frac{1}{n}.$$

## Background and Literature Comparison

In Theorem 5 of `arXiv:1405.5853v3` (Section 6.1, p. 13), Arunachalam, Johnston, and Russo proved
that $\rho_n(\alpha)$ is absolutely separable (hence absolutely PPT) when $-1/n \le \alpha \le 1/n$
and is *not* absolutely PPT when $\alpha < -1/(n - 1)$ or $\alpha > 1/n$, explicitly leaving open
whether $\rho_n(\alpha)$ is absolutely PPT on $[-1/(n - 1), -1/n)$ (checked numerically up to
$n \le 140$). While $n = 2$ is classical (Verstraete–Audenaert–De Moor 2001; Hildebrand 2007) and
the two-qutrit ($n = 3$) extreme-point classification gives the endpoint $\alpha = -1/2$
(Z. Song and L. Chen, *Phys. Rev. A* **112**, 022409 (2025), `arXiv:2409.14347`, Corollary 16(i)),
general all-dimension sufficient spectral criteria based on diagonal dominance / Gershgorin cones
(L. Xiong and N.-S. Sze, *J. Math. Phys.* **67**, 012201 (2026); G. Ahiable, M. Kothakonda, and
A. Winter, `arXiv:2608.03390`, Eq. (31); A. T. Tran, `arXiv:2611.01492`, Theorem C) stop at
$(n + 1)(1 + \alpha) \ge (n - 1)(1 - \alpha) \iff \alpha \ge -1/n$, leaving the band
$\alpha \in [-1/(n - 1), -1/n)$ open for general $n \ge 4$. We settle the full equivalence
uniformly for all $n \ge 2$.

## Proof Mechanism

1. **Sharp partial-transpose bounds for sub-antisymmetric-rank effects**
   (`effect_partialTransposeB_bounds` in `WernerProjectionPT.lean`):
   Writing $I - \alpha S_n = (1 - \alpha) I + 2\alpha P_{\mathrm{anti}}$ with
   $P_{\mathrm{anti}} = \frac{1}{2}(I - S_n)$, every global unitary conjugate
   $P = U P_{\mathrm{anti}} U^\dagger$ is a Hermitian effect $0 \preceq P \preceq I_{n^2}$ of trace
   $n(n - 1)/2$. Expanding $\langle \eta, P^{\Gamma_B} \eta \rangle$ in the Schmidt/Bell-Hadamard
   basis reduces its extreme eigenvalues to two singular-value capacity bounds
   (`WernerSumOfSquares.lean`). Summing all positive eigenvalues of $(|\psi\rangle\langle\psi|)^{\Gamma_B}$
   without the trace cap only yields $\frac{n+1}{2}$ (stopping at $\alpha \ge -1/n$). Enforcing the
   capacity constraint $\sum_{i \le j} u_{i,j} \le \frac{n(n-1)}{2}$ with $0 \le u_{i,j} \le 1$ via
   ascending sorting $y_0 \le y_1 \le \dots \le y_{n-1}$, dual threshold multiplier $\mu = y_0 y_1$,
   and the 3-term sum-of-squares identity
   $$2 y_0^2 + \sum_{i \ge 2}(y_i - y_0 - y_1)^2 + \frac{1}{2}\sum_{i,j \ge 2}(y_i - y_j)^2 \ge 0$$
   proves $P^{\Gamma_B} \preceq \frac{n}{2} I$ alongside $-\frac{n-1}{2} I \preceq P^{\Gamma_B}$,
   establishing sufficiency on $[-1/(n - 1), 1/n]$ (`wernerState_isAbsolutelyPPT_of_mem_Icc`).
2. **All-dimension necessity** (`mem_Icc_of_wernerState_isAbsolutelyPPT` in `WernerStatesAPPT.lean`):
   Diagonalizing $\rho_n(\alpha)$ by the block-Hadamard unitary `schmidtHadamard` (`SchmidtHadamard.lean`)
   and pairing $\mathrm{Sym}^2(\mathbb{C}^{n-1})$ with $\Lambda^2(\mathbb{C}^n)$ via the involution
   $(a, b) \leftrightarrow (b + 1, a)$ inside Hildebrand's $n \times n$ LMI (`HildebrandLMI.lean`)
   forces $\alpha \ge -1/(n - 1)$, while the maximally entangled test vector at $U = I$ forces
   $\alpha \le 1/n$.

## Verification

```bash
lake build TruthMines.AbsolutePPTSeparability.Questions
python3 -E -B tools/verify_lean.py --compiled --require-compiled TruthMines/AbsolutePPTSeparability/*.lean
python3 -E -B -O tools/check_submission.py --diff upstream/main
```

All proofs are pure Lean 4 kernel-checked (`propext`, `Classical.choice`, `Quot.sound`), with zero
`sorry`, zero `native_decide`, and zero external certificates. Whether $\rho_n(\alpha)$ is also
*absolutely separable* on $[-1/(n - 1), -1/n)$ for $n \ge 3$, as well as the general
$\mathrm{APPT}_{m,n} = \mathrm{ASEP}_{m,n}$ problem, remains open.
