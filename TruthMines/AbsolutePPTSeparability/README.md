# Generalized Choi Maps and All-Dimension Werner States on Absolutely PPT States

This package resolves in Lean 4 two open problems from S. Arunachalam, N. Johnston, and V. Russo,
*"Is Absolute Separability Determined by the Partial Transpose?"*, *Quantum Information &
Computation* **15**(7&8) (2015), 0694–0720 (`arXiv:1405.5853v3`), on the structure of the set
$\mathrm{APPT}_{m,n}$ of **absolutely PPT** bipartite quantum states (states $\rho$ such that
$(U \rho U^\dagger)^{\Gamma_B} \succeq 0$ for every global unitary $U \in U(mn)$).

## Main New Results

1. **All positive Cho–Kye–Lee generalized Choi maps fail to detect entanglement in $\mathrm{APPT}_{3,3}$**
   (`twoQutrit_generalizedChoi_posSemidef_of_isAbsolutelyPPT` in `GeneralizedChoiMaps.lean`):
   For the Cho–Kye–Lee family $\Phi_{b,c} : M_3(\mathbb{C}) \to M_3(\mathbb{C})$ normalized with
   $a = 2 - b - c$ (Cho, Kye & Lee, *Linear Algebra Appl.* **171** (1992), 213–224), positivity
   holds if and only if $b, c \ge 0$, $b + c \le 2$, and either $b + c \le 1$ or
   $(b + c - 1)^2 \le bc$. Arunachalam, Johnston, and Russo (2015, Theorem 3, Section 5.3,
   Figure 2, and Section 7 *"Outlook"*) proved $(\mathrm{id}_3 \otimes \Phi_{b,c})(\rho) \succeq 0$
   on $\mathrm{APPT}_{3,3}$ only on a dark-shaded subset excluding the exposed curved region
   $1 < b + c$, $(b + c - 1)^2 \le bc$, leaving the rest open after $10^8$ random numerical trials.
   We prove unconditionally that
   $$(\mathrm{id}_3 \otimes \Phi_{b,c})(\rho) \succeq 0 \qquad \text{for all positive } \Phi_{b,c} \text{ and all } \rho \in \mathrm{APPT}_{3,3}.$$
   *Proof mechanism*: Along the exposed boundary sphere $(2 - b - c)^2 + b^2 + c^2 = 2$ (where
   $ab + bc + ca = 1$), every unit vector $v \in \mathbb{C}^3 \otimes \mathbb{C}^3$ yields a
   Hermitian dual operator $W_*(v) = (\mathrm{id}_3 \otimes \Phi_{c,b})(|v\rangle\langle v|)$ with
   $\operatorname{Tr} W_*(v) = 1$ and $\operatorname{Tr}(W_*(v)^2) \le 1/2$
   (`dual_witness_trace_and_frob_le`). Combining this with the known sharp two-qutrit APPT purity
   ceiling $\operatorname{Tr}(\rho^2) \le 17/121$ (AJR 2015, Eq. (12); proved from a single $3 \times 3$
   Hildebrand LMI via an explicit degree-3 polynomial identity in `TwoQutritPurity.lean`) gives
   $\operatorname{Tr}(\rho W_*(v)) \ge \frac{1}{9} - \sqrt{\frac{32}{1089}\cdot \frac{7}{18}} > 0$,
   and radial convex decomposition from the 3-Kraus completely positive map $\Phi_{0,0}$ with
   $\theta = b - \sqrt{bc} + c \in (0, 1]$ covers the entire positive region.

2. **Exact all-dimension characterization of absolutely PPT Werner states**
   (`wernerState_isAbsolutelyPPT_iff` in `WernerStatesAPPT.lean`):
   For every dimension $n \ge 2$ and every $\alpha \in \mathbb{R}$, the $n \otimes n$ Werner operator
   $\rho_n(\alpha) = (n^2 - n\alpha)^{-1}(I_{n^2} - \alpha S_n)$ satisfies
   $$\rho_n(\alpha) \in \mathrm{APPT}_{n,n} \iff -\frac{1}{n - 1} \le \alpha \le \frac{1}{n}.$$
   Arunachalam, Johnston, and Russo (2015, Section 6.1, Theorem 5 & p. 13) proved absolute
   separability (hence APPT) for $\alpha \in [-1/n, 1/n]$ and non-APPT outside $[-1/(n-1), 1/n]$,
   leaving $\alpha \in [-1/(n-1), -1/n)$ open analytically for general $n$ (verified numerically
   only up to $n \le 140$; cf. Tran, `arXiv:2611.01492`, Nov 2026, Theorem C covering
   $\alpha \ge -1/n$).
   *Proof mechanism*: Every global unitary orbit element of the antisymmetric projection
   $P_{\mathrm{anti}} = \frac{1}{2}(I - S_n)$ is an effect $0 \preceq P \preceq I_{n^2}$ of trace
   $n(n - 1)/2$. Expanding $\langle \eta, P^{\Gamma_B} \eta \rangle$ in the Schmidt/Bell-Hadamard
   basis reduces its extreme eigenvalues to two singular-value capacity bounds
   (`WernerSumOfSquares.lean`), proved for all $n \ge 2$ via the threshold multiplier
   $\mu = y_0 y_1$ and the 3-term sum-of-squares identity
   $2 y_0^2 + \sum_{i \ge 2}(y_i - y_0 - y_1)^2 + \frac{1}{2}\sum_{i,j \ge 2}(y_i - y_j)^2 \ge 0$,
   yielding $-\frac{n-1}{2} I \preceq P^{\Gamma_B} \preceq \frac{n}{2} I$ (`effect_partialTransposeB_bounds`
   in `WernerProjectionPT.lean`). Conversely, an explicit involution exchanging
   $\mathrm{Sym}^2(\mathbb{C}^{n-1})$ with $\Lambda^2(\mathbb{C}^n)$ inside Hildebrand's $n \times n$
   LMI (`HildebrandLMI.lean`) proves necessity of $\alpha \ge -1/(n - 1)$.

## Verification

```bash
lake build TruthMines.AbsolutePPTSeparability.Questions
python3 -E -B tools/verify_lean.py --compiled --require-compiled TruthMines/AbsolutePPTSeparability/*.lean
python3 -E -B -O tools/check_submission.py --diff upstream/main
```

All proofs are kernel-checked in Lean 4 with zero `sorry`, zero `native_decide`, and zero external
certificate scripts. Note that whether $\rho_n(\alpha)$ is *absolutely separable* on
$[-1/(n-1), -1/n)$ for $n \ge 3$, as well as the general conjecture $\mathrm{APPT}_{m,n} = \mathrm{ASEP}_{m,n}$,
remains open.
