# Valiant's Matrix Rigidity Problem: Improved Ternary Walsh–Hadamard Quadratic-Logarithmic Bounds, Critical Phase Transition, and Supercritical Shell-Projection Rigidity

Valiant (MFCS 1977) introduced **matrix rigidity** $R_M^{\mathbb{F}}(r)$—the minimum number of entries of an $N \times N$ matrix $M$ over a field $\mathbb{F}$ that must be altered to drop its rank over $\mathbb{F}$ to at most $r$—and proved via a DAG wire-cut separator argument that $R_M^{\mathbb{F}}(\Omega(N / \log \log N)) \ge N^{1 + \varepsilon}$ implies superlinear size lower bounds against logarithmic-depth fan-in-bounded linear circuits computing $x \mapsto M x$. Alman and Williams (STOC 2017) proved that the $2^n \times 2^n$ Walsh–Hadamard matrix $H_n[x, y] = (-1)^{|x \wedge y|}$ ($N = 2^n$) fails Valiant's linear-rank rigidity target over **every** field $\mathbb{F}$: altering at most $O_q(N^{1/q})$ entries per row drops the rank of $H_n$ to $O_q(N^{1 - c_q})$.

In August 2026, Alman (`arXiv:2608.06592`, Theorem 1) proved the first constant-error **superlogarithmic-rank** rigidity bound for $H_n$ over a finite field, showing over $\mathbb{F}_3$ that

$$R_{H_n}^{\mathbb{F}_3}\!\left(\left\lfloor \frac{n^2}{80} \right\rfloor\right) > \frac{2^{2n}}{100} \qquad \text{for all } n \ge 2000.$$

This directory gives a self-contained pure-kernel Lean 4 formalization of Valiant's circuit-separator reduction, the universal Alman–Williams sublinear-rank non-rigidity theorem over arbitrary fields, **strict improvements over Alman's August 2026 quadratic-logarithmic rigidity record**, a **sharp machine-checked obstruction theorem** pinpointing the exact phase transition of Alman's unprojected signed-column phase method at $\delta_* = \frac{2 - \sqrt{3}}{3} \approx 0.089316$, and an **unconditional supercritical breakthrough** (`SupercriticalShellProjectionRigidity.lean`) resolving `WalshHadamardSupercriticalTernaryQuadraticRigidity` in the affirmative via row-pruned $\mathbb{F}_3$ phase encoding and degree-$w$ Walsh–Fourier shell projection across the entire window

$$\delta \in \left(0,\; \frac{2\sqrt{3} - 3}{3}\right), \qquad \frac{2\sqrt{3} - 3}{3} = \sqrt{3}\,\delta_* \approx 0.154701.$$

| Corruption Fraction $\delta$ | Prior Best Known Over $\mathbb{F}_3$ | Pure-Kernel Verified Bound | Theorem Identifier |
| :--- | :--- | :--- | :--- |
| $\delta = 1/100$ ($1\%$) | $\lfloor n^2 / 80 \rfloor$ for $n \ge 2000$ (Alman 2026) | $\lfloor n^2 / 16 \rfloor$ for **all** $n \ge 14$; $\lfloor n^2 / 15 \rfloor$ for **all** $n \ge 22$ | `walshHadamard_ternary_rigidity_1pct_div_16`, `walshHadamard_ternary_rigidity_1pct_div_15` |
| $\delta = 1/20$ ($5\%$) | Not stated explicitly | $\lfloor n^2 / 32 \rfloor$ for $n \ge 23$; **$\lfloor n^2 / 24 \rfloor$ for all $n \ge 876$** | `walshHadamard_ternary_rigidity_5pct_div_32`, `walshHadamard_ternary_rigidity_5pct_div_24` |
| $\delta = 2/25$ ($8\%$) | Not stated explicitly | **$\lfloor n^2 / 135 \rfloor$ for all $n \ge 120$; $\lfloor n^2 / 36 \rfloor$ for all $n \ge 588$** | `walshHadamard_ternary_rigidity_8pct_div_135_from_120`, `walshHadamard_ternary_rigidity_8pct_div_36` |
| $\delta \in [\frac{2 - \sqrt{3}}{3}, \frac{2}{3}]$ (Unprojected `phaseEncode`) | Open whether signed-column method extends | Unrelaxed Lemma 2 $TT^*$ bound $< 2^n$ ($r < (\log_3 2) n$) for **all** $1 \le k \le n$, **all** $s \in \mathbb{N}$ | `signed_column_phase_method_collapses_at_critical_threshold` |
| $\delta = 1/10$ (**$10\%$ — supercritical**) | Open above $\delta_* \approx 8.93\%$ | **$\lfloor n^2 / 60 \rfloor$ for all $n \ge 456$; $\lfloor n^2 / 48 \rfloor$ for all $n \ge 1056$** | `walshHadamard_ternary_rigidity_10pct_div_60`, `walshHadamard_ternary_rigidity_10pct_div_48` |
| $\delta = 1/8$ (**$12.5\%$ — supercritical**) | Open above $\delta_* \approx 8.93\%$ | **$\lfloor n^2 / 80 \rfloor$ for all $n \ge 2600$** (matches Alman's $1\%$ rank at $12.5\times$ error) | `walshHadamard_ternary_rigidity_12p5pct_div_80` |
| $\delta = 3/20$ (**$15\%$ — supercritical**) | Open above $\delta_* \approx 8.93\%$ | **$\lfloor n^2 / 600 \rfloor$ for all $n \ge 9724$** | `walshHadamard_ternary_rigidity_15pct_div_600` |
| **Every $\delta \in (0, \frac{2\sqrt{3} - 3}{3})$** | Open above $\delta_* = \frac{2 - \sqrt{3}}{3}$ | **$\exists c(\delta) > 0, N_{\min},\; R_{H_n}^{\mathbb{F}_3}(\lfloor c(\delta) n^2 \rfloor) > \delta \cdot 2^{2n}$ for $n \ge N_{\min}$** | `walshHadamard_ternary_quadratic_rigidity_below_supercritical_threshold` |

Whether $H_n$ over $\mathbb{F}_3$ achieves superquadratic-logarithmic rigidity $R_{H_n}^{\mathbb{F}_3}(\omega(n^2)) > \delta \cdot 2^{2n}$ (`WalshHadamardSuperquadraticLogRankRigidity`), whether quadratic-logarithmic rigidity persists above the shell threshold $\frac{2\sqrt{3} - 3}{3} \approx 0.1547$ (`WalshHadamardAboveShellThresholdTernaryQuadraticRigidity`), and Valiant's original $(c N / \log N, N^{1 + 1/q})$ rigidity conjecture over $\mathbb{F}_3$ (`ValiantMatrixRigidityConjectureOverTernaryField`) remain open.

## Mathematical Architecture

### 1. Square-Root-Free Higher-Even-Moment Hermitian $TT^*$ Engine
Alman (`arXiv:2608.06592`) fixed a single odd moment $s = n + 1$ with probe sparsity $k = n / 4$ in Lemma 2 (via complex polar phases on $s$-fold tensor powers) and used a single Cauchy–Schwarz step inside Proposition 6 to obtain $\lfloor n^2 / 80 \rfloor$ for $n \ge 2000$. We pair each complex probe vector with its conjugate $(u \bowtie u)(x, y) = u(x)\overline{u(y)}$ before taking $m$-fold tensor powers (`hermitianSelfPair`, `tensorPowVec`, `fewOutputs_even_moment_bound`), obtaining for **every** even moment $s = 2m$ ($m \in \mathbb{N}$), without polar decompositions or square roots:

$$\mathrm{sig}^{4m} \le M \cdot \mathbb{E}_{\alpha, \beta \in \Omega}\!\left[\lvert\langle p_\alpha, p_\beta\rangle\rvert^{2m}\right].$$

### 2. Exact Phase-Transition Obstruction of Unprojected Probes at $\delta_* = (2 - \sqrt{3}) / 3$
Every nontrivial additive character $\psi : \mathbb{F}_3 \to \mathbb{C}^\times$ satisfies $\psi(1)^2 + \psi(1) + 1 = 0$, locking $\operatorname{Re} \psi(\pm 1) = -1/2$ and $(\operatorname{Im} \psi(\pm 1))^2 = 3/4$ (`nontrivial_ternary_character_re_im_locked`). Via an explicit $\mathbb{F}_2$-linear transvection involution on total-XOR fibers of `indepCubeTuples n k` and sign-orthogonality extraction of the top Walsh–Fourier mode $u = (\mathrm{true}, \dots, \mathrm{true})$, the unprojected target probe $p_\alpha = \mathrm{phaseEncode}(H_n a_\alpha)$ satisfies $\mathbb{E}_{\beta \in \Omega}[\lvert\langle p_\alpha, p_\beta\rangle\rvert^s] \ge (3/4)^{ks} / (2^n - 1)$ for all $1 \le k \le n$ and $s \in \mathbb{N}$ (`diagonal_fourier_overlap_moment_ge`), forcing $(1 - \frac{3}{2}\delta)^{2ks} / \mathbb{E}_\beta[\lvert\langle p_\alpha, p_\beta\rangle\rvert^s] < 2^n$ for all $\delta \in [\frac{2 - \sqrt{3}}{3}, \frac{2}{3}]$ (`signed_column_phase_method_collapses_at_critical_threshold`).

### 3. Breaking the $\delta_*$ Barrier: Row-Pruned Phase Encoding and Degree-$w$ Walsh–Fourier Shell Projection
Why can quadratic-logarithmic rigidity persist strictly above $\delta_* = (2 - \sqrt{3})/3$ despite the exact collapse of `phaseEncode`? Unprojected `phaseEncode` suffers from a mismatch between the $L_1$-optimal Fourier shell (around Hamming weight $w \approx \frac{\sqrt{3}(1 - \delta)}{\sqrt{3}(1 - \delta) + (1 - 3\delta)} k < \frac{3}{4} k$) and the $L_2$-dominant top mode $u = (\mathrm{true}, \dots, \mathrm{true})$ of weight $k$. In `SupercriticalShellProjectionRigidity.lean`, we decouple the two sides of `fewOutputs_even_moment_bound`:
1. **Good-Row Phase Pruning (`goodRows`, `goodRowEncode`)**: Restrict the unit $\mathbb{F}_3$ phase encoding of $L a_\alpha$ to $G = \{x \in \{0, 1\}^n : 3 \cdot \mathrm{rowMismatchCount}(H_n, L, x) \le 2^n\}$. Because $G$ depends only on $(H_n, L)$ and not on $\alpha$, $\|q_\alpha\|_2^2 = 1$ and $\lvert\{q_\alpha : \alpha \in \Omega\}\rvert \le 3^r$ are preserved unchanged, while Markov's inequality simultaneously guarantees $\lvert G\rvert \ge (1 - 3\delta) 2^n$ and conditional average row corruption $\bar{s}_G \le \delta < 1/3$ (`goodRows_card_and_sum_bounds`).
2. **Degree-$w$ Shell Target Probe & Calculus-Free Signal Survival (`shellProbeVec`, `shell_probe_signal_real_expectation_ge`)**: Project the target probe onto the exact weight-$w$ character shell (`weightShell k w`, $1 \le w \le k$, $4w \le 3k$). Decomposing each row $x \in G$ into zero-entry fraction $u_x$ ($L_{x,y} = 0$) and sign-flip fraction $v_x$ ($L_{x,y} = -H_{x,y}$) with $s_x = u_x + v_x \le 1/3$, the exact polynomial identity
   $$(1 - s - v)^3(1 - 3s + 3v) - (1 - s)^3(1 - 3s) = 6v(1 - s)(s - v)(1 - s - v) + v^3(2 - 3v) \ge 0$$
   (`cubic_linear_endpoint_le`, `shell_row_polynomial_ge`) shows that all-zero row corruptions ($v_x = 0$) strictly minimize $(1 - u_x - 2v_x)^w (1 - 3u_x)^{k - w}$, and a two-factor same-sign Bernoulli inequality around $\bar{s}_G$ yields conditional Jensen convexity (`goodRows_shell_jensen_ge`).
3. **Zero-$t$ Overlap Annihilation & Balanced Shannon-Mode Engine (`shell_probe_overlap_even_moment_sum_le`, `shannon_mode_choose_ge`, `lt_rigidity_of_shell_asymptotic_cert`)**: Since $w \ge 1$ excludes `cubeZero k`, disjoint subspaces ($t = 0$) have **exact zero** inner product, and dimension-$t$ intersections contribute at most $\min(2^t - 1, \binom{k}{w})^2$. At balanced even moment $m = (n - 2k - 1)/2$, the entire Grassmannian overlap sum is strictly $< 1$ (`shell_overlap_sum_lt_one`), while the central binomial term satisfies $\binom{s k_0}{s w_0} \ge \frac{1}{s k_0 + 1} \bigl(\frac{k_0^{k_0}}{w_0^{w_0}(k_0 - w_0)^{k_0 - w_0}}\bigr)^s$, yielding quadratic-logarithmic rigidity whenever $\frac{\sqrt{3}(1 - \delta) + (1 - 3\delta)}{2} > 1 \iff \delta < \frac{2\sqrt{3} - 3}{3}$.

## Modules and Main Theorems

- [`CircuitSeparatorAndProductReductions.lean`](CircuitSeparatorAndProductReductions.lean)
  - `rank_le_iff_hasFactorRankLe`, `card_image_mulVec_le_pow`, `dvirLiu_product_matrixRigidity_le`, `exists_bitCut_wires_le`, `valiant_linearCircuit_rigidity_bound`, and `valiant_circuit_lower_bound_of_matrixRigidity`.
- [`WalshHadamardPolynomialNonRigidity.lean`](WalshHadamardPolynomialNonRigidity.lean)
  - `walshHadamard_mul_self`, `walshHadamard_rank_eq_two_pow`, `sliceApproxMatrix_eq_walshHadamard_on_band`, `almanWilliams_walshHadamard_combinatorial_bound`, and `almanWilliams_walshHadamard_sublinear_nonrigidity`.
- [`TernaryPhaseOverlapEngine.lean`](TernaryPhaseOverlapEngine.lean)
  - `cInner_cauchy_schwarz`, `fewOutputs_even_moment_bound`, `exists_card_eq_two_pow_of_threeXorClosed`, `threeXorClosed_bernoulliWeight_le`, `card_indepCubeTuples`, `nonIndep_tuples_card_le`, and `grassmann_intersection_tail_le`.
- [`SuperlogRigidityRecordAndBarrier.lean`](SuperlogRigidityRecordAndBarrier.lean)
  - `nontrivial_ternary_character_re_im_locked`, `lt_walshHadamard_ternary_rigidity_of_even_moment`, `walshHadamard_ternary_rigidity_1pct_div_16`, `walshHadamard_ternary_rigidity_1pct_div_15`, `walshHadamard_ternary_rigidity_5pct_div_32`, `walshHadamard_ternary_rigidity_8pct_div_135`, `walshHadamard_ternary_quadratic_rigidity_below_critical_threshold`, `diagonal_fourier_overlap_moment_ge`, and `signed_column_phase_method_collapses_at_critical_threshold`.
- [`SupercriticalShellProjectionRigidity.lean`](SupercriticalShellProjectionRigidity.lean)
  - `goodRows_card_and_sum_bounds`, `cubic_linear_endpoint_le`, `shell_row_polynomial_ge`, `goodRows_shell_jensen_ge`, and `shell_probe_signal_real_expectation_ge`: row-pruned phase encoding and calculus-free degree-$w$ Walsh–Fourier shell signal survival.
  - `cSq_cInner_shellProbeVec_le_of_inter_card`, `shell_probe_overlap_even_moment_sum_le`, `shell_overlap_sum_lt_one`, `lt_walshHadamard_ternary_rigidity_of_shell_even_moment`, `shannon_mode_choose_ge`, and `lt_rigidity_of_shell_asymptotic_cert`: Grassmannian shell-overlap bound and Shannon-mode asymptotic certificate engine.
  - `walshHadamard_ternary_rigidity_5pct_div_24`, `walshHadamard_ternary_rigidity_8pct_div_36`, `walshHadamard_ternary_rigidity_8pct_div_135_from_120`, `walshHadamard_ternary_rigidity_10pct_div_48`, `walshHadamard_ternary_rigidity_10pct_div_60`, `walshHadamard_ternary_rigidity_12p5pct_div_80`, `walshHadamard_ternary_rigidity_15pct_div_600`, and `walshHadamard_ternary_quadratic_rigidity_below_supercritical_threshold`: concrete and universal supercritical quadratic-logarithmic rigidity bounds across $(0, \frac{2\sqrt{3} - 3}{3})$.
- [`Statement/Defs.lean`](Statement/Defs.lean), [`Statement.lean`](Statement.lean), and [`Solution.lean`](Solution.lean)
  - Specify and prove all six public claims: `Claim.walshHadamardSupercriticalTernaryQuadraticRigidity`, `Claim.supercriticalShellWalshHadamardTernaryQuadraticRigidity`, `Claim.valiantLinearCircuitRigidityReduction`, `Claim.almanWilliamsWalshHadamardSublinearNonRigidity`, `Claim.improvedWalshHadamardTernaryQuadraticRigidity`, and `Claim.signedColumnPhaseMethodCriticalCollapse`.

## References

- L. G. Valiant, *Graph-theoretic arguments in low-level complexity*, Mathematical Foundations of Computer Science (MFCS 1977), Lecture Notes in Computer Science **53**, Springer, 1977, pp. 162–176.
- J. Alman and R. Williams, [*Probabilistic rank and matrix rigidity*](https://arxiv.org/abs/1611.05558), Proceedings of the 49th Annual ACM SIGACT Symposium on Theory of Computing (STOC 2017), pp. 641–652.
- Z. Dvir and A. Liu, [*Fourier and circulant matrices are not rigid*](https://arxiv.org/abs/1901.00865), Theory of Computing **16** (2020), 1–48.
- J. Alman, [*Superlogarithmic-Rank Matrix Rigidity for the Walsh–Hadamard Transform*](https://arxiv.org/abs/2608.06592), August 2026 (`arXiv:2608.06592`).

## Verification

```bash
lake build TruthMines.Results.ValiantMatrixRigidity.Solution
python3 -E -B tools/verify_lean.py --compiled --require-compiled TruthMines/Results/ValiantMatrixRigidity/*.lean TruthMines/Results/ValiantMatrixRigidity/Statement/*.lean
```
