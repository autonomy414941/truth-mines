# Turán's Pure Power-Sum Constants (`R_n ≥ 101 / 200` and `C_42 ≥ 101 / 200`)

This package formalizes in Lean 4 (`0 sorry`, `0 native_decide`, pure `decide +kernel`) an unconditional uniform lower bound on **Turán's pure power-sum minimax constant** `R_n` and **asymptotic pure power-sum constant** `C_42` (Turán's First Main Problem, 1953/1984; **Erdős Problem #519**; Terence Tao's Optimization Problems Constant `42a`):

$$R_n := \inf_{\max_{0 \le i < n} |z_i| = 1} \max_{1 \le k \le n} \left|\sum_{i=0}^{n-1} z_i^k\right| \ge \frac{101}{200} = 0.505 \quad (\forall n \ge 1),$$

$$C_{42} := \limsup_{n \to \infty} R_n \ge \frac{101}{200} = 0.505.$$

## Context and Record Comparison

For complex numbers $z_0, \dots, z_{n-1} \in \mathbb{C}$ normalized by $\max_i |z_i| = 1$, Turán asked for the sharp lower bound $R_n$ on $\max_{1 \le k \le n} |\sum_{i=0}^{n-1} z_i^k|$ and its asymptotic limit superior $C_{42} = \limsup_{n \to \infty} R_n$.

| Bound on $C_{42}$ | Decimal | Excess $q - 1/2$ above Biró's $1/2$ | Reference |
| :--- | :--- | :--- | :--- |
| $1 / 6$ | $0.16667$ | — | Atkinson (1961) |
| $\pi / 8$ | $0.39270$ | — | Atkinson (1969) |
| $1 / 2$ | $0.50000$ | $0$ | Biró (1994) |
| $1/2 + \varepsilon$ | $> 0.50000$ | $> 0$ (non-explicit / $2^{-4096}$) | Biró (2000), Pinner (2026) |
| $501 / 1000$ | $0.50100$ | $0.00100$ | `C42rev26` (2026) |
| $401 / 800$ | $0.50125$ | $0.00125$ | Feng (2026) |
| $251 / 500$ | $0.50200$ | $0.00200$ | Eriksson (2026) |
| $12583 / 25000$ | $0.50332$ | $0.00332$ | Du (2026) |
| **$101 / 200$** | **$0.50500$** | **$0.00500$ ($+50.6\%$ excess)** | **This formalization (`turanC42_ge_101_200`)** |

Currently the smallest known asymptotic candidate construction yields $C_{42} \le 3431803719 / 5000000000 \approx 0.6863607438$.

## Main Formalized Statements

In `TruthMines/Results/TuranPowerSum/Statement.lean`, `TruthMines/Results/TuranPowerSum/Solution.lean`, `TruthMines/Results/TuranPowerSum/Definitions.lean`, and `TruthMines/Results/TuranPowerSum/MainTheorem.lean` (open threshold in `Questions.lean`):

* `maxPowerSum_gt_101_200`: for every $n \ge 1$ and $z : \mathrm{Fin}\,n \to \mathbb{C}$ with $z_0 = 1$,
  `(101 / 200 : ℝ) < maxPowerSum hn z`.
* `maxPowerSum_gt_101_200_of_maxCoordNorm`: for every $n \ge 1$ and $z : \mathrm{Fin}\,n \to \mathbb{C}$ with $\max_i \|z_i\| = 1$,
  `(101 / 200 : ℝ) < maxPowerSum hn z`.
* `turanR_ge_101_200`: for every $n \ge 1$, `(101 / 200 : ℝ) ≤ turanR n hn` (paired with `turanR_le_one : turanR n hn ≤ 1`).
* `turanC42_ge_101_200`: `(101 / 200 : ℝ) ≤ turanC42` (paired with `turanC42_le_one : turanC42 ≤ 1`).

## Proof Architecture

1. **Normalization and Biró–Newton Recurrences (`Definitions.lean`, `NewtonIdentities.lean`)**:
   Dividing by a coordinate of maximum modulus normalizes $z_0 = 1$. Factoring out $(1 - X)$ from $\prod_{i=0}^{n-1}(1 - z_i X)$ defines the quotient coefficients $b_j = e_j(z_1, \dots, z_{n-1})$ ($b_n = 0$) and cumulative sums $C_j = \sum_{m=0}^j b_m$, satisfying both first-order and second-order Newton convolution identities against the pure power sums $s_\ell = \sum_i z_i^\ell$.
2. **First-Escape Extraction and Sublinear $1/k$ Growth (`EscapeAndGrowth.lean`)**:
   Assuming $\max_{1 \le \ell \le n} |s_\ell| \le q = 101/200$, there is a first escape index $2 \le k \le n - 1$ at threshold $r = 139/200$ where $\mathrm{Re}(b_k \overline{C_{k-1}}) < r |b_k| |C_{k-1}|$ while pre-escape steps stay aligned. Telescoping against the harmonic integrating factor $c_m = \prod_{j=1}^m (1 + 2/(3j))$ yields both linear and sublinear $O(t^{3/2})$ upper bounds on $1/k$ in normalized coordinates $(u, w, \rho, v) \in [0, 1]^4$.
3. **Multi-Band AM–GM Moment Envelopes and Discrete Chebyshev–Gronwall (`MomentsAndGronwall.lean`)**:
   Establishes 4-band and 3-band piecewise AM–GM bounds on the first and second radial moment deviations $L_1, L_2$, exact Pythagorean variance centering at $\gamma_M = m_1 / v_-$, two-step moment contraction on $m_2$, pre-escape coherence $\|U_j\| \ge (193/200) V_j$, and a finite-$k$ backward discrete Gronwall lower bound on $h = \|U_k\| / V_k$.
4. **Apollonius Circle Parameterization and Three-Disk Separation (`DiskSeparation.lean`)**:
   Parameterizes the escape residual $\delta$ over its Apollonius disk $(\zeta, u_{\mathrm{Re}}) \in [0, 1] \times [-1, 1]$, bounds the weighted power-sum mean $m_{\mathrm{Mean}}$ simultaneously inside three complex disks (`disk1s_bound`, `disk2_bound`, `disk1u_bound`), and proves an exact real-projection Cauchy–Schwarz separation inequality (`cs3_projection_le`) together with calculus-free unit-circle arc maximizers (`unit_arc_dot_le_*`).
5. **Pure-Kernel Fixed-Point Certificate Verification (`CertCore.lean`, `CertFast.lean`, `CertSoundness.lean`, `CertShard00.lean`..`CertShard15_*.lean`, `CertAssembly.lean`, `MainTheorem.lean`)**:
   Implements $2^{36}$-scaled integer interval arithmetic with self-certifying square roots, centered-$\mu_0$ complex interval cancellation, lazy tree caches, and 16 word-packed byte-stream shards (`400,031` inner leaves, `1.98 MB` total) checked entirely inside Lean's kernel via `decide +kernel`.

## Verification

* Lean build and kernel audit:
  ```bash
  lake build TruthMines.Results.TuranPowerSum.Solution TruthMines.Results.TuranPowerSum.Questions
  python3 -E -B tools/verify_lean.py --compiled --require-compiled TruthMines/Results/TuranPowerSum/*.lean
  ```
* Standalone zero-`assert` Python verifier (checks all rational threshold gates, independently replays all 16 certificate shards and 4 `v`-complement prunings using Python `math.isqrt`, and tests small-$n$ configurations):
  ```bash
  python3 -E -B -O experiments/turan-power-sum-lower-bound/verify_turan_c42.py
  ```
