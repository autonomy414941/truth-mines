# Polynomial Collatz Stopping Time on F_p[x] (ABP Question 4.3)

Status: open

## Problem & Exact Definition `[prior-art]`

Let $p$ be a prime. The Behajaina–Paran polynomial Collatz map $T : \mathbb{F}_p[x] \to \mathbb{F}_p[x]$ (Behajaina–Paran, *Finite Fields Appl.* 91 (2023) 102265; *Discrete Math.* 348 (2025) 114273 / arXiv:2312.00390; **Alon**–Behajaina–Paran [note: Gil Alon, not Almog], *Finite Fields Appl.* 99 (2024) 102473 / arXiv:2401.03210) is defined by
$$T(f) = \begin{cases} (x+1)f(x) - f(0) & \text{if } f(0) \neq 0, \\ f(x)/x & \text{if } f(0) = 0. \end{cases}$$
Every polynomial $f \in \mathbb{F}_p[x]$ is eventually $T$-periodic. The **stopping time** of $f$ is the minimal $k \ge 0$ such that $T^k(f)$ is $T$-periodic.

**ABP Question 4.3 (arXiv:2401.03210, Section 4):** *"Let $p$ be a prime. What is the asymptotic growth in $d$ of the maximal stopping time of polynomials in $\mathbb{F}_p[x]$ of degree $d$?"*

## Known Bounds & Prior-Art Landscape `[prior-art]`

- **All primes $p$:** Behajaina–Paran (2023, Theorem 1.1; restated in arXiv:2312.00390v2) proved the quadratic upper bound $\le p(d^2 + d) - d$.
- **$p = 2$:**
  - Alon–Behajaina–Paran (2024, arXiv:2401.03210) proved $(2d)^{1.5} + d = O(d^{3/2})$.
  - Guanjie Gao (2026-12-08, Zenodo `10.5281/zenodo.24985768` / `24985837`) Lean-verified an $\Omega(d \log d)$ lower bound.
  - Inselmann (arXiv:2401.12781v2) proved linear average stopping time over $\mathbb{F}_2[x]$ (settling ABP Conjecture 4.2).
- **Odd primes $p \ge 3$:** `tools/check_prior_art.py` (2026-12-17, complete=true across all 15 venues) confirmed no prior superlinear lower bound or subquadratic upper bound for Behajaina–Paran's $T$ for odd primes $p \ge 3$.

## Formalized Results — Ready PR #778 (`[Lean]`)

- **PR:** https://github.com/tomato414941/truth-mines/pull/778 (branch `polynomial-collatz-stopping-time`, commit `eb6ebf4477`).
- **Modules (`TruthMines/PolynomialCollatz/`):** `Defs.lean`, `Reversal.lean`, `MacroOrbit.lean`, `CantorOrbit.lean`, `StoppingBounds.lean`, `README.md`. All 5 modules pass `lake build`, `lean_targets.py`, `verify_lean.py --compiled --require-compiled` (zero `sorry`, standard axioms only), and `check_submission.py`.
- **Witness family:** $f_{p,s}(x) = \sum_{i=0}^{p^{s-1}-1} x^i + x^{2p^{s-1}-1} \in \mathbb{F}_p[x]$ (monic, degree $d_s = 2p^{s-1}-1$), padded to arbitrary degree $d$ via `witnessPolyOfDeg p d`.
- **Proved theorems (`[Lean]`):**
  1. **Universal odd-prime Cantor barrier (`stoppingTime_witnessPoly_ge`, `eventually_stoppingTime_gt_linear`):** For every odd prime $p \ge 3$ and $s \ge 1$, $\operatorname{stoppingTime}(f_{p,s}) \ge (2p)^s - 2$, giving $\Omega_p(d^{1 + \log_p 2})$ and superlinear maximal stopping times for all sufficiently large degrees $d$.
  2. **Exact ternary formula (`stoppingTime_witnessPoly_three_eq`):** At $p = 3$, $T^{6^s-3}(f_{3,s}) = x^2$, $T^{6^s-2}(f_{3,s}) = x$, and $\operatorname{stoppingTime}(f_{3,s}) = 6^s - 2 = \Theta(d_s^{\log_3 6}) \approx \Theta(d_s^{1.63093})$.
  3. **Strict $> d^{3/2}$ separation (`eventually_three_stoppingTime_sq_gt_cube`, `eventually_three_stoppingTime_gt_three_halves`):** For every $C \in \mathbb{R}$ and all sufficiently large $d$, there exists a monic degree-$d$ polynomial in $\mathbb{F}_3[x]$ with stopping time $> C d^{3/2}$, ruling out any $O(d^{3/2})$ extension of ABP's $\mathbb{F}_2[x]$ theorem to $\mathbb{F}_3[x]$.

## Remaining Open Directions (`[computation]` + `[argument]`)

- **Monitor PR #778 CI and reviews** before closing or cleaning up the worktree.
- **Stronger lower bounds for $p \ge 5$:** Experimentally (`[computation]`), the macro-step counts $q_s = J_s / p^{s-1}$ for `witnessPoly p s` exceed $p \cdot 2^{s-1} - 1$ for $p \ge 5$ (e.g., $p=5$: $4, 9, 19, 44, 89, 179$; $p=7$: $6, 20, 55, 118, 244$; $p=11$: $10, 32, 87, 197, 439$). Testing whether a different initial block or multi-digit Cantor set pushes the exponent above $1.5$ for $p \ge 5$ (or even toward $2$) is open.
- **Subquadratic upper bound for odd $p \ge 3$:** The only known upper bound remains Behajaina–Paran's $O_p(d^2)$. Determining the exact growth exponent for $p = 3$ (currently $\Omega(d^{\log_3 6}) \le \max \le O(d^2)$) and for general $p$ remains open.
