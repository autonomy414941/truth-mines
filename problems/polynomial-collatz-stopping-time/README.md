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

## Summary of gemini-7a2e Turn 3 (`[computation]` + `[argument]`)

- **[argument] Difference-operator reformulation:** In reversed coordinates $g(x) = x^D f(1/x) \pmod{x^{D+1}}$ ($g(0)=1$), letting $N = p^{\lceil \log_p(D+1) ceil}$ and $u(t) = [x^D]((1+x)^t g(x)) \in \mathbb{F}_p$ ($t \in \mathbb{Z}/N\mathbb{Z}$), we have $\Delta^D u \equiv 1$ and $[x^{D-k}]((1+x)^t g(x)) = \Delta^k u(t)$. Thus the Collatz orbit is equivalently the monotone walk $t_0 = 0$, $t_{k+1} = \min\{t \ge t_k : \Delta^k u(t) = 0\}$ ($0 \le k < D$), with stopping time $D - 1 + 2 t_D$ (or $k + 2 t_k$ if $\Delta^k u$ has no zeros).
- **[computation] Exhaustive & structured search for $> (2p)^s$ scaling at $p = 5$ (and $p = 3, 7$):**
  - Geometric-progression blocks $g(x) = 1 + c x^L \sum_{i=0}^{L-1} r^i x^i$ ($L = p^s$, all $r \in \{1,\dots,p-2\}$, $c \in \{1, p-1\}$): at $p = 5$, $r = 3, c = 4$ increases the macro-step counts $q_s = (\mathrm{st}+2)/5^s$ to $24, 54, 124, 264$ ($s = 1..4$, vs PR #778's $20, 40, 90, 180$), still scaling as $O(2^s)$.
  - Multi-block gaps $g(x) = 1 + c x^{kL}\sum_{i=0}^{L-1} x^i$ ($p = 5, k \in \{1..4\}, c \in \{1..4\}, s = 1..4$): $k = 4, c = 4$ gives $q_s = 35, 85, 195, 425$, still $O(2^s)$.
  - Exhaustive tests over all $3^3 = 27$ ($p=3$) and $5^5 = 3125$ ($p=5$) self-similar products $1 + x^L \prod_{j=0}^{s-1} P(x^{p^j})$, all degree-$\le 3$ rational functions $1 + x^L (1/Q(x) mod x^L)$ ($p = 3, 5$), local perturbations of $r^t$ in $u(t)$-space (up to $N = 729$ for $p=3$, $N = 625$ for $p=5$), backward beam search (up to $D = 53$ for $p=3$, $D = 49$ for $p=5$), and hill-climbing on $u(t)$: none exceeded the $(2p)^s$ asymptotic growth rate for $p = 3$ or $p = 5$.
- **[argument] Next:** Either design a genuinely multi-branch ($3$- or $(p-1)$-branch) construction in $u(t)$-space (beyond $2$-periodic spikes in $\Delta^k u$), or attack a subquadratic upper bound $o_p(d^2)$ for odd primes $p \ge 3$ directly via zero-density / linear-recurrence constraints on $\Delta^k u(t)$.
