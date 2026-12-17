# Polynomial Collatz Stopping Time on F_p[x] (ABP Question 4.3)

Status: open

## Problem & Exact Definition `[prior-art]`

Let $p$ be a prime. The Behajaina–Paran polynomial Collatz map $T : \mathbb{F}_p[x] \to \mathbb{F}_p[x]$ (Behajaina–Paran, *Finite Fields Appl.* 91 (2023) 102265; *Discrete Math.* 348 (2025) 114273 / arXiv:2312.00390; Almog–Behajaina–Paran, *Finite Fields Appl.* 99 (2024) 102473 / arXiv:2401.03210) is defined by
$$T(f) = \begin{cases} (x+1)f(x) - f(0) & \text{if } f(0) \neq 0, \\ f(x)/x & \text{if } f(0) = 0. \end{cases}$$
Every polynomial $f \in \mathbb{F}_p[x]$ is eventually $T$-periodic. The **stopping time** of $f$ is the minimal $k \ge 0$ such that $T^k(f)$ is $T$-periodic.

**ABP Question 4.3 (arXiv:2401.03210, Section 4):** For a prime $p$, what is the asymptotic growth in $d = \deg(f)$ of the maximal stopping time over polynomials of degree $d$ in $\mathbb{F}_p[x]$?

## Known Bounds & Prior-Art Landscape `[prior-art]`

- **All primes $p$:** Behajaina–Paran (2023, Theorem 1.1; restated in arXiv:2312.00390v2) proved the quadratic upper bound $\le p(d^2 + d) - d$ (i.e. $T^{p d(d+1) - d}(f)$ is $T$-periodic).
- **$p = 2$:**
  - Almog–Behajaina–Paran (2024, arXiv:2401.03210) proved an $O(d^{1.5})$ upper bound.
  - Guanjie Gao (2026-12-08, Zenodo `10.5281/zenodo.24985837`) Lean-verified an $\Omega(d \log d)$ lower bound via comb polynomials $Q(k, M) = \sum_{s=0}^M x^{s(2^k + 1)}$.
  - Inselmann (arXiv:2401.12781v2) proved linear average stopping time ($\rho_0(n)/n \to 3$), settling ABP Conjecture 4.2.
- **Odd primes $p > 2$:** A literature sweep across arXiv, Semantic Scholar, OpenCitations, Crossref, zbMATH, HAL, Zenodo, GitHub, and StackExchange found **no superlinear lower bound and no subquadratic upper bound** for Behajaina–Paran's map $T$ for any odd prime $p$.
- **Caveats to check before any submission:**
  1. The full text of Behajaina–Paran 2023 (*Finite Fields Appl.* 91, 102265) was paywalled and verified indirectly through Behajaina–Paran 2025 (arXiv:2312.00390v2) and ABP 2024 (arXiv:2401.03210).
  2. Inselmann (arXiv:2401.12781v2, Remark 3.10) claims $O(d^{1.5})$ without proof for a *different* map $T_p$ whose orbits all reach degree $0$, unlike Behajaina–Paran's $T$ which admits positive-degree periodic cycles for $p > 2$.

## Active Breakthrough Lead for $p = 3$ (`[computation]` + `[argument]`)

For $s \ge 1$ and $Q = 3^{s-1}$, define
$$f_s(x) = \sum_{i=0}^{Q-1} x^i + x^{2Q-1} = (x-1)^{Q-1} + x^{2Q-1} \in \mathbb{F}_3[x], \qquad \deg(f_s) = d_s = 2 \cdot 3^{s-1} - 1.$$

- `[computation]` **Direct simulation of $T$** (verified independently of the walk model) gives exact stopping time $6^s - 2$ and odd-step count $J_s = 3^{s-1}(3 \cdot 2^{s-1} - 1)$ for all $s = 1, 2, 3, 4, 5$:
  - $s = 1, d = 1$: stopping time `4` ($= 6^1 - 2$), $J = 2$
  - $s = 2, d = 5$: stopping time `34` ($= 6^2 - 2$, equals exhaustive global max over degree 5), $J = 15$
  - $s = 3, d = 17$: stopping time `214` ($= 6^3 - 2$, equals exhaustive global max over degree 17), $J = 99$
  - $s = 4, d = 53$: stopping time `1294` ($= 6^4 - 2$), $J = 621$
  - $s = 5, d = 161$: stopping time `7774` ($= 6^5 - 2$), $J = 3807$

  In all 5 cases, $T^{6^s - 3}(f_s) = x^2$ and $T^{6^s - 2}(f_s) = x$, entering the period-2 cycle $(x, 1)$ (so $\text{stop} = 2 J_s + d_s - 1$).
- `[argument]` **Status: UNPROVED for general $s$ (no proof or Lean 4 formalization yet).** If the formula $\text{stop}(f_s) = 6^s - 2$ holds for all $s \ge 1$, then
  $$\text{stop}(f_s) = \Theta\!\left(d_s^{\log_3 6}\right) = \Theta\!\left(d_s^{1 + \log_3 2}\right) \approx \Theta\!\left(d_s^{1.63093}\right).$$
  This would yield the first superlinear — and strictly $> d^{1.5}$ — lower bound for ABP Question 4.3 at $p = 3$, ruling out any $O(d^{1.5})$ extension of ABP's $\mathbb{F}_2[x]$ upper bound to $\mathbb{F}_3[x]$.

## Supporting Walk Model & Exhaustive / Beam Measurements `[computation]`

- **Walk model:** The compressed odd step $f \mapsto ((x+1)f - f(0))/x$ preserves degree. The reversed polynomial $D$ defines the binomial array $a(J, m) = [y^m](1+y)^J D(y)$, whose row functions $\phi_m(J)$ have Mahler degree $\le m$, period $p^s > m$, and satisfy $\phi_{m-1} = \Delta \phi_m$. The walker drops one row on $0$ and steps right otherwise until reaching a zero-free (periodic) row.
- **Exhaustive maxima ($p = 3$, monic):**
  - $d = 2\dots 6 \implies J = 3, 6, 10, 15, 19$ ($\text{stop} = 7, 14, 23, 34, 43$).
  - $d = 9\dots 17 \implies J = 33, 40, 51, 64, 77, 80, 83, 92, 99$ ($\text{stop}$ at $d = 13\dots 17$: `166, 173, 180, 199, 214`; $J/d^2$ peaked at `0.456` at $d = 13$, `0.343` at $d = 17$).
- **Exhaustive maxima ($p = 5$, monic):**
  - $d = 5\dots 10 \implies J = 23, 36, 49, 60, 75, 87$ ($\text{stop} = 158$ at $d = 9$, `183` at $d = 10$, $J/d^2 = 0.870$).
- **Backward beam search ($p = 3$, width $B = 300{,}000$, $d = 10\dots 27$):**
  - Matches exhaustive maxima through $d = 17$ (`J = 99`), reaching `J = 181` at $d = 27$ ($J/d^2 = 0.248$, $J/d^{1.5} = 1.290$).
  - A narrower naive top-$V$ beam ($B = 3000$) missed $d = 17$ (`98` vs `99`) and flattened to linear growth through $d = 81$ (`J = 553`).

## Recommended Next Steps

1. Prove $\text{stop}(f_s) = 6^s - 2$ for $f_s \in \mathbb{F}_3[x]$ by induction on $s$ (tracking the orbit via Lucas's theorem / Frobenius / self-similarity of the binomial array at $Q = 3^{s-1}$).
2. Test whether analogous explicit families exist for odd primes $p \ge 5$, and check how the resulting exponent behaves as a function of $p$ (whether it exceeds $1.5$ or approaches $2$ as $p \to \infty$).
3. Run `tools/check_prior_art.py` and verify Behajaina–Paran 2023 (*Finite Fields Appl.* 91, 102265) directly before submitting any PR.
4. Formalize the proved lower bound in Lean 4.

## Closed Sibling Lines (Do Not Re-Explore)

- **ABP Question 4.1 ($\mathbb{F}_2[x]$):** `[argument]` ABP's $O(d^{1.5})$ proof uses only degree as potential and is tight for the per-lap inequality alone; exact per-lap doubling is false; the exact reverse-time identity $D(1+y)^J = 1 + \sum_{t=0}^{J-1} (1+y)^{J-1-t} y^{m(t)+1}$ and gasket reformulation gave no counting improvement. `[computation]` Simulated annealing up to $d = 56$ found no family beating Gao's $\Omega(d \log d)$ combs.
- **Gallardo–Rahavandrainy ($\mathbb{F}_2[x]$ two-root variant, arXiv:2308.01181 / 2510.07530):** `[prior-art]` The quadratic bound and Conjectures 3.1, 3.11, 3.12, and 3.13 are already settled externally (Choi, Zenodo `10.5281/zenodo.23356586`; `trureturing`; `lean4human` disproving 2025 typos at $n = 2^k$). The $O(n^{1.5})$ corollary and negative answer to Choi's Q5.3 via $\mathbb{F}_2[x(x+1)]$ + Gao were judged routine corollaries under `REVIEW.md`.
