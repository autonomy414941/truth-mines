---
status: active
summary: Pure-kernel 6-prime minimum Riesel/Sierpinski covering barrier, odd-square Riesel family avoiding 3 and 5 (via a 20-prime odd-exponent table of period 720 and difference of squares on even exponents), smallest base-b Riesel numbers, and quantitative high-order prime barriers for open PrimeGrid Riesel candidates.
---

# Riesel Number Problem ($k \cdot 2^n - 1$)

Checked on 2026-12-12. A positive odd integer $k$ is a **Riesel number** (H. Riesel, *Nordisk Mat. Tidskr.* 4:20–21, 1956; [Wikipedia](https://en.wikipedia.org/wiki/Riesel_number); [Wolfram MathWorld](https://mathworld.wolfram.com/RieselNumber.html); OEIS A101036) if $k \cdot 2^n - 1$ is composite for every integer $n \ge 1$. Riesel proved $k = 509203$ is a Riesel number via the 6-prime covering set $\{3, 5, 7, 13, 17, 241\}$ of period $24$, and conjectured that $509203$ is the smallest Riesel number.

## Current frontier

- **Minimum covering cardinality barrier ($|S| \ge 6$, sharp):** Unconditionally, every Riesel (and every Sierpiński) prime covering set $S$ for any odd $k \ge 1$ requires at least $6$ distinct primes, and $k = 509203$ attains $|S| = 6$.
- **Odd-square Riesel families avoiding $3$ and $5$:** By quadratic reciprocity, any odd prime dividing $m^2 \cdot 2^{2t+1} - 1$ satisfies $p \equiv \pm 1 \pmod 8$; nonetheless, infinitely many odd squares $m^2$ with $m = \mathrm{oddSqRieselBaseRoot} + t \cdot \mathrm{oddSqRieselRootStep}$ and $15 \mid m$ are Riesel numbers whose sequence terms $m^2 \cdot 2^n - 1$ are all coprime to $15$ (avoiding both $3$ and $5$ across all exponents $n$): odd exponents are covered by an explicit 20-prime table (`oddSqRieselTable`) of period $720$, while even exponents $n = 2r$ factor directly by difference of squares $(m \cdot 2^r - 1)(m \cdot 2^r + 1)$.
- **Open PrimeGrid Riesel candidates ($k < 509203$):** Fewer than $50$ odd candidates below $509203$ remain open in PrimeGrid (including $23669, 31859, 81041, 121889, 129007$). Signed-slice valuation bounds on $Q = |k - 2^e|$ ([arXiv:2101.08898](https://arxiv.org/pdf/2101.08898) for related base-$b$ / covering-system methods) force any hypothetical Riesel covering set for these candidates to contain $> 64{,}778$ to $> 1.49 \times 10^{30}$ high-order primes ($P^2 \mid \operatorname{ord}_r(2)$ or $P^3 \mid \operatorname{ord}_r(2)$).
- **Open conjectures:** Whether $509203$ is the smallest Riesel number (`RieselSmallestNumberConjecture`) and whether Clavier's $22$-digit record $3316923598096294713661$ (OEIS A076335, already proved to be a Brier number in `isBrierNumber_clavier`) is the smallest Brier number (`ClavierSmallestBrierNumberConjecture`, asking that every positive odd $k < 3316923598096294713661$ fail `IsBrierNumber k`) remain open.

## Verified formalization (`TruthMines.RieselNumberProblem`)

Formalized in 5 pure-kernel Lean 4 modules (`0 sorry`, `0 native_decide`, standard axioms only):
1. `OddSquareAndBaseRieselFamilies.lean` — Quadratic-reciprocity obstruction, odd-square Riesel family (`oddSqRieselTable` covering odd exponents mod $720$ plus difference-of-squares factorization on even exponents), and smallest base-$b$ Riesel numbers for $b \in \{8, 20, 32\}$.
2. `MinimumCoveringCardinalityBarrier.lean` — Unconditional $|S| \ge 6$ barrier for both Riesel and Sierpiński prime coverings, plus sharpness at $k = 509203$.
3. `RieselSignedSliceValuationEngine.lean` — Signed-slice congruence lifting ($k^h \equiv 2^{eh} \pmod r$) and CRT high-order prime lower bounds for $Q = |k - 2^e|$.
4. `PrimeGridRieselCandidateBarriers.lean` — Pratt primality certificates and quantitative $P^2$ / $P^3$ order-factor barriers for $k \in \{23669, 31859, 81041, 121889, 129007\}$.
5. `Questions.lean` — `@[open_question]` registry linking the settled barriers and open conjectures.
