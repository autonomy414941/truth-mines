# TruthMines.ErdosMoserPowerSum

Pure-kernel Lean 4 formalization of non-weakening reductions, `p`-adic base-prime exclusions, harmonic congruences, and single-rabbit primary-pseudoperfect obstructions for the **Erdős–Moser Diophantine Power-Sum Conjecture** (~1950; Leo Moser 1953):

$$S_k(m) := \sum_{j=1}^{m-1} j^k = m^k \iff (m, k) = (3, 1) \qquad (m, k \in \mathbb{N},\; m \ge 1,\; k \ge 1).$$

## Mathematical Overview & Modules

1. **`ParityAndOddExponentExclusion.lean`**:
   - **Small-exponent & small-base classifications**: settles `k = 1` (`m = 3`), `k = 2` (`6 S_2(m) = (m - 1) m (2 m - 1)`), and `m ∈ {1, 2, 3}`.
   - **All odd exponents**: proves `(m + 1) \mid 2 S_r(m + 1)` for every odd `r` by symmetric reflection in `ZMod (m + 1)`, and deduces `ErdosMoserSolution m r ↔ (m = 3 ∧ r = 1)` unconditionally for all odd `r`.
   - **`2`-adic even-base exclusion & `m ≡ 3 (mod 8)` narrowing**: proves `2^a \nmid S_{2 s}(2^a v)` for all `s ≥ 1`, `a ≥ 1`, and odd `v` via midpoint halving in `ZMod (2^{a + 1})`, eliminating all even `m`, and establishes the exact non-weakening reduction `ErdosMoserConjecture ↔ RestrictedErdosMoserConjecture` (`Even k`, `4 ≤ k`, `m % 8 = 3`, `11 ≤ m`).

2. **`MoserHarmonicRabbitsAndObstruction.lean`**:
   - **Clausen–Moser prime power-sum dichotomy**: proves `\sum_{x \in \mathbb{F}_p} x^k = -1` if `(p - 1) \mid k` and `0` otherwise, yielding the block-sum congruence `(S_k(y) : ZMod p) = -(y / p)` (when `(p - 1) \mid k`) or `0` for every `p \mid y`.
   - **`p`-adic base-prime exclusion**: proves via nilpotent Taylor expansion (`\tau^2 = 0 \implies (x + \tau)^k = x^k + k x^{k - 1} \tau` in `ZMod (p^{b + 1})`) that `p^b \nmid S_k(p^b v)` whenever `p` is an odd prime with `(p - 1) \mid k` (`k ≥ 2`) and `p \nmid v`. Deduces that in every nontrivial solution, no prime `p \mid m` satisfies `(p - 1) \mid k`, forcing `2 \nmid m`, `3 \nmid m`, and `m ≡ 11` or `19 (mod 24)`.
   - **Moser's First & Second Harmonic Rabbits**: proves for every nontrivial solution that `m - 1` and `(m + 1) / 2` are both squarefree, `(p - 1) \mid k` and `p \mid ((m - 1) / p + 1)` for every prime `p \mid (m - 1)`, and `(p - 1) \mid k` and `p \mid ((m + 1) / p + 2)` for every odd prime `p \mid (m + 1)`.
   - **Single-rabbit primary-pseudoperfect obstruction at `m = 43`**: proves that `(m, k) = (43, 12)` (`m - 1 = 42 = 2 \cdot 3 \cdot 7`, `1 + 42/2 + 42/3 + 42/7 = 42`) satisfies every conclusion of Moser's First Rabbit, base-prime exclusion, and mod-24 filtering, while Moser's Second Rabbit at `p = 11 \mid 44` (`11 \nmid (44/11 + 2)`) eliminates `m = 43` for all `k`.

3. **`Questions.lean`**:
   - Registers `ErdosMoserPowerSumConjecture` alongside three settled reduction, harmonic-rabbit, and obstruction theorems.

## References
- Leo Moser, *On the Diophantine equation $1^n + 2^n + 3^n + \dots + (m - 1)^n = m^n$*, Scripta Math. **19** (1953), 84–88.
- William Butske, Linda M. Jaje, and Daniel R. Mayernik, *On the equation $\sum_{p \mid N} \frac{1}{p} + \frac{1}{N} = 1$, pseudoperfect numbers, and perfectly weighted graphs*, Math. Comp. **69** (2000), 407–420.
- Pieter Moree, *A top hat for Moser's four mathemagical rabbits*, Amer. Math. Monthly **118** (2011), 364–370 (`arXiv:1011.2956`).
- Yves Gallot, Pieter Moree, and Wadim Zudilin, *The Erdős–Moser equation $1^k + 2^k + \dots + (m - 1)^k = m^k$ revisited using continued fractions*, Math. Comp. **80** (2011), 1221–1237.
