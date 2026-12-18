# Log Manin Conjecture with Power Saving for the Rank-One Wonderful Compactification of PGL_2

Status: open

## Problem Statement

Prove the Log Manin Conjecture with explicit power-saving error term for Campana points on the rank-one wonderful compactification `(P^3_Q, (1 - 1/m) Q)` of `PGL_2` (`Q = {a d - b c = 0} subset P^3_Q`, smooth determinant quadric surface) across **all** klt integer weights `m >= 2`:

`N_m(B) = C_m B^{2 + 2/m} + O_m(B^{2 + 2/m - delta_m})` with `C_m > 0`,

resolving the rank-1 case (`G = PGL_2`) explicitly left unproved in Chow, Loughran, Takloo-Bighash, and Tanimoto, *Campana points on wonderful compactifications*, Math. Ann. 394 (2026) (`arXiv:2403.14433v4`, Theorem 1 & Remark 6.8), and supplying the first height-counting asymptotic for Mitankin, Nakahara, and Streeter's quadric-divisor orbifold family (`arXiv:2209.15582v5`, Theorem 1.3 at `n = 2`), directly advancing `open-problems.md` Table 2 `[62] Manin Conjecture`.

## Proof Architecture (100% Pure Lean 4, Standard 3 Axioms Only)

1. **Stepanov Auxiliary-Polynomial Kloosterman & Twisted Salié Bound**: Pure Lean 4 auxiliary-polynomial proof of Weil's Kloosterman bound mod `p` and prime-power stationary-phase / Gauss-sum evaluation mod `p^k`, yielding `|S(a, b; c)| <= tau(c) c^{1/2} gcd(a, b, c)^{1/2}`.
2. **Uniform Hyperbolic `2 x 2` Determinant Asymptotic**: Fourier completion modulo `c' = c / gcd(a, c)` across `max(|a|, |b|, |c|, |d|) <= B` with `a d - b c = n` (`0 < |n| <= 2 B^2`), giving `M(n, B) + O_eps(B^{3/2 + eps})` uniformly across the entire determinant range `|n| <= 2 B^2`.
3. **`Campana.Powerful` Summation & Positivity of `C_m`**: Summing over all `O(B^{2/m})` nonzero `m`-full determinants `0 < |n| <= 2 B^2` (`TruthMines.Core.NumberTheory.Campana.Powerful`), isolating the real archimedean volume integral and convergent Euler-Brauer product `C_m > 0` with explicit power saving `O_m(B^{2 + 2/m - delta_m})` for every `m >= 2`.
