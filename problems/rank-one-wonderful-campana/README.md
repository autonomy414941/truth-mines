# Log Manin Conjecture with Power Saving for the Rank-One Wonderful Compactification of PGL_2

Status: open
Ready PR: #851 (`rank-one-wonderful-campana`, commit `52443c4b5b`)

## Problem Statement

Prove unconditionally in pure Lean 4 the Log-Manin height-counting asymptotic formula with strictly positive leading constant and explicit power-saving error term across all integer weights `m >= 2` for Campana points on the rank-one wonderful compactification `(P^3_Q, (1 - 1/m) Q)` of `PGL_2` (`Q = {a d - b c = 0}`):

`#(campanaPoints m B) = leadingConstant m * B^{2 + 2/m} + O_m(B^{2 + 2/m - delta_m})` (`leadingConstant m > 0`, `delta_m = min(1/32, 1/(4 m (m + 1))) > 0`),

resolving the rank-1 case (`G = PGL_2`) left open in Chow, Loughran, Takloo-Bighash, and Tanimoto, *Math. Ann.* 394 (2026) (`arXiv:2403.14433v4`, Theorem 1 & Remark 6.8), and supplying the first height-counting asymptotic for Mitankin, Nakahara, and Streeter (`arXiv:2209.15582v5`, Theorem 1.3 at `n = 2`), under naive projective Weil height `H([a:b:c:d]) = max(|a|, |b|, |c|, |d|)`.

## Completed Pure Lean 4 Modules (`TruthMines/RankOneWonderfulCampana/`, 10,556 lines)

- `Model.lean`: `PrimMat2`, `ProjMat2`, `rat_proportional_iff_projEquiv`, `campanaPoints`, explicit non-vacuity witnesses (`identityPoint` and `powerDetPoint m` with `det = 2^m`), `card_campanaPoints_eq_sum_primCount`.
- `Kloosterman.lean`: Composite Weil-type Kloosterman bound `norm_kloosterman_le` (`4^{omega(q)} q^{3/4} gcd(|a|, |b|, q)^{1/4}`) via CRT multiplicativity, Hensel prime-power stationary phase, and elementary `F_{p^2}` fourth-moment Stepanov-Mordell-Katz bound, plus Polya-Vinogradov completion `norm_incompleteKloosterman_le`.
- `Archimedean.lean`: Sub-power divisor/log bounds, `tsum_moebius_div_sq` (`= 6 / pi^2`), monotone/antitone Riemann sum bounds, 1D slice integral `archTriangle` and `archWeight`, `coprime_sum_archPhi_approx`.
- `DeterminantCount.lean`: Four-quadrant folding, clamped congruence fiber reduction (endpoint variation `<= 3 N`), two-regime modulus split (`Q = floor(N^{15/16})`) with 2-fold boxcar Fourier smoothing + Parseval + discrete Abel summation (`allCount_approx`, error `O(N^{125/64})`), and square-divisor Mobius inversion (`primCount_approx`, error `O(N^{63/32})`).
- `Asymptotic.lean`: Canonical `m`-full residual stratification (`TruthMines.Core.NumberTheory.Campana`), `sqfree_div_mul_pow_eq`, radial Riemann sum `t_sum_archWeight_approx`, `leadingConstant_pos`, `savingExponent_pos`, `power_saving`, and `asymptotic` (0 `sorry`, 0 `native_decide`, standard 3 axioms only, no ERH dependency).
