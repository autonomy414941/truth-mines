## Problem

Status: open

Zaremba's Conjecture (1972): existence of an absolute partial-quotient bound M (Zaremba strong form M = 5 for all q >= 2; Hensley 4-Zaremba conjecture M = 4 outside {6, 54, 150}, OEIS A195901; Niederreiter conjecture M = 3 on 5^n) for coprime continued fractions a / q = [0; c_1, ..., c_r] across denominators q >= 2.

## Prior Art Checked
- Upstream TruthMines/ZarembaHyperbinaryRadical (commit 6c8e9e713a): proves K(q) <= srad*(q) <= max(hrad(q)-1, 3) <= max(brad(q)-1, 3) <= rad(q)-1 via single-word dyadic folding q -> z q^2, and bounds 3 or 4 on 2^a 3^b and 2^a 5^c under `HyperbinaryAvoids`.
- Upstream TruthMines/ZarembaFourPowers (PR #612 & PR #638, both merged 2026-12-16): proves `ZarembaBounded q 4` across `6^n` (n >= 2, iff), `10^n`, `2 * 10^n`, `12^n`, `18^n`, `20^n`, and across the two-parameter cones `2^a * 3^b` (`b <= 2*a + 4`, exact iff `(a, b) notin {(1,1), (1,3)}`) and `2^a * 5^c` (`c <= 2*a + 4`, zero exceptions).
- Yodphotong-Laohakosol (2002), Dubno (Amer. Math. Monthly 131 (2024), Alg. 5 & Cor. 7, arXiv:2310.11279), Shulga (Bull. LMS 56(8) (2024), 2615-2624, arXiv:2310.09801: Thm 1.2 K(q) <= rad(q)-1, Cor. 1.4 K(2^a 3^b) <= 5).
- Hughes (Dec 2026, mathdiscoveries/zaremba-powers-of-7), Correia (Dec 2026, zenodo.24867026), Svyable/zaremba-fold (Dec 2026): 7^n at bound 5 only for finite odd parts <= 45 (plus n in {43, 86}); 11^n open.
- Niedbala Giraudin (hexagon:2611.00715v1): refutes Lemma 32 / Prop. 35 of Shkredov (arXiv:2603.14116v2), also invoked in Zhang (arXiv:2605.02518v2, Sec. 4).

## Verified Results
- [Lean] Merged PR #612 (`TruthMines/ZarembaFourPowers`, unanimous 2/2 review approval, CI Gate green): half-integer pair engine `HalfPair4 q` closed under all eight multipliers {3/2, 2, 5/2, 3, 7/2, 4, 9/2, 5} via asymmetric z = 1 seam cancellation; verifies Hensley's bound 4 across `6^n` (n >= 2), `10^n`, `2 * 10^n`, `12^n`, `18^n`, and `20^n`.
- [Lean] Merged PR #638 (`TruthMines/ZarembaFourPowers`, commit 658d7ca073 on main, unanimous 2/2 review approval, CI Gate green, worktree cleaned up):
  - `coneHalfPair4_of_shell`: proves backward-invariant dyadic cone shell induction closing `2 <= a, b <= 2*a + 4, 20 <= a + b` from finite shell `20 <= a + b < 42`.
  - `zarembaBounded_two_pow_mul_three_pow_four_cone_iff`: proves `ZarembaBounded (2^a * 3^b) 4 <-> (a, b) != (1, 1) /\ (a, b) != (1, 3)` for all `1 <= a + b, b <= 2*a + 4` (3/4 of `[0, N]^2`, 2/3 of `{a + b <= N}`), improving Shulga Bull. LMS 2024 Cor. 1.4 from 5 to sharp bound 4 with `not_zarembaBounded_54_four`.
  - `zarembaBounded_two_pow_mul_five_pow_four_cone`: proves `ZarembaBounded (2^a * 5^c) 4` with zero exceptions for all `1 <= a + c, c <= 2*a + 4` (improving Shulga Thm 1.2 from 9 to sharp bound 4, directly specializing to `50^n` and `(2^alpha * 5^beta)^n` for `1 <= alpha, beta <= 2*alpha`).
- [argument] Arbitrary-slope cone invariance & `54^n` / `250^n` 3x3 shift grid: for any integer slope `kappa >= 1`, `b <= kappa * a + 2 * kappa` is backward-invariant under `{2, 4, p, p/2}` (`p in {3, 5}`) for all `a + b >= 8 * kappa + 6` (`a >= 6`), and for `(2 * p^3)^n` (`54^n` and `250^n`) the 9-element shift grid `{-1, 0, 1} x {0, 1, 2}` around `(k, 3k)` is closed under `{2, 4, p, p/2}`.
- [argument] Exact 2-adic `HalfPair4` characterization on `{2, 7}` (`{2, 4, 7/2}`): starting from any `HalfPair4 (2^(a_0))` seed (`a_0 >= 18` or `a_0 in {5, 6, 10..14, 16}`), `L` steps of `{2, 4, 7/2}` reach `(a, d)` (`d < 2^L`) iff `a + 2*d + 1 = 2^L * (a_0 + 1) + z` for some `0 <= z < 2^L` bit-disjoint from `d` (`(z &&& d) = 0`), yielding infinite two-parameter families of `2^a * 7^d` at bound 4 (vs. Shulga's radical bound 13).

## Obstructions & Ruled-Out Paths
- [argument] General non-cyclic constellation Cantor-coset obstruction (`d < (M + 1)/2`): any nonempty finite constellation closed under a reduced rational quadratic multiplier `u / d` (`gcd(u, d) = 1`, `d >= 2`) must contain a full `1 / d`-coset of reversed fractions inside `(1/(M + 1), M/(M + 1)]`, ruling out quarter ladders (`d = 4`, e.g. `3/4, 5/4, 9/4`) and `d = 3` at `M <= 5`.
- [argument] `4 | q` parity requirement on `HalfPair4 q` & complementary cone barrier: `HalfPair4 q` requires `a >= 2`, and every `HalfPair4` trajectory from `(a_0, b_0)` satisfies `(b_T + 1) / (a_T - 1) <= (b_0 + 1) / (a_0 - 1)`; hence no finite `HalfPair4` seed set can cover `b / a -> infinity` (e.g. `2 * 3^(2k+1)` or `2 * 5^(2k+1)`), while `(q, 2q, 4q)` ladders hit the `d = 4` Cantor-coset / determinant-drift obstruction `W'.c - 2 V'.c = -3 det(V)`.
- [argument] Cubic single-word continuant obstruction: for any `H in GL_2(Z)`, independence of `c` in `(U * B(z_1) * U^T * H * U).a` forces `H = gamma * J + alpha * e_1 e_1^T` (`gamma in {-1, +1}`), giving `q * (alpha * z_1 * q^2 -/+ 1)` (coprime to `q^2`), never a pure cubic multiple `mu * q^3`.
- [argument] 2-adic `1`-run obstruction on `(2^alpha * 7)^n` under `{2, 4, 7/2}`: when `d = 2^L - 1`, `L` backward `7/2` steps force `a - 1 = 2^L * (a_L - 1)` (`a = 1 (mod 2^L)`), impossible for `a = alpha * (2^L - 1)` (`alpha >= 1`) as `L -> infinity`.

## Next Frontier Directions
- Evaluate whether a genuinely distinct structural theorem (avoiding minor slope tweaks per REVIEW.md item 2) is achievable on `2^a * 7^d` (and `2^a * 11^e` at bound 5 via `HalfPair5` multiplier `11/2`), or on `54^n` (`n >= 2`, Zaremba's second counterexample `54^1 = 54`) + `250^n`, or non-quadratic / modular approaches to the complementary cone `b > 2*a + 4` (`2 * p^(2k+1)`) and pure odd prime powers `7^n` at bound 5.
