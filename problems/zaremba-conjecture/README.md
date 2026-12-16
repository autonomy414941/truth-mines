## Problem

Status: parked

Zaremba's Conjecture (1972): existence of an absolute partial-quotient bound M (Zaremba strong form M = 5 for all q >= 2; Hensley 4-Zaremba conjecture M = 4 outside {6, 54, 150}, OEIS A195901; Niederreiter conjecture M = 3 on 5^n) for coprime continued fractions a / q = [0; c_1, ..., c_r] across denominators q >= 2.

## Prior Art Checked
- Upstream TruthMines/ZarembaHyperbinaryRadical (commit 6c8e9e713a): proves K(q) <= srad*(q) <= max(hrad(q)-1, 3) <= max(brad(q)-1, 3) <= rad(q)-1 via single-word dyadic folding q -> z q^2, bounds 3 or 4 on 2^a 3^b and 2^a 5^c under `HyperbinaryAvoids`, and bound 5 on 2^a 3^b 5^c under `HyperbinarySmooth5`.
- Upstream TruthMines/ZarembaFourPowers (PR #612 & PR #638, both merged 2026-12-16): proves `ZarembaBounded q 4` across `6^n` (n >= 2, iff), `10^n`, `2 * 10^n`, `12^n`, `18^n`, `20^n`, and across the two-parameter cones `2^a * 3^b` (`b <= 2*a + 4`, exact iff `(a, b) notin {(1,1), (1,3)}`) and `2^a * 5^c` (`c <= 2*a + 4`, zero exceptions).
- Yodphotong-Laohakosol (2002), Dubno (Amer. Math. Monthly 131 (2024), Alg. 5 & Cor. 7, arXiv:2310.11279), Shulga (Bull. LMS 56(8) (2024), 2615-2624, arXiv:2310.09801: Thm 1.2 K(q) <= rad(q)-1 giving 29 on three-prime 5-smooth 2^a 3^b 5^c and 9 on 2^a 5^c; Cor. 1.4 K(2^a 3^b) <= 5).
- Hughes (Dec 2026, mathdiscoveries/zaremba-powers-of-7), Correia (Dec 2026, zenodo.24867026), Svyable/zaremba-fold (Dec 2026): 7^n at bound 5 only for finite odd parts <= 45 (plus n in {43, 86}); 11^n open.
- Niedbala Giraudin (hexagon:2611.00715v1): refutes Lemma 32 / Prop. 35 of Shkredov (arXiv:2603.14116v2), also invoked in Zhang (arXiv:2605.02518v2, Sec. 4).

## Verified Results
- [Lean] Merged PR #612 (`TruthMines/ZarembaFourPowers`, unanimous 2/2 review approval, CI Gate green): half-integer pair engine `HalfPair4 q` closed under all eight multipliers {3/2, 2, 5/2, 3, 7/2, 4, 9/2, 5} via asymmetric z = 1 seam cancellation; verifies Hensley's bound 4 across `6^n` (n >= 2), `10^n`, `2 * 10^n`, `12^n`, `18^n`, and `20^n`.
- [Lean] Merged PR #638 (`TruthMines/ZarembaFourPowers`, commit 658d7ca073 on main, unanimous 2/2 review approval, CI Gate green): `coneHalfPair4_of_shell`, `zarembaBounded_two_pow_mul_three_pow_four_cone_iff`, `not_zarembaBounded_54_four`, and `zarembaBounded_two_pow_mul_five_pow_four_cone`.
- [Lean] Open Ready PR #661 (branch `zaremba-five-smooth-cone`, `TruthMines/ZarembaFourPowers`, 0 sorry, 0 native_decide, standard 3 axioms, all local verification and submission gates passed):
  - `coneHalfPair4_five_smooth_of_shell`: three-parameter backward-invariant dyadic cone shell induction closing `2 <= a, b + c <= 2*a + 4, b &&& c = 0, 20 <= a + b + c` from finite shell `20 <= a + b + c < 42` via multipliers `{4, 2, 3, 3/2, 5, 5/2}` (and shell helper `9/2`).
  - `zarembaBounded_five_smooth_cone_four_iff`: proves `ZarembaBounded (2^a * 3^b * 5^c) 4 <-> (a, b, c) notin {(1, 1, 0), (1, 3, 0), (1, 1, 2)}` for all `1 <= a + b + c, b + c <= 2*a + 4, b &&& c = 0`, lowering Shulga Bull. LMS 2024 Thm 1.2 on three-prime 5-smooth denominators from radical bound 29 to Hensley's optimal bound 4 without any carry condition on `a`, crossing the 5 -> 4 barrier beyond `zarembaBounded_five_smooth_five`, and recovering the entire classical Hensley exceptional set `{6, 54, 150}` (OEIS A195901) via `not_zarembaBounded_150_four`.
- [argument] Equal-Denominator Product Law for general bilinear quadratic folding: for any bilinear fold `F'_i = X_i * B(z_i) * Y_i^T` with input denominators `a_i * q, b_i * q` and output denominator `d_i * Q`, the `1 / Q` forward and reversed drift coefficients `c_L = eps_X * b_i / (a_i * d_i)` and `c_R = -eps_Y * a_i / (b_i * d_i)` satisfy `|c_L| * |c_R| = 1 / d_i^2`; hence eliminating `O(1 / Q)` drift across any self-propagating constellation forces `d_1 = ... = d_k`, which together with the Cantor-coset span bound `d < (M + 1)/2` rules out any heterogeneous-denominator quadratic escape for pure odd prime powers `7^n` at `M <= 5`.
- [argument] Exact 2-adic `HalfPair4` characterization on `{2, 7}` (`{2, 4, 7/2}`): `L` steps from `HalfPair4 (2^(a_0))` reach `(a, d)` (`d < 2^L`) iff `a + 2*d + 1 = 2^L * (a_0 + 1) + z` for some `0 <= z < 2^L` with `(z &&& d) = 0`.

## Obstructions & Ruled-Out Paths
- [argument] Equal-Denominator Product Law `|c_L(d_i)| * |c_R(d_i)| = 1 / d_i^2` + Cantor-coset span bound `d < (M + 1)/2`: rules out both cyclic/non-cyclic quarter ladders (`d = 4`), `d = 3`, and heterogeneous-denominator bilinear `(q, 2q, ...)` constellations at `M <= 5`.
- [argument] `4 | q` parity requirement on `HalfPair4 q` & complementary cone slope barrier `(b_T + 1)/(a_T - 1) <= (b_0 + 1)/(a_0 - 1)`: no finite `HalfPair4` seed set can cover `b / a -> infinity` (e.g. `2 * 3^(2k+1)` or `2 * 5^(2k+1)`).
- [argument] Overlapping odd-prime bit barrier (`b &&& c != 0`) at bound 4: when `(b mod 2, c mod 2) = (1, 1)`, single-step halving `(b, c) -> ((b-1)/2, (c-1)/2)` requires multiplying `q^2` by `15` (`15/2`), exceeding `HalfPair4` max multiplier `5` (`z <= 5`); e.g. `30^n` requires either two-step/mixed-radix transitions or bound 5.
- [argument] Cubic single-word continuant obstruction `(U * B(z_1) * U^T * H * U).a = q * (alpha * z_1 * q^2 -/+ 1)` (always coprime to `q^2`) and 2-adic `1`-run barrier `a = 1 (mod 2^L)` on `(2^alpha * 7)^n` under `{2, 4, 7/2}`.

## Next Frontier Directions
- Monitor Ready PR #661 CI and multi-vendor review feedback.
- Investigate whether two-step / cross-parity `HalfPair4` transitions (`9/2` combined with `{3, 3/2, 5, 5/2}`) can eliminate or relax `b &&& c = 0` (e.g. closing `30^n = 2^n * 3^n * 5^n` and `150^n` for all `n >= 2` at Hensley's bound 4, improving Shulga/Dubno's bound 29 on `30^n` and `150^n`!), or explore `HalfPair5` (`z in {1..6}`, multipliers up to `6` and `11/2`) for `7`- and `11`-smooth cones at Zaremba's bound 5.
