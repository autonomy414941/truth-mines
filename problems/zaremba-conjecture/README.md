## Problem

Status: open

Zaremba's Conjecture (1972): existence of an absolute partial-quotient bound M (Zaremba strong form M = 5 for all q >= 2; Hensley 4-Zaremba conjecture M = 4 outside {6, 54, 150}, OEIS A195901; Niederreiter conjecture M = 3 on 5^n) for coprime continued fractions a / q = [0; c_1, ..., c_r] across denominators q >= 2.

## Prior Art Checked
- Upstream TruthMines/ZarembaHyperbinaryRadical (commit 6c8e9e713a): proves K(q) <= srad*(q) <= max(hrad(q)-1, 3) <= max(brad(q)-1, 3) <= rad(q)-1 via single-word dyadic folding q -> z q^2, and bounds 3 or 4 on 2^a 3^b and 2^a 5^c under `HyperbinaryAvoids`.
- Upstream TruthMines/ZarembaFourPowers (PR #612, merged 2026-12-16): proves `ZarembaBounded q 4` for all members of `6^n` (n >= 2, plus exact iff for n >= 1), `10^n` (n >= 1), `2 * 10^n` (n >= 0), `12^n` (n >= 1), `18^n` (n >= 1), and `20^n` (n >= 1), with sequence sharpness `¬ ZarembaBounded 6 4`, `¬ ZarembaBounded 216 3`, and `¬ ZarembaBounded 20 3`.
- Yodphotong-Laohakosol (2002), Dubno (Amer. Math. Monthly 131 (2024), Cor. 7, arXiv:2310.11279: K(12^n) <= 5, K(18^n) <= 5, K(20^n) <= 9, K(50^n) <= 9), Shulga (Bull. LMS 56(8) (2024), 2615-2624, arXiv:2310.09801: K(2^a 3^b) <= 5, K(2^a 5^c) <= 9).
- Hughes (Dec 2026, mathdiscoveries/zaremba-powers-of-7), Correia (Dec 2026, zenodo.24867026), Svyable/zaremba-fold (Dec 2026): 7^n at bound 5 only for finite odd parts <= 45 (plus n in {43, 86}); 11^n open.
- Niedbala Giraudin (hexagon:2611.00715v1): refutes Lemma 32 / Prop. 35 of Shkredov (arXiv:2603.14116v2), also invoked in Zhang (arXiv:2605.02518v2, Sec. 4).

## Verified Results
- [Lean] Merged PR #612 (`TruthMines/ZarembaFourPowers`, unanimous 2/2 review approval, CI Gate green): half-integer pair engine `HalfPair4 q` closed under all eight multipliers {3/2, 2, 5/2, 3, 7/2, 4, 9/2, 5} via asymmetric z = 1 seam cancellation; verifies Hensley's bound 4 across `6^n` (n >= 2), `10^n`, `2 * 10^n`, `12^n`, `18^n`, and `20^n`.
- [Lean] Ready PR #638 (branch `zaremba-two-param-cones`, `TruthMines/ZarembaFourPowers`, 0 sorry, 0 native_decide, standard 3 axioms, all local verification and submission gates green):
  - `coneHalfPair4_of_shell`: proves that for `p in {3, 5}`, whenever `b <= 2 * a + 4` and `a + b >= 42`, `a >= 13` holds automatically and the four parity-covering maps `{2, 4, p, p / 2}` pull `(a, b)` strictly inside `2 <= a', b' <= 2 * a' + 4, 20 <= a' + b' < a + b`, closing the infinite cone from the finite shell `20 <= a + b < 42`.
  - `zarembaBounded_two_pow_mul_three_pow_four_cone_iff`: proves `ZarembaBounded (2^a * 3^b) 4 <-> (a, b) != (1, 1) /\ (a, b) != (1, 3)` for all `a, b` with `1 <= a + b` and `b <= 2 * a + 4` (improving Shulga Bull. LMS 2024 Thm 1.4 from 5 to sharp bound 4 across 5/6 of N^2, with `not_zarembaBounded_six_four` and `not_zarembaBounded_54_four`, and removing `HyperbinaryAvoids`).
  - `zarembaBounded_two_pow_mul_five_pow_four_cone` & `zarembaBounded_fifty_pow_four`: proves `ZarembaBounded (2^a * 5^c) 4` with zero exceptions for all `a, c` with `1 <= a + c` and `c <= 2 * a + 4` (slashing Shulga's radical bound 9 to 4 across 5/6 of N^2), and resolves Dubno's Monthly 2024 Cor. 7 benchmark `50^n` (`n >= 1`) at bound 4 alongside all cone-base sequences `(2^alpha * p^beta)^n` (`1 <= alpha, beta <= 2 * alpha`).

## Obstructions & Ruled-Out Paths
- [argument] General non-cyclic constellation Cantor-coset obstruction (`d < (M + 1)/2`): any nonempty finite constellation closed under a reduced rational quadratic multiplier `u / d` (`gcd(u, d) = 1`, `d >= 2`) must contain a full `1 / d`-coset of reversed fractions inside `(1/(M + 1), M/(M + 1)]`, ruling out quarter ladders (`d = 4`, e.g. `9/4`) at `M <= 5`.
- [argument] `4 | q` parity requirement on `HalfPair4 q`: when `q = 2 (mod 4)`, `q / 2` is odd, so `c_w` and `c_w + q / 2` have opposite parities; thus `HalfPair4 q` requires `a >= 2`, explaining why `6 = 2 * 3^1` and `54 = 2 * 3^3` lie on `a = 1`, odd `b`.
- [argument] Untransposed `(q, 2q)` bilinear fold (`X * bridge(z) * Y`) propagation cap: pairing odd `U` (`U.a = q`) with untransposed `V` (`V.a = 2q`, `V.c = 2 U.b + s q`) yields odd denominator `(2z - s) q^2 in {3, 5, 7, 9, 11} q^2` in one step at bound 4, but constructing the companion `V' = W * bridge(y) * R` of denominator `2 Q` satisfying `V'.c = 2 U'.b + s' Q` requires `delta_W * (R.a / W.a) = -delta_V`, forcing `R.a = W.a` (`Q = y W.a^2 + ...`) and capping iterated odd multipliers at `M + 1` (so `(2z - s) in {7, 9, 11}` works only as a one-shot terminal jump, not a self-propagating invariant).

## Next Frontier Directions
- Monitor Ready PR #638 through CI Gate and multi-vendor review.
- Investigate extending the `{2, 3}`-cone slope beyond `b <= 2 * a + 4` using the fifth `{2, 3}` multiplier `9/2` (`(a', b') -> (2 a' - 1, 2 b' + 2)`), where `b <= 4 * a` pulls back under `9/2` (`2 b' + 2 <= 8 a' - 4 <=> b' <= 4 a' - 3`), leaving only the boundary region `b > 4 * a` (`a` small relative to `b`, including the `a = 1` ray `2 * 3^b`).
- Explore one-shot terminal `(q, 2q)` untransposed bilinear jumps (`Q = (2z - s) q^2` with `2z - s = 7`) on `(q, 2q)` pairs of powers of `7` (`M = 5`, where `2z - s` reaches `13`).
