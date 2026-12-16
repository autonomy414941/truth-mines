## Problem

Status: open

Zaremba's Conjecture (1972): existence of an absolute partial-quotient bound M (Zaremba strong form M = 5 for all q >= 2; Hensley 4-Zaremba conjecture M = 4 outside {6, 54, 150}, OEIS A195901; Niederreiter conjecture M = 3 on 5^n) for coprime continued fractions a / q = [0; c_1, ..., c_r] across denominators q >= 2.

## Prior Art Checked
- Upstream TruthMines/ZarembaHyperbinaryRadical (commit 6c8e9e713a): proves K(q) <= srad*(q) <= max(hrad(q)-1, 3) <= max(brad(q)-1, 3) <= rad(q)-1 via single-word dyadic folding q -> z q^2; stalls above M = 4 on general powers d^n (d >= 6) because single-word bridge partial quotients z - 1 <= 4 restrict z <= 5.
- Yodphotong-Laohakosol (2002) and Shulga (Bull. LMS 56(8) (2024), 2615-2624, arXiv:2310.09801): K(6^n) <= 5, K(2^a 3^b) <= 5, K(q) <= rad(q) - 1 (giving K(10^n) <= 9, K(20^n) <= 9).
- Dubno (Amer. Math. Monthly 131 (2024), Corollary 7, arXiv:2310.11279): d = x^2 y => K(d^n) <= x y - 1, giving K(12^n) <= 5, K(18^n) <= 5, K(20^n) <= 9.
- continuable-intelligence (Dec 2026, problems/zaremba-powers-of-ten and problems/zaremba-two-seven-family): proves only bound 5 for 10^n, 2 * 10^n, and 2^(5 * 2^k - n) * 7^n.
- Hughes (Dec 2026, mathdiscoveries/zaremba-powers-of-7), Correia (Dec 2026, zenodo.24867026), and Svyable/zaremba-fold (Dec 2026): 7^n at bound 5 only for finite odd parts <= 45 (plus n in {43, 86}); 11^n at bound 5 open.
- Niedbala Giraudin (hexagon:2611.00715v1): refutes Lemma 32 / Prop. 35 of Shkredov (arXiv:2603.14116v2), which Zhang (arXiv:2605.02518v2, Sec. 4) also invokes.

## Verified Results (Ready PR #612, Branch `zaremba-conjecture`, Package `TruthMines/ZarembaFourPowers`)
- [Lean] Asymmetric z = 1 seam cancellation & full 8-multiplier closure at bound 4 (`PairEngine.lean`): defined `HalfPair4 q` (two det = +1 bound-4 words with forward shift q/2 and matched `(EndA4, EndB4)` / `(EndB4, EndA4)` suffixes). Proved `(elemMat 1).mul ((bridgeMat 1).mul (elemMat k)) = (elemMat 2).mul (elemMat (k - 1))`, absorbing the trailing 1 in `EndB4` so `HalfPair4` is closed under all eight quadratic multipliers {3/2, 2, 5/2, 3, 7/2, 4, 9/2, 5} without partial-quotient blowup (`HalfPair4.mul_int`, `HalfPair4.mul_half`).
- [Lean] Parametrized dyadic shell engines & Hensley's bound M = 4 for five classical composite power families (`CertificatesSixTen.lean`, `CertificatesTwelveTwentyEighteen.lean`, `Main.lean`):
  - `6^n` for all n >= 2 (`zarembaBounded_six_pow_four`) and exact iff `ZarembaBounded (6 ^ n) 4 <-> 2 <= n` for n >= 1 (`zarembaBounded_six_pow_four_iff`), advancing Yodphotong-Laohakosol (2002) and Shulga (2024) from 5 to optimal 4.
  - `10^n` for all n >= 1 (`zarembaBounded_ten_pow_four`) and `2 * 10^n` for all n >= 0 (`zarembaBounded_two_mul_ten_pow_four`), advancing Shulga (2024) bound 9 and Dec 2026 bound 5 to optimal 4.
  - `12^n` and `18^n` for all n >= 1 (`zarembaBounded_twelve_pow_four`, `zarembaBounded_eighteen_pow_four`), advancing both headline sequences of Dubno (Amer. Math. Monthly 2024, Cor. 7) from 5 to 4.
  - `20^n` for all n >= 1 (`zarembaBounded_twenty_pow_four`), slashing Shulga (2024) and Dubno (2024) from 9 to optimal 4.
- [Lean] Sound pure-Nat Euclidean negative verifier & sharpness certificates (`Sharpness.lean`): proved `¬ ZarembaBounded q 4` for Hensley's exceptions q in {6, 54, 150} and `¬ ZarembaBounded q 3` for q in {20, 216} (0 sorry, 0 native_decide, standard 3 axioms only).

## Obstructions & Ruled-Out Paths
- [argument] Cyclic d-constellation Cantor-span obstruction for d >= 3 at bounds M <= 5: any closed mod-1 cyclic shift constellation of order d >= 2 spans at least (d - 1)/d, which must lie strictly inside (1/(M + 1), M/(M + 1)) of width (M - 1)/(M + 1), forcing d < (M + 1)/2. Thus d = 2 (half-integer pairs) is the unique cyclic order for M in {4, 5} (d = 3 unlocks only at M >= 6).
- [argument] 2-adic exponent-drift obstruction for half-integer pair folding on (2^alpha * p)^n when p >= 7: full dyadic shell closure on (2^alpha * p)^k requires two distinct odd-exponent multipliers (both p/2 and p in the closed multiplier set), which at bounds M in {4, 5} characterizes p in {3, 5}. For p in {7, 11}, p is outside the multiplier set; only p/2 is available (for p in {7, 9, 11} at M = 5, or p in {7, 9} at M = 4), forcing 2-adic deficit growth along Mersenne exponents n = 2^m - 1.

## Next Frontier Directions
- Pure odd prime powers beyond single/pair quadratic folding (`7^n` at bound 5 or 4 beyond finite odd parts <= 45; `5^n` at bound 3, `PowersOfFiveBoundThreeConjecture`): requires either non-quadratic bilinear continuant identities Q = x q_1 q_2 + ... coupling distinct exponents (k, k+1) or non-uniform aperiodic shift pairs rather than fixed cyclic 1/d constellations.
- General two-parameter `2^a * 3^b` and `2^a * 5^c` coverage at Hensley's bound 4 outside `{6, 54, 150}` by combining `HalfPair4` half-integer cross-folding with the hyperbinary carry framework in `ZarembaHyperbinaryRadical` (eliminating the Mersenne carry-collision gaps `a % 2^(k+1) = 2^(k+1) - 1` where single-word `hrad` jumps above 5).
