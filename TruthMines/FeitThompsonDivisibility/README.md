# TruthMines.FeitThompsonDivisibility

Pure-kernel Lean 4 formalization of non-weakening reductions, infinite-family exclusions, quotient structure theorems, $q = 3$ $2$-adic / Eisenstein narrowings, and literature obstructions for the **Feit–Thompson Divisibility Conjecture** (1962):

$$\Phi_q(p) = \frac{p^q - 1}{p - 1} \nmid \frac{q^p - 1}{q - 1} = \Phi_p(q) \qquad (\text{for all distinct primes } p \ne q).$$

## Mathematical Overview & Modules

1. **`SizeAndSmallPrimeReductions.lean`**:
   - **Pure-`ℕ` exponential dominance**: proves `(b + 1)^n < 3 \cdot b^n` (`1 ≤ n ≤ b`), `b^a < a^b`, and `(b^a - 1) / (b - 1) < (a^b - 1) / (a - 1)` for all integers `3 ≤ a < b` without real analysis.
   - **Small-prime & upper-quadrant settlements**: eliminates `p = 2` (`2^q - 1 > q + 1`), `q = 2` (`2 ∣ p + 1` while `2^p - 1` is odd), and the entire upper quadrant `3 ≤ p < q`.
   - **Diagonal Goormaghtigh exclusion & one-quadrant equivalence**: proves `\Phi_q(p) \ne \Phi_p(q)` for all distinct primes `p \ne q` and `FeitThompsonConjecture ↔ OrderedOddFeitThompsonConjecture` (`3 ≤ q < p`).

2. **`CyclotomicReciprocityAndObstructions.lean`**:
   - **Cyclotomic `2 p q` order law**: proves that for primes `3 ≤ q < p` with `\Phi_q(p) \mid \Phi_p(q)`, one has `p % q ≠ 1` (settling `p ≡ 1 (mod q)`), every prime factor `\ell \mid \Phi_q(p)` satisfies `2 p q \mid (\ell - 1)`, and `2 p q \mid (\Phi_q(p) - 1)`.
   - **Motose's quadratic-reciprocity exclusion**: proves via Jacobi quadratic reciprocity (`jacobiSym`) that `\Phi_q(p) \nmid \Phi_p(q)` for all primes `3 ≤ q < p` with `q ≡ 3 (mod 4)` and `p ≡ 1 (mod 4)`.
   - **`q = 3` primality & modulo-12 narrowing**: proves that any counterexample prime `p > 3` for `q = 3` must have `p^2 + p + 1` prime and `p ≡ 11 (mod 12)`.
   - **Machine-checked literature obstructions**:
     - `stephens_1971_strong_coprimality_obstruction`: pure-kernel verification of `(p, q) = (17, 3313)` with common prime factor `2 \cdot 17 \cdot 3313 + 1 = 112643 \mid \gcd(\Phi_{3313}(17), \Phi_{17}(3313))`, refuting the Strong Feit–Thompson Coprimality Conjecture (`\gcd(\Phi_q(p), \Phi_p(q)) = 1`, Stephens 1971).
     - `le_2012_cubic_residue_coprime_lemma_obstruction`: pure-kernel refutation at prime `\ell = 307 ≡ 1 (mod 3)` (`192^3 ≡ 3 (mod 307)`, `4 \cdot 307 = 16^2 + 243 \cdot 2^2`, with no coprime integer representation `a^2 + 243 b^2 = 4 \cdot 307`) of the cubic-residue lemma underlying M. H. Le's claimed `q = 3` proof (2012).

3. **`QuotientTwinPrimesAndModSeventyTwo.lean`**:
   - **Quotient `K = Φ_p(q) / Φ_q(p)` structure (`feitThompson_quotient_structure`)**: proves unconditionally that `2 p \mid (\Phi_p(q) - 1)` for all odd `q ≥ 3` and prime `p > q`, and deduces for primes `3 ≤ q < p` with `\Phi_q(p) \mid \Phi_p(q)` that `K = \Phi_p(q) / \Phi_q(p)` satisfies `2 p q \mid (K - 1)`, `2 p q + 1 ≤ K`, and `2 p \mid (r - 1)` for every prime `r \mid K`.
   - **Complete twin-prime settlement (`not_feitThompson_all_twin_primes`)**: combines `K ≥ 2 q (q + 2) + 1` with `3 q^q < (q + 2)^q - 1` (`q ≥ 3`) to settle **all** twin-prime pairs `(q, q + 2)` unconditionally (both `q ≡ 3 (mod 4)` and `q ≡ 1 (mod 4)`).
   - **`q = 3` `2`-adic biquadratic narrowing (`feit_thompson_q_eq_three_mod_twentyfour_and_quotient`)**: uses `(2 p + 1)^2 + 3 = 4 (p^2 + p + 1)`, Euler's criterion, and Jacobi quadratic reciprocity to prove unconditionally that any `q = 3 < p` counterexample satisfies `p ≡ 7 (mod 8)` and `p ≡ 23 (mod 24)`, while `K = \Phi_p(3) / \Phi_3(p)` satisfies `K ≡ 5 (mod 8)`, `K ≡ 12 p + 1 (mod 24 p)`, and `K ≥ 12 p + 1`.
   - **Eisenstein cubic-reciprocity bridge to `p ≡ 71 (mod 72)` & Le's even-GCD locus (`feit_thompson_q_eq_three_eisenstein_bridge_to_mod_seventytwo`)**: proves `(3 : ZMod N) = -(p : ZMod N)^2 ((p - 1) : ZMod N)^2` (`N = p^2 + p + 1`) and shows that under Eisenstein's primary cubic-reciprocity identity `((p - 1) : ZMod N)^{(N - 1)/3} = 1`, any `q = 3` counterexample satisfies `p ≡ 8 (mod 9)`, `p ≡ 71 (mod 72)`, and `4 N = (p - 1)^2 + 243 ((p + 1) / 9)^2` with `\gcd(p - 1, (p + 1) / 9) = 2`.

4. **`Questions.lean`**:
   - Registers `FeitThompsonDivisibilityConjecture` alongside five settled reduction, twin-prime, reciprocity, quotient-structure, and obstruction theorems.

## References
- Walter Feit and John G. Thompson, *A solvability criterion for finite groups and some consequences*, Proc. Nat. Acad. Sci. U.S.A. **48** (1962), 968–970.
- Walter Feit and John G. Thompson, *Solvability of groups of odd order*, Pacific J. Math. **13** (1963), 775–1029.
- Nelson M. Stephens, *On the Feit–Thompson conjecture*, Math. Comp. **25** (1971), 625.
- Kaoru Motose, *On values of cyclotomic polynomials*, Math. J. Okayama Univ. **35** (1993), 35–40; *II*, **37** (1995), 27–36.
- Carolin Hannusch, *Notes to the Feit–Thompson conjecture*, Math. Pannon. (twin primes $p = q + 2$).
- Mao-Hua Le, *A divisibility problem concerning group theory*, Pure Appl. Math. Q. **8** (2012), 689–691.
- Ihechukwu Chinyere, *On a lemma of Le on cubic residues* (2026 preprint).
