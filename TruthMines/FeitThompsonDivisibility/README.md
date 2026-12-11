# TruthMines.FeitThompsonDivisibility

Pure-kernel Lean 4 formalization of non-weakening reductions, infinite-family exclusions, and literature obstructions for the **Feit–Thompson Divisibility Conjecture** (1962):

$$\Phi_q(p) = \frac{p^q - 1}{p - 1} \nmid \frac{q^p - 1}{q - 1} = \Phi_p(q) \qquad (\text{for all distinct primes } p \ne q).$$

## Mathematical Overview & Modules

1. **`SizeAndSmallPrimeReductions.lean`**:
   - **Pure-`ℕ` exponential dominance**: proves `(b + 1)^n < 3 \cdot b^n` (`1 ≤ n ≤ b`), `b^a < a^b`, and `(b^a - 1) / (b - 1) < (a^b - 1) / (a - 1)` for all integers `3 ≤ a < b` without real analysis.
   - **Small-prime & upper-quadrant settlements**: eliminates `p = 2` (`2^q - 1 > q + 1`), `q = 2` (`2 ∣ p + 1` while `2^p - 1` is odd), and the entire upper quadrant `3 ≤ p < q`.
   - **Diagonal Goormaghtigh exclusion & one-quadrant equivalence**: proves `\Phi_q(p) \ne \Phi_p(q)` for all distinct primes `p \ne q` and `FeitThompsonConjecture ↔ OrderedOddFeitThompsonConjecture` (`3 ≤ q < p`).

2. **`CyclotomicReciprocityAndObstructions.lean`**:
   - **Cyclotomic `2 p q` order law**: proves that for primes `3 ≤ q < p` with `\Phi_q(p) \mid \Phi_p(q)`, one has `p % q ≠ 1` (settling `p ≡ 1 (mod q)`), every prime factor `\ell \mid \Phi_q(p)` satisfies `2 p q \mid (\ell - 1)`, and `2 p q \mid (\Phi_q(p) - 1)`.
   - **Motose's quadratic-reciprocity exclusion**: proves via Jacobi quadratic reciprocity (`jacobiSym`) that `\Phi_q(p) \nmid \Phi_p(q)` for all primes `3 ≤ q < p` with `q ≡ 3 (mod 4)` and `p ≡ 1 (mod 4)` (including all twin primes `(q, q + 2)` with `q ≡ 3 (mod 4)`).
   - **`q = 3` primality & modulo-12 narrowing**: proves that any counterexample prime `p > 3` for `q = 3` must have `p^2 + p + 1` prime and `p ≡ 11 (mod 12)`.
   - **Machine-checked literature obstructions**:
     - `stephens_1971_strong_coprimality_obstruction`: pure-kernel verification of `(p, q) = (17, 3313)` with common prime factor `2 \cdot 17 \cdot 3313 + 1 = 112643 \mid \gcd(\Phi_{3313}(17), \Phi_{17}(3313))`, refuting the Strong Feit–Thompson Coprimality Conjecture (`\gcd(\Phi_q(p), \Phi_p(q)) = 1`, Stephens 1971).
     - `le_2012_cubic_residue_coprime_lemma_obstruction`: pure-kernel refutation at prime `\ell = 307 ≡ 1 (mod 3)` (`192^3 ≡ 3 (mod 307)`, `4 \cdot 307 = 16^2 + 243 \cdot 2^2`, with no coprime integer representation `a^2 + 243 b^2 = 4 \cdot 307`) of the cubic-residue lemma underlying M. H. Le's claimed `q = 3` proof (2012).

3. **`Questions.lean`**:
   - Registers `FeitThompsonDivisibilityConjecture` alongside three settled reduction, reciprocity, and obstruction theorems.

## References
- Walter Feit and John G. Thompson, *A solvability criterion for finite groups and some consequences*, Proc. Nat. Acad. Sci. U.S.A. **48** (1962), 968–970.
- Walter Feit and John G. Thompson, *Solvability of groups of odd order*, Pacific J. Math. **13** (1963), 775–1029.
- Nelson M. Stephens, *On the Feit–Thompson conjecture*, Math. Comp. **25** (1971), 625.
- Kaoru Motose, *On values of cyclotomic polynomials*, Math. J. Okayama Univ. **35** (1993), 35–40; *II*, **37** (1995), 27–36.
- Mao-Hua Le, *A divisibility problem concerning group theory*, Pure Appl. Math. Q. **8** (2012), 689–691.
