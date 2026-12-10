# TruthMines.KurepaLeftFactorial

Pure-kernel Lean 4 formalization of reductions, combinatorial equivalences, and literature obstructions for **Đuro Kurepa's 1971 Left Factorial Conjecture**:

$$!n = \sum_{k=0}^{n-1} k!, \qquad \gcd(!n, n!) = 2 \quad (\forall n \ge 2).$$

## Mathematical Overview & Modules

1. **`BasicAndDerangementEquivalence.lean`**:
   - **Tail-truncation & exact `2`-adic valuation**: `!n = !m + m! \cdot t` for `m ≤ n`; `!n ≡ 2 (mod 4)` for all `n ≥ 4`; `4 ∣ !n ↔ n = 3` (`n ≥ 2`); `4 ∤ gcd(!n, n!)` for all `n : ℕ`; and `d ∣ !n ↔ d ∣ !d` for `1 ≤ d ≤ n`.
   - **Pointwise GCD criterion & classical equivalences**: proves `gcd(!n, n!) = 2 ↔ ∀ p ≤ n` odd prime, `p ∤ !p` at each `n ≥ 2`, yielding unconditional equivalences between Kurepa's GCD conjecture (`gcd(!n, n!) = 2` for `n ≥ 2`), non-divisibility conjecture (`n ∤ !n` for `n > 2`), and odd-prime conjecture (`p ∤ !p` for odd primes `p`).
   - **Universal Horner–Derangement congruence**: without appealing to Wilson's theorem or primality, proves `(!n : ZMod n) = (-1)^{n - 1} * (numDerangements (n - 1) : ZMod n)` and `n ∣ !n ↔ n ∣ numDerangements (n - 1)` for **every** integer `n ≥ 1` (prime or composite), connecting `!n` directly to Mathlib's canonical `numDerangements`.

2. **`BellSunZagierAndObstructions.lean`**:
   - **Touchard's congruence (1933)** on Mathlib's canonical Bell numbers `Nat.bell`: proves `(Nat.bell p : ZMod p) = 2` via the Cauchy–Lagrange partition formula `Nat.bell_eq_sum_partition` and `Multiset.bell_mul_eq`, and deduces `(Nat.bell (p + n) : ZMod p) = (Nat.bell n : ZMod p) + (Nat.bell (n + 1) : ZMod p)` for all `n : ℕ`.
   - **Sun–Zagier Theorem 1 (2011)**: proves `∑_{k=1}^{p-1} B_k / (-m)^k ≡ (-1)^{m-1} D_{m-1} (mod p)` for every prime `p` and `1 ≤ m < p`, and deduces the five-way odd-prime congruence chain
     $$(!p : \mathbb{Z}/p\mathbb{Z}) = (D_{p-1} : \mathbb{Z}/p\mathbb{Z}) = \sum_{k=0}^{p-1} (B_k : \mathbb{Z}/p\mathbb{Z}) = (B_{p-1} : \mathbb{Z}/p\mathbb{Z}) - 1.$$
   - **Machine-checked obstructions to major approaches**:
     - `barsky_benzaghou_artin_schreier_fiber_obstruction`: for every prime `p ≥ 5`, constructs a global Touchard / Artin–Schreier sequence `s : ℕ → ZMod p` satisfying `∀ n, s(n + p) = s(n) + s(n + 1)`, matching the Bell prefix `s(k) = B_k` for `0 ≤ k ≤ p - 4` (including `s(0) = s(1) = 1`), and satisfying `∑_{k=0}^{p-1} \binom{p-1}{k} s(k) = s(p) = 2`, while simultaneously having `s(p - 1) = 1` and `∑_{k=0}^{p-1} s(k) = 0`.
     - `fixed_modulus_periodic_sieve_obstruction`: proves that modulo any fixed `M ≥ 1`, `!p ≡ !M (mod M)` stabilizes and admits arbitrarily large multiples of `p` in the same residue class.

3. **`Questions.lean`**:
   - Registers the open frontier question `KurepaLeftFactorialConjecture` alongside four settled reduction, equivalence, and obstruction theorems.

## References
- Đuro Kurepa, *On the left factorial function `!n`*, Math. Balkanica **1** (1971), 147–153.
- Jacques Touchard, *Propriétés arithmétiques de certains nombres récurrents*, Ann. Soc. Sci. Bruxelles **53** (1933), 21–31.
- Zhi-Wei Sun and Don Zagier, *On a curious property of Bell numbers*, Bull. Austral. Math. Soc. **84** (2011), 153–158 (`arXiv:1008.1573`).
- Daniel Barsky and Bénali Benzaghou, *Nombres de Bell et somme de factorielles*, J. Théor. Nombres Bordeaux **16** (2004), 1–17; *Erratum*, J. Théor. Nombres Bordeaux **23** (2011), 527 (`10.5802/jtnb.775`).
- Vladislav Andrejić and Miloš Tatarević, *Searching for a counterexample to Kurepa's conjecture*, Math. Comp. **85** (2016), 3061–3068 (`arXiv:1409.0800`).
