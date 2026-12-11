# TruthMines.JesmanowiczPythagorean

Pure-kernel Lean 4 formalization of non-weakening reductions, universal modulo-4 hypotenuse and leg-parity laws, Euclid parametrization residue laws, scaled max-exponent and $p$-adic reductions, unconditional elementary settlements for Lu Wen-Twan's (1959) infinite family $(4^k - 1, 2^{k + 1}, 4^k + 1)$ and scaled $(3 n, 4 n, 5 n)$ classes, and literature obstructions to Terai's pure-exponential generalization for **Jeśmanowicz's Conjecture** (1956):

$$(a n)^x + (b n)^y = (c n)^z \iff (x, y, z) = (2, 2, 2) \qquad \bigl(a^2 + b^2 = c^2,\; \gcd(a, b) = 1,\; 2 \mid b,\; n, x, y, z \ge 1\bigr).$$

## Mathematical Overview & Modules

1. **`ParityHypotenuseAndScaledReduction.lean`**:
   - **Opposite parity & scaled equivalence**: proves that every coprime Pythagorean triple has opposite-parity legs and establishes the exact non-weakening equivalence `JesmanowiczGeneralConjecture ↔ JesmanowiczScaledConjecture`.
   - **Universal `4 ∣ b`, `c ≡ 1 (mod 4)`, and leg-parity forcing**: proves unconditionally for every primitive Pythagorean triple `(a, b, c)` (`2 \mid b`) that `Odd a`, `4 \mid b`, `c ≡ 1 (mod 4)`, `\gcd(a, c) = \gcd(b, c) = 1`, and in any `a^x + b^y = c^z` (`y ≥ 1`), `a ≡ 3 (mod 4) \implies 2 \mid x`.
   - **Diagonal & equal-leg settlements**: proves `A^x + B^x = C^x ↔ x = 2` and shows that any equal-leg solution `A^x + B^x = C^z` with `(x, z) \ne (2, 2)` forces `3 ≤ x` and `2 ≤ z < x`.

2. **`LuInfiniteFamilyAndTeraiObstruction.lean`**:
   - **Lu Wen-Twan's infinite family `(4^k - 1, 2^{k + 1}, 4^k + 1)` (`k ≥ 1`)**: proves in pure elementary arithmetic that `(4^k - 1)^x + (2^{k + 1})^y = (4^k + 1)^z ↔ (x, y, z) = (2, 2, 2)` for all `k ≥ 1`, recovering Sierpiński's `(3, 4, 5)` theorem (`k = 1`) and Jeśmanowicz's `(15, 8, 17)` theorem (`k = 2`) as special cases.
   - **Machine-checked obstructions to Terai's 1994 generalization**: proves both the `(7, 2, 3)` counterexample (`7^2 + 2^5 = 3^4` and `7^1 + 2^1 = 3^2`) and the infinite counterexample family `(2^k - 1, 2, 2^k + 1)` (`k ≥ 2`, `(2^k - 1)^2 + 2^{k + 2} = (2^k + 1)^2` and `(2^k - 1) + 2 = 2^k + 1`), contrasted with `C < A + B` for all Pythagorean triples.

3. **`GeneralParametrizationAndScaledClasses.lean`**:
   - **Full Euclid parametrization & congruence laws**: proves the bijection between normalized primitive Pythagorean triples `(a, b, c)` (`2 \mid b`) and Euclid pairs `(u, v)` (`1 ≤ v < u`, `\gcd(u, v) = 1`, `2 \nmid (u + v)`) via `(u^2 - v^2, 2 u v, u^2 + v^2)`, together with `2 \mid u \land 2 \nmid v \implies 2 \mid x` and `(-1)^x v^{2x} \equiv v^{2z} \pmod p` for every prime `p \mid u`.
   - **General scaled dominance & `p`-adic forcing (`n ≥ 1`)**: proves `z ≥ 2` and `x, y ≤ z \implies (x, y, z) = (2, 2, 2)` for all Pythagorean triples and all `n ≥ 1`, proves `2 \mid n \land x ≤ y \implies x = z` (hence `x = y \implies (2, 2, 2)`), and proves that any prime `p \mid n` not dividing `a b c` restricts non-`(2, 2, 2)` solutions to `x = z < y` (`x ≥ 3`) or `y = z < x` (`y ≥ 3`).
   - **Unconditional scaled settlements (`n > 1`, Deng–Cohen type)**: settles `(3 n)^x + (4 n)^y = (5 n)^z \iff (x, y, z) = (2, 2, 2)` for **every** `n ≥ 1` (even or odd) possessing a prime divisor `p \notin \{2, 3, 5\}`, and eliminates `x = z < y` while forcing `y = z`, `2 \mid y`, and `4 ≤ y < x` on Lu's scaled family `((4^k - 1) n, 2^{k + 1} n, (4^k + 1) n)` whenever `n` has a prime divisor coprime to `(4^k - 1) \cdot 2 \cdot (4^k + 1)`.

4. **`Questions.lean`**:
   - Registers `JesmanowiczPrimitivePythagoreanConjecture` and `JesmanowiczScaledPythagoreanConjecture` alongside five settled frontier theorems.

## References
- Zenon Jeśmanowicz, *Kilka uwag o liczbach pitagorejskich* (*Several remarks on Pythagorean numbers*), Wiadom. Mat. **1** (1955/56), 196–202.
- Wacław Sierpiński, *O równaniu $3^x + 4^y = 5^z$*, Wiadom. Mat. **1** (1955/56), 194–195.
- Lu Wen-Twan, *On the Pythagorean numbers $4 n^2 - 1$, $4 n$ and $4 n^2 + 1$*, Acta Sci. Natur. Univ. Szechuan **2** (1959), 39–42.
- Nobuhiro Terai, *The Diophantine equation $a^x + b^y = c^z$*, Proc. Japan Acad. Ser. A **70** (1994), 22–26; Bull. Austral. Math. Soc. **49** (1994), 27–34.
- Zhenfu Cao, *A note on the Diophantine equation $a^x + b^y = c^z$*, Acta Arith. **91** (1999), 85–93.
- Moujie Deng & Graeme L. Cohen, *On the conjecture of Jeśmanowicz concerning Pythagorean triples*, Bull. Austral. Math. Soc. **60** (1999), 513–524.
- Takafumi Miyazaki, *Exceptional cases of Terai's conjecture on Diophantine equations*, Arch. Math. **95** (2010), 519–527.
