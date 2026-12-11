import TruthMines.Frontier
import TruthMines.JesmanowiczPythagorean.GeneralParametrizationAndScaledClasses

/-!
# Named Questions and Frontier for Jeśmanowicz's Conjecture on Pythagorean Triples (1956)

This module registers **Jeśmanowicz's Conjecture** (Zenon Jeśmanowicz, *Wiadom. Mat.* **1**
(1955/56), 196–202) in both its primitive (`n = 1`) and full scaled (`n ≥ 1`) forms together with:

1. the exact non-weakening equivalence between the general Pythagorean exponential conjecture and
   Jeśmanowicz's scaled primitive conjecture, universal `4 ∣ b` and `c ≡ 1 (mod 4)` laws, leg-parity
   forcing `a ≡ 3 (mod 4) ⟹ Even x`, diagonal exponent uniqueness `A^x + B^x = C^x ↔ x = 2`, and
   equal-leg dominance `z < x`;
2. unconditional pure-elementary settlement of Lu Wen-Twan's (1959) infinite family of primitive
   Pythagorean triples `(4^k - 1, 2^{k + 1}, 4^k + 1)` (`k ≥ 1`), including Sierpiński's `(3, 4, 5)`
   theorem and Jeśmanowicz's `(15, 8, 17)` theorem;
3. machine-checked counterexamples (`(7, 2, 3)` and the infinite family `(2^k - 1, 2, 2^k + 1)`)
   refuting Terai's 1994 pure-exponential generalization and proving why `(p, q, r) = (2, 2, 2)` is
   essential;
4. Stage 2 full Euclid parametrization bijection `(u^2 - v^2, 2 u v, u^2 + v^2)` with `mod 4` and
   `ZMod p` congruence laws, general scaled (`n ≥ 1`) max-exponent dominance `x, y ≤ z ⟹ (2, 2, 2)`
   and `p`-adic valuation forcing, unconditional scaled settlement of `(3 n)^x + (4 n)^y = (5 n)^z`
   for every `n ≥ 1` possessing a prime divisor `p ∉ {2, 3, 5}`, and scaled Lu infinite-family
   exponent restrictions.
-/

set_option autoImplicit false

namespace TruthMines.JesmanowiczPythagorean

/-! ## Open Frontier Questions -/

/-- **Jeśmanowicz's Conjecture for Primitive Pythagorean Triples (1956)**:
For every primitive Pythagorean triple `(a, b, c)`, `a^x + b^y = c^z` in positive integers
`(x, y, z)` holds only at `(x, y, z) = (2, 2, 2)`. -/
@[open_question, search_keys "Jesmanowicz conjecture" "Pythagorean exponential equation" "a^x + b^y = c^z" "primitive Pythagorean triples 1956"]
def JesmanowiczPrimitivePythagoreanConjecture : Prop :=
  JesmanowiczPrimitiveConjecture

/-- **Jeśmanowicz's Full Scaled Conjecture (1956)**:
For every primitive Pythagorean triple `(a, b, c)` and every positive scale `n ≥ 1`,
`(a n)^x + (b n)^y = (c n)^z` in positive integers `(x, y, z)` holds only at `(x, y, z) = (2, 2, 2)`. -/
@[open_question, search_keys "Jesmanowicz scaled conjecture" "(an)^x + (bn)^y = (cn)^z" "non-primitive Pythagorean exponential"]
def JesmanowiczScaledPythagoreanConjecture : Prop :=
  JesmanowiczScaledConjecture

/-! ## Settled Frontier Reductions, Infinite-Family Settlements, and Literature Obstructions -/

/-- **Scaled Equivalence, Universal `c ≡ 1 (mod 4)` & `4 ∣ b` Laws, and Diagonal/Equal-Leg Theorems**:
1. `JesmanowiczGeneralConjecture ↔ JesmanowiczScaledPythagoreanConjecture`.
2. Every primitive Pythagorean triple `(a, b, c)` (`Even b`) satisfies `Odd a`, `4 ∣ b`, `c % 4 = 1`,
   `Nat.Coprime a c`, `Nat.Coprime b c`, and in any `a^x + b^y = c^z` (`1 ≤ y`), `a % 4 = 3 → Even x`.
3. Every Pythagorean triple `(A, B, C)` satisfies `A^x + B^x = C^x ↔ x = 2`, and any `(x, z) ≠ (2, 2)`
   with `A^x + B^x = C^z` (`1 ≤ x, z`) satisfies `3 ≤ x` and `2 ≤ z < x`. -/
@[open_question, search_keys "Jesmanowicz scaled equivalence" "Pythagorean hypotenuse 1 mod 4" "Jesmanowicz leg parity" "Pythagorean equal legs"]
def JesmanowiczParityHypotenuseAndScaledReduction : Prop :=
  (JesmanowiczGeneralConjecture ↔ JesmanowiczScaledPythagoreanConjecture) ∧
  (∀ a b c : ℕ, PrimitivePythagoreanTripleNat a b c →
    Odd a ∧ 4 ∣ b ∧ c % 4 = 1 ∧ Nat.Coprime a c ∧ Nat.Coprime b c ∧
    ∀ x y z : ℕ, 1 ≤ y → a ^ x + b ^ y = c ^ z → a ^ x % 4 = 1 ∧ (a % 4 = 3 → Even x)) ∧
  (∀ A B C : ℕ, PythagoreanTripleNat A B C →
    (∀ x : ℕ, A ^ x + B ^ x = C ^ x ↔ x = 2) ∧
    (∀ x z : ℕ, 1 ≤ x → 1 ≤ z → A ^ x + B ^ x = C ^ z → ¬ (x = 2 ∧ z = 2) →
      3 ≤ x ∧ 2 ≤ z ∧ z < x))

theorem jesmanowiczParityHypotenuseAndScaledReduction_proved :
    JesmanowiczParityHypotenuseAndScaledReduction := by
  refine ⟨jesmanowicz_general_iff_scaled, ?_, ?_⟩
  · intro a b c hprim
    rcases primitive_pythagorean_mod_four_and_leg_parity hprim with
      ⟨hao, h4b, _, hcac, hcbc, _, _, _, hc4, hleg⟩
    exact ⟨hao, h4b, hc4, hcac, hcbc, hleg⟩
  · intro A B C hpyth
    exact ⟨pythagorean_diagonal_exp_iff hpyth,
      fun _ _ hx1 hz1 hEq hne => pythagorean_equal_legs_z_lt_x hpyth hx1 hz1 hEq hne⟩

/-- **Unconditional Settlement of Lu Wen-Twan's (1959) Infinite Family `(4^k - 1, 2^{k + 1}, 4^k + 1)`**:
For **every** integer `k ≥ 1`, `(4^k - 1, 2^{k + 1}, 4^k + 1)` is a primitive Pythagorean triple and
`(4^k - 1)^x + (2^{k + 1})^y = (4^k + 1)^z` in positive integers holds iff `(x, y, z) = (2, 2, 2)`. -/
@[open_question, search_keys "Lu Wen-Twan 1959 Jesmanowicz" "(4^k - 1)^x + (2^(k+1))^y = (4^k + 1)^z" "Sierpinski 3^x + 4^y = 5^z" "15^x + 8^y = 17^z"]
def JesmanowiczLuPowerOfFourInfiniteFamily : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    PrimitivePythagoreanTripleNat (4 ^ k - 1) (2 ^ (k + 1)) (4 ^ k + 1) ∧
    ∀ x y z : ℕ, 1 ≤ x → 1 ≤ y → 1 ≤ z →
      ((4 ^ k - 1) ^ x + (2 ^ (k + 1)) ^ y = (4 ^ k + 1) ^ z ↔
        (x = 2 ∧ y = 2 ∧ z = 2))

theorem jesmanowiczLuPowerOfFourInfiniteFamily_proved :
    JesmanowiczLuPowerOfFourInfiniteFamily :=
  fun _ hk1 =>
    ⟨lu_family_primitivePythagorean hk1,
     fun _ _ _ hx1 hy1 hz1 => jesmanowicz_lu_power_of_four_family hk1 hx1 hy1 hz1⟩

/-- **Machine-Checked Obstructions to Terai's Pure-Exponential Generalization (1994)**:
Refutes Terai's original conjecture (`a^p + b^q = c^r` with `a, b, c, p, q, r ≥ 2` and `gcd(a, b) = 1`
has `(p, q, r)` as its unique positive-integer solution) via both `(7, 2, 3)` (`7^2 + 2^5 = 3^4` and
`7^1 + 2^1 = 3^2`) and the infinite family `(2^k - 1, 2, 2^k + 1)` (`k ≥ 2`), while proving
`C < A + B` for every Pythagorean triple `(A, B, C)`. -/
@[open_question, search_keys "Terai 1994 conjecture counterexample" "Cao 1999 Miyazaki 2010 exceptional Terai" "7^2 + 2^5 = 3^4"]
def JesmanowiczTeraiGeneralizationObstructions : Prop :=
  (Nat.Coprime 7 2 ∧ 7 ^ 2 + 2 ^ 5 = 3 ^ 4 ∧ 7 ^ 1 + 2 ^ 1 = 3 ^ 2) ∧
  (∀ k : ℕ, 2 ≤ k →
    let a := 2 ^ k - 1
    let b := 2
    let c := 2 ^ k + 1
    2 ≤ a ∧ 2 ≤ b ∧ 2 ≤ c ∧ 2 ≤ k + 2 ∧
    Nat.Coprime a b ∧ Nat.Coprime b c ∧
    a ^ 2 + b ^ (k + 2) = c ^ 2 ∧
    a ^ 1 + b ^ 1 = c ^ 1) ∧
  (∀ A B C : ℕ, PythagoreanTripleNat A B C → C < A + B)

theorem jesmanowiczTeraiGeneralizationObstructions_proved :
    JesmanowiczTeraiGeneralizationObstructions :=
  terai_1994_conjecture_obstructions

/-- **Euclid Parametrization Bijection `(u^2 - v^2, 2 u v, u^2 + v^2)` and Prime/Mod-4 Residue Laws**:
Every normalized primitive Pythagorean triple `(a, b, c)` (`Even b`) arises from `1 ≤ v < u` with
`Nat.Coprime u v` and `¬ (2 ∣ u + v)` via `(u^2 - v^2, 2 u v, u^2 + v^2)` and vice versa; in any
positive exponential solution `(u^2 - v^2)^x + (2 u v)^y = (u^2 + v^2)^z`, `2 ∣ u ∧ Odd v` forces
`Even x`, and every prime `p ∣ u` satisfies `(-1)^x v^{2x} ≡ v^{2z} (mod p)`. -/
@[open_question, search_keys "Euclid parametrization Pythagorean" "Jesmanowicz u^2 - v^2 2uv u^2 + v^2" "Jesmanowicz congruence mod p"]
def JesmanowiczEuclidParametrizationAndCongruences : Prop :=
  (∀ a b c : ℕ, PrimitivePythagoreanTripleNat a b c →
    ∃ u v : ℕ, 1 ≤ v ∧ v < u ∧ Nat.Coprime u v ∧ ¬ (2 ∣ u + v) ∧
      a = u ^ 2 - v ^ 2 ∧ b = 2 * u * v ∧ c = u ^ 2 + v ^ 2) ∧
  (∀ u v : ℕ, 1 ≤ v → v < u → Nat.Coprime u v → ¬ (2 ∣ u + v) →
    PrimitivePythagoreanTripleNat (u ^ 2 - v ^ 2) (2 * u * v) (u ^ 2 + v ^ 2)) ∧
  (∀ u v x y z : ℕ, 1 ≤ v → v < u → Nat.Coprime u v → ¬ (2 ∣ u + v) → 1 ≤ y →
    (u ^ 2 - v ^ 2) ^ x + (2 * u * v) ^ y = (u ^ 2 + v ^ 2) ^ z →
      ((2 ∣ u ∧ Odd v) → (u ^ 2 - v ^ 2) % 4 = 3 ∧ Even x) ∧
      (∀ p : ℕ, Nat.Prime p → p ∣ u →
        (-1 : ZMod p) ^ x * (v : ZMod p) ^ (2 * x) = (v : ZMod p) ^ (2 * z)))

theorem jesmanowiczEuclidParametrizationAndCongruences_proved :
    JesmanowiczEuclidParametrizationAndCongruences := by
  refine ⟨fun _ _ _ h => euclid_primitive_parametrization h,
    fun _ _ hv1 hvu hcop hpar => primitive_of_euclid_params hv1 hvu hcop hpar, ?_⟩
  intro u v x y z hv1 hvu hcop hpar hy1 hEq
  rcases euclid_param_congruence_constraints hv1 hvu hcop hpar hy1 hEq with ⟨h1, _, h3⟩
  exact ⟨h1, h3⟩

/-- **Scaled Dominance (`x, y ≤ z`), `p`-Adic Exponent Matching, and Unconditional Scaled
Sierpiński / Lu Classes (`n > 1`, Deng–Cohen Type)**:
1. For every Pythagorean triple `(a, b, c)` and every `n ≥ 1`, `(a n)^x + (b n)^y = (c n)^z` with
   `x ≤ z` and `y ≤ z` forces `(x, y, z) = (2, 2, 2)`.
2. For every primitive `(a, b, c)` and even `n ≥ 1` (`2 ∣ n`), `x ≤ y` forces `x = z` (hence
   `x = y ⟹ (2, 2, 2)`).
3. For **every** scale `n ≥ 1` (even or odd) possessing a prime divisor `p ∉ {2, 3, 5}`,
   `(3 n)^x + (4 n)^y = (5 n)^z` holds iff `(x, y, z) = (2, 2, 2)`.
4. For Lu's infinite family `(4^k - 1, 2^{k+1}, 4^k + 1)` (`k ≥ 1`) and any `n ≥ 1` possessing a
   prime divisor `p ∤ (4^k - 1) · 2^{k+1} · (4^k + 1)`, `x = z < y` is impossible and any
   non-`(2, 2, 2)` solution satisfies `y = z`, `Even y`, and `4 ≤ y < x`. -/
@[open_question, search_keys "Deng Cohen 1999 scaled Jesmanowicz" "(3n)^x + (4n)^y = (5n)^z" "scaled Lu family Jesmanowicz"]
def JesmanowiczScaledDominanceAndSierpinskiLuClasses : Prop :=
  (∀ a b c n x y z : ℕ, PythagoreanTripleNat a b c →
    1 ≤ n → 1 ≤ x → 1 ≤ y → 1 ≤ z → x ≤ z → y ≤ z →
    (a * n) ^ x + (b * n) ^ y = (c * n) ^ z → x = 2 ∧ y = 2 ∧ z = 2) ∧
  (∀ a b c n x y z : ℕ, PrimitivePythagoreanTripleNat a b c →
    1 ≤ n → 2 ∣ n → 1 ≤ x → 1 ≤ y → 1 ≤ z → x ≤ y →
    (a * n) ^ x + (b * n) ^ y = (c * n) ^ z →
    x = z ∧ (x = y → x = 2 ∧ y = 2 ∧ z = 2)) ∧
  (∀ n x y z : ℕ, 1 ≤ n →
    (∃ p : ℕ, Nat.Prime p ∧ p ∣ n ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 5) →
    1 ≤ x → 1 ≤ y → 1 ≤ z →
    (3 * n) ^ x + (4 * n) ^ y = (5 * n) ^ z → x = 2 ∧ y = 2 ∧ z = 2) ∧
  (∀ k n x y z : ℕ, 1 ≤ k → 1 ≤ n →
    (∃ p : ℕ, Nat.Prime p ∧ p ∣ n ∧
      ¬ (p ∣ 4 ^ k - 1) ∧ ¬ (p ∣ 2 ^ (k + 1)) ∧ ¬ (p ∣ 4 ^ k + 1)) →
    1 ≤ x → 1 ≤ y → 1 ≤ z →
    ((4 ^ k - 1) * n) ^ x + (2 ^ (k + 1) * n) ^ y = ((4 ^ k + 1) * n) ^ z →
      (x = 2 ∧ y = 2 ∧ z = 2) ∨ (y = z ∧ Even y ∧ 4 ≤ y ∧ y < x))

theorem jesmanowiczScaledDominanceAndSierpinskiLuClasses_proved :
    JesmanowiczScaledDominanceAndSierpinskiLuClasses :=
  ⟨fun _ _ _ _ _ _ _ hp hn1 hx1 hy1 hz1 hxz hyz hEq =>
      scaled_max_le_z_iff hp hn1 hx1 hy1 hz1 hxz hyz hEq,
   fun _ _ _ _ _ _ _ hp hn1 h2n hx1 hy1 hz1 hxy hEq =>
      scaled_even_scale_x_le_y hp hn1 h2n hx1 hy1 hz1 hxy hEq,
   fun _ _ _ _ hn1 hp hx1 hy1 hz1 hEq =>
      jesmanowicz_sierpinski_scaled_coprime_prime hn1 hp hx1 hy1 hz1 hEq,
   fun _ _ _ _ _ hk1 hn1 hp hx1 hy1 hz1 hEq =>
      jesmanowicz_lu_family_scaled_constraints hk1 hn1 hp hx1 hy1 hz1 hEq⟩

end TruthMines.JesmanowiczPythagorean
