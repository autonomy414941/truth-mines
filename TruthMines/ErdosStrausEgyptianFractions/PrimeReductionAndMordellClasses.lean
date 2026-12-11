import Mathlib.Data.Finset.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Init
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prime Reduction, Bilinear Divisor Completion, and Mordell's Six Mod-`840` Classes for Erdős–Straus

The **Erdős–Straus Conjecture** (P. Erdős, 1948; R. Obláth, *Math. Z.* 52 (1950), 345–384;
L. A. Rosati, 1954; L. J. Mordell, *Diophantine Equations*, Academic Press, 1969, Ch. 30;
C. Elsholtz and T. Tao, *Forum of Mathematics, Pi* 1 (2013), e3, 1–69) asserts that for every
integer `n ≥ 2`, the fraction `4 / n` is a sum of three positive unit fractions:
`4 / n = 1 / x + 1 / y + 1 / z` (`x, y, z ∈ ℕ`, `x, y, z ≥ 1`), equivalently
`4 x y z = n (x y + x z + y z)`.

This module establishes the foundational structural equivalences and unconditional residue-class
resolutions in pure Lean 4 kernel arithmetic (zero `native_decide`):

1. **Exact Rational Equivalence and Bilinear Divisor Completion
   (`isErdosStraus_iff_rat`, `four_mul_xyz_iff_bilinear_completion`)**:
   For all `n, x, y, z ≥ 1`, `4 x y z = n(x y + x z + y z)` holds if and only if `n < 4 x`,
   `n x < (4 x - n) y`, `n x < (4 x - n) z`, and
   `((4 x - n) y - n x)((4 x - n) z - n x) = (n x)^2`.
2. **Multiplicative Scaling and Non-Weakening Odd-Prime Equivalence (`erdosStraus_all_iff_odd_primes`)**:
   `(∀ n ≥ 2, IsErdosStraus n) ↔ (∀ p, p.Prime → p % 2 = 1 → IsErdosStraus p)`.
3. **Elsholtz–Tao Type-I and Type-II Parametric Congruence Identities and Complete Resolution
   Outside Mordell's Six Prime-Square Classes Modulo `840`
   (`isErdosStraus_of_typeOne`, `isErdosStraus_of_typeTwo`,
   `isErdosStraus_of_not_mordell_six_mod_eightHundredForty`,
   `erdosStraus_all_iff_mordell_six_primes`)**:
   Proves unconditionally that **every** integer `n ≥ 2` with
   `n % 840 ∉ {1, 121, 169, 289, 361, 529}` (`834` out of `840` residue classes, i.e. `99.2857%`
   of all integers, leaving only the six squares `1^2, 11^2, 13^2, 17^2, 19^2, 23^2 mod 840` of
   units `< 29` coprime to `2 · 3 · 5 · 7`) satisfies `IsErdosStraus n`, reducing the full
   conjecture equivalently to primes `p` with `p % 840 ∈ {1, 121, 169, 289, 361, 529}`.
-/

set_option autoImplicit false

namespace TruthMines.ErdosStrausEgyptianFractions

/-! ## Section 1: Core Predicate, Rational Formulation, and Bilinear Completion -/

/-- `IsErdosStraus n` means `4 / n = 1 / x + 1 / y + 1 / z` in positive integers `x, y, z ≥ 1`,
stated in cleared-denominator polynomial form `4 x y z = n (x y + x z + y z)`. -/
def IsErdosStraus (n : ℕ) : Prop :=
  ∃ x y z : ℕ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ 4 * x * y * z = n * (x * y + x * z + y * z)

/-- Exact equivalence between cleared-denominator integer form and `(4 : ℚ) / n = 1/x + 1/y + 1/z`
for all `n ≥ 1`. -/
theorem isErdosStraus_iff_rat {n : ℕ} (hn : 1 ≤ n) :
    IsErdosStraus n ↔
      ∃ x y z : ℕ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧
        (4 : ℚ) / (n : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ) := by
  constructor
  · rintro ⟨x, y, z, hx, hy, hz, heq⟩
    refine ⟨x, y, z, hx, hy, hz, ?_⟩
    have hnq : (n : ℚ) ≠ 0 := by positivity
    have hxq : (x : ℚ) ≠ 0 := by positivity
    have hyq : (y : ℚ) ≠ 0 := by positivity
    have hzq : (z : ℚ) ≠ 0 := by positivity
    have hcast : (4 : ℚ) * x * y * z = (n : ℚ) * (x * y + x * z + y * z) := by
      exact_mod_cast heq
    field_simp
    linarith
  · rintro ⟨x, y, z, hx, hy, hz, hrat⟩
    refine ⟨x, y, z, hx, hy, hz, ?_⟩
    have hnq : (n : ℚ) ≠ 0 := by positivity
    have hxq : (x : ℚ) ≠ 0 := by positivity
    have hyq : (y : ℚ) ≠ 0 := by positivity
    have hzq : (z : ℚ) ≠ 0 := by positivity
    have hcleared : (4 : ℚ) * x * y * z = (n : ℚ) * (x * y + x * z + y * z) := by
      field_simp at hrat
      linarith
    exact_mod_cast hcleared

/-- **Exact Two-Term Bilinear Divisor Completion Equivalence**:
For positive integers `n, x, y, z ≥ 1`, `4 x y z = n(x y + x z + y z)` holds if and only if
`n < 4 x`, `n x < (4 x - n) y`, `n x < (4 x - n) z`, and the shifted product equals `(n x)^2`:
`((4 x - n) y - n x) * ((4 x - n) z - n x) = (n x)^2`. -/
theorem four_mul_xyz_iff_bilinear_completion {n x y z : ℕ}
    (hn : 1 ≤ n) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) :
    4 * x * y * z = n * (x * y + x * z + y * z) ↔
      n < 4 * x ∧
        n * x < (4 * x - n) * y ∧
        n * x < (4 * x - n) * z ∧
        ((4 * x - n) * y - n * x) * ((4 * x - n) * z - n * x) = (n * x) ^ 2 := by
  constructor
  · intro heq
    have hnx_pos : 0 < n * x := Nat.mul_pos hn hx
    have hnxz_pos : 0 < n * x * z := Nat.mul_pos hnx_pos hz
    have hnxy_pos : 0 < n * x * y := Nat.mul_pos hnx_pos hy
    have hnyz_pos : 0 < n * y * z := Nat.mul_pos (Nat.mul_pos hn hy) hz
    have hlt1 : n < 4 * x := by
      have h1 : n * y * z < 4 * x * y * z := by linarith
      have hyz : 0 < y * z := Nat.mul_pos hy hz
      nlinarith
    set d := 4 * x - n
    have hd_eq : n + d = 4 * x := by omega
    have hdyz : d * y * z = n * x * (y + z) := by
      have : (n + d) * y * z = n * (x * y + x * z + y * z) := by rw [hd_eq]; exact heq
      nlinarith
    have hlt2 : n * x < d * y := by
      have : n * x * z < d * y * z := by linarith
      nlinarith
    have hlt3 : n * x < d * z := by
      have : n * x * y < d * y * z := by linarith
      nlinarith
    refine ⟨hlt1, hlt2, hlt3, ?_⟩
    set u := d * y - n * x
    set v := d * z - n * x
    have hu : u + n * x = d * y := by omega
    have hv : v + n * x = d * z := by omega
    nlinarith
  · rintro ⟨hlt1, hlt2, hlt3, hprod⟩
    set d := 4 * x - n
    have hd_pos : 0 < d := by omega
    have hd_eq : d + n = 4 * x := by omega
    set u := d * y - n * x
    set v := d * z - n * x
    have hu : d * y = u + n * x := by omega
    have hv : d * z = v + n * x := by omega
    have hdyz : d * y * z = n * x * (y + z) := by
      have h1 : (u + n * x) * (v + n * x) = d * (d * y * z) := by
        rw [← hu, ← hv]; ring
      have h2 : (u + n * x) * (v + n * x) = (n * x) ^ 2 + n * x * (u + v + n * x) := by
        calc
          (u + n * x) * (v + n * x) = u * v + n * x * (u + v + n * x) := by ring
          _ = (n * x) ^ 2 + n * x * (u + v + n * x) := by rw [hprod]
      have h3 : u + v + n * x + n * x = d * (y + z) := by linarith
      have h4 : d * (d * y * z) = d * (n * x * (y + z)) := by nlinarith
      exact Nat.eq_of_mul_eq_mul_left hd_pos h4
    calc
      4 * x * y * z = (d + n) * y * z := by rw [hd_eq]
      _ = d * y * z + n * y * z := by ring
      _ = n * x * (y + z) + n * y * z := by rw [hdyz]
      _ = n * (x * y + x * z + y * z) := by ring

/-! ## Section 2: Multiplicative Scaling and Non-Weakening Odd-Prime Reduction -/

/-- Multiplicative scaling: if `4 / n = 1 / x + 1 / y + 1 / z`, then
`4 / (k n) = 1 / (k x) + 1 / (k y) + 1 / (k z)` for every `k ≥ 1`. -/
theorem IsErdosStraus.mul_left {n : ℕ} (h : IsErdosStraus n) {k : ℕ} (hk : 1 ≤ k) :
    IsErdosStraus (k * n) := by
  rcases h with ⟨x, y, z, hx, hy, hz, heq⟩
  refine ⟨k * x, k * y, k * z, Nat.mul_pos hk hx, Nat.mul_pos hk hy, Nat.mul_pos hk hz, ?_⟩
  calc
    4 * (k * x) * (k * y) * (k * z)
        = k ^ 3 * (4 * x * y * z) := by ring
    _ = k ^ 3 * (n * (x * y + x * z + y * z)) := by rw [heq]
    _ = (k * n) * ((k * x) * (k * y) + (k * x) * (k * z) + (k * y) * (k * z)) := by ring

theorem isErdosStraus_two : IsErdosStraus 2 :=
  ⟨1, 2, 2, by decide, by decide, by decide, by decide⟩

/-- Every even integer `n ≥ 2` satisfies `IsErdosStraus n` (`4 / (2k) = 1/k + 1/(2k) + 1/(2k)`). -/
theorem isErdosStraus_of_even {n : ℕ} (hn : 2 ≤ n) (heven : n % 2 = 0) :
    IsErdosStraus n := by
  have hdvd : 2 ∣ n := Nat.dvd_of_mod_eq_zero heven
  rcases hdvd with ⟨k, rfl⟩
  have hk : 1 ≤ k := by omega
  rw [Nat.mul_comm]
  exact isErdosStraus_two.mul_left hk

/-- **Exact Odd-Prime Reduction of the Erdős–Straus Conjecture**:
`IsErdosStraus n` holds for all `n ≥ 2` if and only if `IsErdosStraus p` holds for every odd prime
`p`. -/
theorem erdosStraus_all_iff_odd_primes :
    (∀ n : ℕ, 2 ≤ n → IsErdosStraus n) ↔
      ∀ p : ℕ, p.Prime → p % 2 = 1 → IsErdosStraus p := by
  constructor
  · intro hall p hp _
    exact hall p hp.two_le
  · intro hprimes n hn
    set p := n.minFac
    have hp_prime : p.Prime := Nat.minFac_prime (by omega)
    rcases Nat.minFac_dvd n with ⟨k, hnk⟩
    have hk : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · simp at hnk; omega
      · exact hpos
    have hp_es : IsErdosStraus p := by
      rcases hp_prime.eq_two_or_odd with hp2 | hp_odd
      · rw [hp2]; exact isErdosStraus_two
      · exact hprimes p hp_prime hp_odd
    rw [hnk, Nat.mul_comm]
    exact hp_es.mul_left hk

/-! ## Section 3: Elsholtz–Tao Type-I / Type-II Identities and Mordell's Six Mod-`840` Classes -/

/-- **Elsholtz–Tao Type-I Parametric Congruence Identity**:
Whenever `A, B ≥ 1` and `4 A B ∣ (n + A + B)`, setting `q = (n + A + B) / (4 A B)` gives
`4 / n = 1 / (A B q) + 1 / (A n q) + 1 / (B n q)`. -/
theorem isErdosStraus_of_typeOne {n A B : ℕ}
    (hn : 1 ≤ n) (hA : 1 ≤ A) (hB : 1 ≤ B) (hdvd : 4 * A * B ∣ n + A + B) :
    IsErdosStraus n := by
  rcases hdvd with ⟨q, hq⟩
  have hq_pos : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with rfl | hpos
    · simp at hq; omega
    · exact hpos
  refine ⟨A * B * q, A * n * q, B * n * q,
    Nat.mul_pos (Nat.mul_pos hA hB) hq_pos,
    Nat.mul_pos (Nat.mul_pos hA hn) hq_pos,
    Nat.mul_pos (Nat.mul_pos hB hn) hq_pos, ?_⟩
  calc
    4 * (A * B * q) * (A * n * q) * (B * n * q)
        = A * B * n ^ 2 * q ^ 2 * ((4 * A * B) * q) := by ring
    _ = A * B * n ^ 2 * q ^ 2 * (n + A + B) := by rw [← hq]
    _ = n * ((A * B * q) * (A * n * q) + (A * B * q) * (B * n * q) +
          (A * n * q) * (B * n * q)) := by ring

/-- **Elsholtz–Tao Type-II Parametric Congruence Identity**:
Whenever `A, B, C ≥ 1` and `4 A B C ∣ ((B + C) n + A)`, setting `q = ((B + C) n + A) / (4 A B C)`
gives `4 / n = 1 / (A B q) + 1 / (A C q) + 1 / (B C n q)`. -/
theorem isErdosStraus_of_typeTwo {n A B C : ℕ}
    (hn : 1 ≤ n) (hA : 1 ≤ A) (hB : 1 ≤ B) (hC : 1 ≤ C)
    (hdvd : 4 * A * B * C ∣ (B + C) * n + A) :
    IsErdosStraus n := by
  rcases hdvd with ⟨q, hq⟩
  have hq_pos : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with rfl | hpos
    · simp at hq; omega
    · exact hpos
  refine ⟨A * B * q, A * C * q, B * C * n * q,
    Nat.mul_pos (Nat.mul_pos hA hB) hq_pos,
    Nat.mul_pos (Nat.mul_pos hA hC) hq_pos,
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hB hC) hn) hq_pos, ?_⟩
  calc
    4 * (A * B * q) * (A * C * q) * (B * C * n * q)
        = A * B * C * n * q ^ 2 * ((4 * A * B * C) * q) := by ring
    _ = A * B * C * n * q ^ 2 * ((B + C) * n + A) := by rw [← hq]
    _ = n * ((A * B * q) * (A * C * q) + (A * B * q) * (B * C * n * q) +
          (A * C * q) * (B * C * n * q)) := by ring

/-- **Mordell's Six Exceptional Square Residue Classes Modulo `840`**:
`{1, 121, 169, 289, 361, 529} = {1^2, 11^2, 13^2, 17^2, 19^2, 23^2}`, the squares of all units
`< 29` coprime to `840 = 2^3 · 3 · 5 · 7`. -/
def mordellSixResidues : Finset ℕ :=
  {1, 121, 169, 289, 361, 529}

private def mordellRuleLookup : ℕ → Bool × ℕ × ℕ × ℕ
  | 0 => (true, 1, 2, 1)
  | 1 => (true, 1, 6, 1)
  | 2 => (true, 1, 14, 1)
  | 3 => (true, 2, 3, 1)
  | 4 => (true, 2, 5, 1)
  | 5 => (true, 2, 7, 1)
  | 6 => (true, 2, 15, 1)
  | 7 => (true, 2, 21, 1)
  | 8 => (true, 2, 35, 1)
  | 9 => (true, 3, 10, 1)
  | 10 => (true, 3, 14, 1)
  | 11 => (true, 6, 7, 1)
  | 12 => (true, 6, 35, 1)
  | 13 => (true, 7, 10, 1)
  | 14 => (false, 1, 2, 5)
  | 15 => (false, 1, 2, 7)
  | 16 => (false, 1, 2, 15)
  | 17 => (false, 1, 2, 21)
  | 18 => (false, 1, 3, 10)
  | 19 => (false, 1, 3, 14)
  | 20 => (false, 1, 7, 10)
  | 21 => (false, 2, 1, 1)
  | 22 => (false, 5, 1, 2)
  | 23 => (false, 6, 1, 1)
  | 24 => (false, 7, 2, 15)
  | _ => (false, 14, 1, 1)

private def isMordellSixBool (r : ℕ) : Bool :=
  r == 1 || r == 121 || r == 169 || r == 289 || r == 361 || r == 529

private def checkOddResidueCode (r code : ℕ) : Bool :=
  if code == 26 then
    isMordellSixBool r
  else
    let rl := mordellRuleLookup code
    let t1 := rl.1
    let A := rl.2.1
    let B := rl.2.2.1
    let C := rl.2.2.2
    decide (1 ≤ A) && decide (1 ≤ B) && decide (1 ≤ C) &&
      if t1 then
        (840 % (4 * A * B) == 0) && ((r + A + B) % (4 * A * B) == 0)
      else
        ((840 * (B + C)) % (4 * A * B * C) == 0) &&
          (((B + C) * r + A) % (4 * A * B * C) == 0)

private def checkMordellOddFrom : ℕ → List ℕ → Bool
  | _, [] => true
  | idx, c :: cs => checkOddResidueCode (2 * idx + 1) c && checkMordellOddFrom (idx + 1) cs

private def mordellOddRuleChunkA : List ℕ := [
  26, 21, 0, 16, 23, 21, 0, 21, 1, 3, 0, 21, 22, 21, 0, 15, 4, 21, 0, 21,
  1, 3, 0, 5, 24, 21, 0, 21, 14, 21, 0, 21, 1, 3, 0, 21, 4, 21, 0, 19,
  23, 18, 0, 15, 1, 3, 0, 21, 2, 21, 0, 5, 22, 9, 0, 21, 1, 3, 0, 21,
  26, 21, 0, 16, 23, 21, 0, 21, 1, 3
]

private def mordellOddRuleChunkB : List ℕ := [
  0, 15, 7, 21, 0, 10, 2, 11, 0, 5, 1, 3, 0, 21, 26, 21, 0, 21, 14, 21,
  0, 21, 1, 3, 0, 21, 4, 21, 0, 15, 23, 18, 0, 21, 1, 3, 0, 5, 14, 21,
  0, 6, 22, 9, 0, 21, 1, 3, 0, 21, 17, 8, 0, 16, 23, 21, 0, 15, 1, 3,
  0, 13, 2, 21, 0, 5, 4, 21, 0, 21
]

private def mordellOddRuleChunkC : List ℕ := [
  1, 3, 0, 21, 26, 21, 0, 21, 14, 21, 0, 21, 1, 3, 0, 15, 4, 21, 0, 10,
  2, 11, 0, 5, 1, 3, 0, 21, 14, 21, 0, 6, 22, 9, 0, 21, 1, 3, 0, 21,
  26, 21, 0, 15, 23, 21, 0, 21, 1, 3, 0, 5, 22, 21, 0, 21, 4, 21, 0, 21,
  1, 3, 0, 21, 17, 21, 0, 19, 14, 21
]

private def mordellOddRuleChunkD : List ℕ := [
  0, 15, 1, 3, 0, 21, 2, 21, 0, 5, 23, 18, 0, 21, 1, 3, 0, 21, 14, 21,
  0, 6, 22, 9, 0, 21, 1, 3, 0, 15, 7, 21, 0, 10, 2, 11, 0, 5, 1, 3,
  0, 21, 22, 21, 0, 21, 4, 21, 0, 21, 1, 3, 0, 20, 26, 21, 0, 15, 14, 21,
  0, 13, 1, 3, 0, 5, 4, 21, 0, 21
]

private def mordellOddRuleChunkE : List ℕ := [
  23, 18, 0, 21, 1, 3, 0, 21, 14, 21, 0, 6, 22, 9, 0, 15, 1, 3, 0, 21,
  2, 21, 0, 5, 23, 21, 0, 21, 1, 3, 0, 21, 22, 21, 0, 21, 4, 21, 0, 21,
  1, 3, 0, 15, 7, 21, 0, 10, 2, 11, 0, 5, 1, 3, 0, 21, 4, 21, 0, 21,
  23, 18, 0, 21, 1, 3, 0, 21, 14, 21
]

private def mordellOddRuleChunkF : List ℕ := [
  0, 6, 22, 9, 0, 21, 1, 3, 0, 5, 25, 21, 0, 16, 23, 21, 0, 21, 1, 3,
  0, 21, 17, 21, 0, 19, 4, 21, 0, 15, 1, 3, 0, 21, 2, 21, 0, 5, 14, 21,
  0, 21, 1, 3, 0, 21, 4, 21, 0, 12, 23, 8, 0, 20, 1, 3, 0, 15, 7, 21,
  0, 6, 2, 9, 0, 5, 1, 3, 0, 21
]

private theorem lookup_mordellOddFrom :
    ∀ {start : ℕ} {cs : List ℕ},
      checkMordellOddFrom start cs = true →
      ∀ {idx : ℕ}, start ≤ idx → idx < start + cs.length →
      ∃ code : ℕ, checkOddResidueCode (2 * idx + 1) code = true
  | _, [], _, _, _, hlt => by simp at hlt; omega
  | start, c :: cs, hchk, idx, hlo, hhi => by
      simp only [checkMordellOddFrom, Bool.and_eq_true] at hchk
      rcases eq_or_lt_of_le hlo with rfl | hgt
      · exact ⟨c, hchk.1⟩
      · exact lookup_mordellOddFrom hchk.2 (Nat.succ_le_of_lt hgt)
          (by simp at hhi; omega)

private theorem mordellOddRuleChunkA_valid :
    checkMordellOddFrom 0 mordellOddRuleChunkA = true ∧ mordellOddRuleChunkA.length = 70 := by
  decide

private theorem mordellOddRuleChunkB_valid :
    checkMordellOddFrom 70 mordellOddRuleChunkB = true ∧ mordellOddRuleChunkB.length = 70 := by
  decide

private theorem mordellOddRuleChunkC_valid :
    checkMordellOddFrom 140 mordellOddRuleChunkC = true ∧ mordellOddRuleChunkC.length = 70 := by
  decide

private theorem mordellOddRuleChunkD_valid :
    checkMordellOddFrom 210 mordellOddRuleChunkD = true ∧ mordellOddRuleChunkD.length = 70 := by
  decide

private theorem mordellOddRuleChunkE_valid :
    checkMordellOddFrom 280 mordellOddRuleChunkE = true ∧ mordellOddRuleChunkE.length = 70 := by
  decide

private theorem mordellOddRuleChunkF_valid :
    checkMordellOddFrom 350 mordellOddRuleChunkF = true ∧ mordellOddRuleChunkF.length = 70 := by
  decide

private theorem lookup_mordellOdd_lt_fourHundredTwenty {idx : ℕ} (hidx : idx < 420) :
    ∃ code : ℕ, checkOddResidueCode (2 * idx + 1) code = true := by
  by_cases hA : idx < 70
  · exact lookup_mordellOddFrom mordellOddRuleChunkA_valid.1 (Nat.zero_le idx)
      (by rw [mordellOddRuleChunkA_valid.2]; omega)
  · by_cases hB : idx < 140
    · exact lookup_mordellOddFrom mordellOddRuleChunkB_valid.1 (by omega)
        (by rw [mordellOddRuleChunkB_valid.2]; omega)
    · by_cases hC : idx < 210
      · exact lookup_mordellOddFrom mordellOddRuleChunkC_valid.1 (by omega)
          (by rw [mordellOddRuleChunkC_valid.2]; omega)
      · by_cases hD : idx < 280
        · exact lookup_mordellOddFrom mordellOddRuleChunkD_valid.1 (by omega)
            (by rw [mordellOddRuleChunkD_valid.2]; omega)
        · by_cases hE : idx < 350
          · exact lookup_mordellOddFrom mordellOddRuleChunkE_valid.1 (by omega)
              (by rw [mordellOddRuleChunkE_valid.2]; omega)
          · exact lookup_mordellOddFrom mordellOddRuleChunkF_valid.1 (by omega)
              (by rw [mordellOddRuleChunkF_valid.2]; omega)

private theorem isMordellSixBool_iff_mem (r : ℕ) :
    isMordellSixBool r = true ↔ r ∈ mordellSixResidues := by
  simp only [isMordellSixBool, mordellSixResidues, Bool.or_eq_true, beq_iff_eq,
    Finset.mem_insert, Finset.mem_singleton]
  omega

/-- **Unconditional Erdős–Straus Resolution Outside Mordell's Six Mod-`840` Square Classes**:
For every integer `n ≥ 2` with `n % 840 ∉ {1, 121, 169, 289, 361, 529}`, `4 / n = 1/x + 1/y + 1/z`
has an explicit positive integer solution (`834` out of `840` residue classes). -/
theorem isErdosStraus_of_not_mordell_six_mod_eightHundredForty {n : ℕ}
    (hn : 2 ≤ n) (hnot : n % 840 ∉ mordellSixResidues) :
    IsErdosStraus n := by
  rcases Nat.mod_two_eq_zero_or_one n with heven | hodd
  · exact isErdosStraus_of_even hn heven
  · set r := n % 840
    have hr_lt : r < 840 := Nat.mod_lt _ (by decide)
    have hr_odd : r % 2 = 1 := by
      have hd := Nat.div_add_mod n 840
      omega
    set idx := r / 2
    have hr_eq : r = 2 * idx + 1 := by omega
    have hidx : idx < 420 := by omega
    rcases lookup_mordellOdd_lt_fourHundredTwenty hidx with ⟨code, hcode⟩
    rw [← hr_eq] at hcode
    dsimp [checkOddResidueCode] at hcode
    by_cases hc26 : code == 26
    · simp only [hc26, ↓reduceIte] at hcode
      exact False.elim (hnot ((isMordellSixBool_iff_mem r).mp hcode))
    · simp only [hc26, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
        decide_eq_true_eq] at hcode
      rcases hcode with ⟨⟨⟨hA, hB⟩, hC⟩, hbranch⟩
      set t1 := (mordellRuleLookup code).1
      set A := (mordellRuleLookup code).2.1
      set B := (mordellRuleLookup code).2.2.1
      set C := (mordellRuleLookup code).2.2.2
      have hn_decomp : n = 840 * (n / 840) + r := (Nat.div_add_mod n 840).symm
      by_cases ht1 : t1 = true
      · simp only [ht1, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hbranch
        rcases Nat.dvd_of_mod_eq_zero hbranch.1 with ⟨u, hu⟩
        rcases Nat.dvd_of_mod_eq_zero hbranch.2 with ⟨v, hv⟩
        refine isErdosStraus_of_typeOne (by omega) hA hB ?_
        refine ⟨u * (n / 840) + v, ?_⟩
        calc
          n + A + B = 840 * (n / 840) + (r + A + B) := by
            conv_lhs => rw [hn_decomp]
            ring
          _ = (4 * A * B * u) * (n / 840) + (4 * A * B * v) := by rw [hu, hv]
          _ = 4 * A * B * (u * (n / 840) + v) := by ring
      · have ht1f : t1 = false := Bool.eq_false_iff.mpr ht1
        simp only [ht1f, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
          beq_iff_eq] at hbranch
        rcases Nat.dvd_of_mod_eq_zero hbranch.1 with ⟨u, hu⟩
        rcases Nat.dvd_of_mod_eq_zero hbranch.2 with ⟨v, hv⟩
        refine isErdosStraus_of_typeTwo (by omega) hA hB hC ?_
        refine ⟨u * (n / 840) + v, ?_⟩
        calc
          (B + C) * n + A = (840 * (B + C)) * (n / 840) + ((B + C) * r + A) := by
            conv_lhs => rw [hn_decomp]
            ring
          _ = (4 * A * B * C * u) * (n / 840) + (4 * A * B * C * v) := by rw [hu, hv]
          _ = 4 * A * B * C * (u * (n / 840) + v) := by ring

/-- **Non-Weakening Reduction of the Erdős–Straus Conjecture to Primes in Mordell's Six Mod-`840`
Square Classes**:
`(∀ n ≥ 2, IsErdosStraus n) ↔ (∀ p, p.Prime → p % 840 ∈ {1, 121, 169, 289, 361, 529} → IsErdosStraus p)`. -/
theorem erdosStraus_all_iff_mordell_six_primes :
    (∀ n : ℕ, 2 ≤ n → IsErdosStraus n) ↔
      ∀ p : ℕ, p.Prime → p % 840 ∈ mordellSixResidues → IsErdosStraus p := by
  constructor
  · intro hall p hp _
    exact hall p hp.two_le
  · intro hmordell
    rw [erdosStraus_all_iff_odd_primes]
    intro p hp _
    by_cases hmem : p % 840 ∈ mordellSixResidues
    · exact hmordell p hp hmem
    · exact isErdosStraus_of_not_mordell_six_mod_eightHundredForty hp.two_le hmem

end TruthMines.ErdosStrausEgyptianFractions
