import Mathlib.NumberTheory.SumFourSquares
import TruthMines.PollockPlatonicNumbers.GeometricIdentitiesAndSharpThresholds

/-!
# Quadratic Pair Descent, Cubic-Band Representations, and Single-Fiber Barriers for Pollock's Conjectures

Following G. L. Watson (*J. London Math. Soc.* 27 (1952), 217–224, "Sums of eight values of a cubic
polynomial") and Zarathustra Brady (*J. London Math. Soc.* 93 (2016), 244–272,
`arXiv:1509.04316`, "Sums of seven octahedral numbers"), additive representations by degree-three
Platonic figurate polynomials reduce to quadratic and triangular forms by pairing terms
symmetrically around integer or half-integer centers:

1. **Centered and Twisted Cubic Equivalence Reductions**:
   * `IsSumOfTetrahedral s N ↔ ∃ m : Fin s → ℕ, (∀ i, 1 ≤ m i) ∧ 6 N + ∑ m_i = ∑ m_i^3`;
   * `IsSumOfOctahedral s N ↔ ∃ x : Fin s → ℕ, 3 N = 2 ∑ x_i^3 + ∑ x_i`.

2. **Exact Even-Sum Quadratic and Odd-Sum Triangular Pair Identities**:
   * **Tetrahedral even-sum pair (`tetrahedral_even_pair_quadratic`)**: for `1 ≤ a` and `b ≤ a`,
     `T(a + b - 1) + T(a - b - 1) = a(a^2 - 1)/3 + a · b^2` (using `T_0 = 0` at the boundary
     `b = a`);
   * **Tetrahedral odd-sum pair (`tetrahedral_odd_pair_triangular`)**: for `b ≤ a`,
     `T(a + b) + T(a - 1 - b) = P_a + (2a + 1) · Δ_b` (again using `T_0 = 0` at `b = a`), so
     summing three pairs (`6` tetrahedral numbers) cancels `3 P_a = (2a + 1) Δ_a` into a pure
     multiple `(2a + 1)(Δ_a + Δ_{b_1} + Δ_{b_2} + Δ_{b_3})`;
   * **Octahedral even-sum and odd-sum pairs (`octahedral_even_pair_quadratic`,
     `octahedral_odd_pair_triangular`)**: for `b ≤ a`,
     `O(a + b) + O(a - b) = 2 O_a + 4 a · b^2` and
     `O(a + b + 1) + O(a - b) = (O_{a + 1} + O_a) + 4(2a + 1) · Δ_b`.

3. **Unconditional Lagrange Four-Square Cubic-Band Theorems (`8` Summands) and `7`-Octahedral
   Three-Square Reduction**:
   * Using `Nat.sum_four_squares`, every integer `a · K` (`a ≥ 1`, `a % 3 ≠ 0`) with
     `4((a^2 - 1)/3) ≤ K ≤ 4((a^2 - 1)/3) + a^2` is unconditionally a sum of at most `8`
     tetrahedral numbers (with automatic nonnegativity `b_i ≤ a` from `b_i^2 ≤ M ≤ a^2`), and
     every integer `8 O_a + 4 a · M` (`a ≥ 1`, `M ≤ a^2`) is unconditionally a sum of at most `8`
     octahedral numbers;
   * Specializing one zero-offset pair `2 O_a` to a shifted single summand `O_c` reduces `7`
     octahedral numbers to `O_c + 6 O_a + 4 a (b_1^2 + b_2^2 + b_3^2)`.

4. **Structural Obstructions on Single-Fiber Ansätze vs. Brady's Anisotropic Multi-Fiber Escape**:
   * **Five-tetrahedral single-fiber barriers**: any two-pair plus one-shift (`5`-term) even-sum
     fiber ansatz induces `b_1^2 + b_2^2`, which misses every `M ≡ 3 (mod 4)`, while any two-pair
     plus one-shift odd-sum fiber ansatz induces `Δ_{b_1} + Δ_{b_2}`, which satisfies
     `8(Δ_{b_1} + Δ_{b_2}) + 2 = (2 b_1 + 1)^2 + (2 b_2 + 1)^2` and therefore misses every
     `M ≡ 5 (mod 9)` and `M ≡ 8 (mod 9)` (blocking `2 / 9` of all integers);
   * **Seven-octahedral single-fiber Legendre `7 (mod 8)` barrier vs. Brady's anisotropic
     `(a, a, 2a)` and `(a, a, 3a)` fiber escapes**: the equal-fiber `7`-octahedral ansatz
     `O_c + 6 O_a + 4 a (b_1^2 + b_2^2 + b_3^2)` is blocked whenever `M ≡ 7 (mod 8)`, whereas
     coupling unequal fibers `(a, a, 2a)` yields `O_c + 4 O_a + 2 O_{2a} + 4 a (b_1^2 + b_2^2 + 2 b_3^2)`
     (surjective onto all `8` residue classes modulo `8`, obstructed at `14 mod 16`), and coupling
     `(a, a, 3a)` yields `O_c + 4 O_a + 2 O_{3a} + 4 a (b_1^2 + b_2^2 + 3 b_3^2)` (escaping
     `14 mod 16` as well while relocating `p`-adic anisotropy to `6 mod 9`);
   * **Modulo-`5` quadratic-residue collapse vs. two-summand surjectivity**: both `T_n % 5` and
     `O_n % 5` take values exclusively in `{0, 1, 4}`, yet two summands already cover all `5`
     residue classes modulo `5` and all `9` residue classes modulo `9`.
-/

set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.PollockPlatonicNumbers

/-! ## Section 1: Centered and Twisted Cubic Equivalences -/

/-- Pollock's `s`-tetrahedral representation is equivalent to expressing `6 N + ∑ m_i = ∑ m_i^3`
in `s` positive integers `m_i ≥ 1`. -/
theorem isSumOfTetrahedral_iff_centered_cubes (s N : ℕ) :
    IsSumOfTetrahedral s N ↔
      ∃ m : Fin s → ℕ, (∀ i : Fin s, 1 ≤ m i) ∧
        6 * N + ∑ i : Fin s, m i = ∑ i : Fin s, (m i) ^ 3 := by
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨fun i => x i + 1, fun _ => Nat.succ_le_succ (Nat.zero_le _), ?_⟩
    calc
      6 * (∑ i : Fin s, tetrahedralNumber (x i)) + ∑ i : Fin s, (x i + 1)
          = ∑ i : Fin s, (6 * tetrahedralNumber (x i) + (x i + 1)) := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      _ = ∑ i : Fin s, (x i + 1) ^ 3 :=
          Finset.sum_congr rfl fun i _ => six_mul_tetrahedralNumber_centered (x i)
  · rintro ⟨m, hm, hsum⟩
    refine ⟨fun i => m i - 1, ?_⟩
    have h6 : 6 * (∑ i : Fin s, tetrahedralNumber (m i - 1)) = 6 * N := by
      have hterm : ∀ i : Fin s, 6 * tetrahedralNumber (m i - 1) + m i = (m i) ^ 3 := by
        intro i
        have hi : m i - 1 + 1 = m i := Nat.sub_add_cancel (hm i)
        have hc := six_mul_tetrahedralNumber_centered (m i - 1)
        rwa [hi] at hc
      have htot : 6 * (∑ i : Fin s, tetrahedralNumber (m i - 1)) + ∑ i : Fin s, m i =
          ∑ i : Fin s, (m i) ^ 3 := by
        calc
          6 * (∑ i : Fin s, tetrahedralNumber (m i - 1)) + ∑ i : Fin s, m i
              = ∑ i : Fin s, (6 * tetrahedralNumber (m i - 1) + m i) := by
                  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          _ = ∑ i : Fin s, (m i) ^ 3 := Finset.sum_congr rfl fun i _ => hterm i
      omega
    dsimp
    omega

/-- Pollock's `s`-octahedral representation is equivalent to expressing
`3 N = 2 ∑ x_i^3 + ∑ x_i` in `s` natural numbers `x_i : ℕ`. -/
theorem isSumOfOctahedral_iff_twisted_cubes (s N : ℕ) :
    IsSumOfOctahedral s N ↔
      ∃ x : Fin s → ℕ, 3 * N = 2 * (∑ i : Fin s, (x i) ^ 3) + ∑ i : Fin s, x i := by
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨x, ?_⟩
    calc
      3 * (∑ i : Fin s, octahedralNumber (x i))
          = ∑ i : Fin s, (3 * octahedralNumber (x i)) := by rw [Finset.mul_sum]
      _ = ∑ i : Fin s, (2 * (x i) ^ 3 + x i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [three_mul_octahedralNumber (x i)]
          ring
      _ = 2 * (∑ i : Fin s, (x i) ^ 3) + ∑ i : Fin s, x i := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  · rintro ⟨x, hx⟩
    refine ⟨x, ?_⟩
    have h3 : 3 * (∑ i : Fin s, octahedralNumber (x i)) = 3 * N := by
      calc
        3 * (∑ i : Fin s, octahedralNumber (x i))
            = ∑ i : Fin s, (3 * octahedralNumber (x i)) := by rw [Finset.mul_sum]
        _ = ∑ i : Fin s, (2 * (x i) ^ 3 + x i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [three_mul_octahedralNumber (x i)]
            ring
        _ = 2 * (∑ i : Fin s, (x i) ^ 3) + ∑ i : Fin s, x i := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = 3 * N := hx.symm
    omega

/-! ## Section 2: Watson and Brady Quadratic and Triangular Pair-Descent Identities -/

/-- Lower index `a - 1 - b` (clamped to `0` at the boundary `b = a`, since `T_0 = 0`). -/
def tetrahedralCompanionIndex (a b : ℕ) : ℕ :=
  if b < a then a - 1 - b else 0

theorem three_dvd_mul_sq_sub_one (a : ℕ) : 3 ∣ a * (a ^ 2 - 1) := by
  rcases a with _ | m
  · simp
  · have hsub : (m + 1) ^ 2 - 1 = m * (m + 2) := by
      have : (m + 1) ^ 2 = m * (m + 2) + 1 := by ring
      omega
    rw [hsub]
    have hdiv : 3 * (m / 3) + m % 3 = m := Nat.div_add_mod m 3
    set q := m / 3
    have hr : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
    rcases hr with h | h | h
    · have hm : m = 3 * q := by omega
      refine ⟨(3 * q + 1) * q * (3 * q + 2), ?_⟩
      rw [hm]; ring
    · have hm : m = 3 * q + 1 := by omega
      refine ⟨(3 * q + 2) * (3 * q + 1) * (q + 1), ?_⟩
      rw [hm]; ring
    · have hm : m = 3 * q + 2 := by omega
      refine ⟨(q + 1) * (3 * q + 2) * (3 * q + 4), ?_⟩
      rw [hm]; ring

/-- **Watson Even-Sum Tetrahedral Quadratic Pair Identity**:
For every `1 ≤ a` and `b ≤ a`, pairing `x = a + b - 1` with `y = tetrahedralCompanionIndex a b`
gives `T(x) + T(y) = a(a^2 - 1) / 3 + a · b^2`. -/
theorem tetrahedral_even_pair_quadratic {a b : ℕ} (ha : 1 ≤ a) (hb : b ≤ a) :
    tetrahedralNumber (a + b - 1) + tetrahedralNumber (tetrahedralCompanionIndex a b) =
      a * (a ^ 2 - 1) / 3 + a * b ^ 2 := by
  have hdvd : 3 * (a * (a ^ 2 - 1) / 3) = a * (a ^ 2 - 1) :=
    Nat.mul_div_cancel' (three_dvd_mul_sq_sub_one a)
  rcases Nat.exists_eq_add_of_le' ha with ⟨m, rfl⟩
  have hsq : (m + 1) ^ 2 - 1 = m * (m + 2) := by
    have : (m + 1) ^ 2 = m * (m + 2) + 1 := by ring
    omega
  by_cases hlt : b < m + 1
  · have hcomp : tetrahedralCompanionIndex (m + 1) b = m - b := by
      simp [tetrahedralCompanionIndex, hlt]
    have hx : m + 1 + b - 1 = m + b := by omega
    rw [hcomp, hx]
    have ht1 := six_mul_tetrahedralNumber (m + b)
    have ht2 := six_mul_tetrahedralNumber (m - b)
    rcases Nat.exists_eq_add_of_le (Nat.le_of_lt_succ hlt) with ⟨d, hd⟩
    have hsub : m - b = d := by omega
    rw [hsub] at ht2 ⊢
    have h6 : 6 * (tetrahedralNumber (m + b) + tetrahedralNumber d) =
        6 * ((m + 1) * ((m + 1) ^ 2 - 1) / 3 + (m + 1) * b ^ 2) := by
      have hpoly : (b + d + b) * (b + d + b + 1) * (b + d + b + 2) + d * (d + 1) * (d + 2) =
          2 * ((b + d + 1) * ((b + d) * (b + d + 2))) + 6 * ((b + d + 1) * b ^ 2) := by ring
      have hm_eq : m = b + d := hd
      rw [hm_eq] at ht1 hdvd hsq ⊢
      calc
        6 * (tetrahedralNumber (b + d + b) + tetrahedralNumber d)
            = 6 * tetrahedralNumber (b + d + b) + 6 * tetrahedralNumber d := by ring
        _ = (b + d + b) * (b + d + b + 1) * (b + d + b + 2) + d * (d + 1) * (d + 2) := by
            rw [ht1, ht2]
        _ = 2 * ((b + d + 1) * ((b + d) * (b + d + 2))) + 6 * ((b + d + 1) * b ^ 2) := hpoly
        _ = 2 * ((b + d + 1) * ((b + d + 1) ^ 2 - 1)) + 6 * ((b + d + 1) * b ^ 2) := by rw [hsq]
        _ = 2 * (3 * ((b + d + 1) * ((b + d + 1) ^ 2 - 1) / 3)) + 6 * ((b + d + 1) * b ^ 2) := by
            rw [hdvd]
        _ = 6 * ((b + d + 1) * ((b + d + 1) ^ 2 - 1) / 3 + (b + d + 1) * b ^ 2) := by ring
    omega
  · have hbeq : b = m + 1 := by omega
    subst hbeq
    have hcomp : tetrahedralCompanionIndex (m + 1) (m + 1) = 0 := by
      simp [tetrahedralCompanionIndex]
    have hx : m + 1 + (m + 1) - 1 = 2 * m + 1 := by omega
    rw [hcomp, hx, tetrahedralNumber_zero, Nat.add_zero]
    have ht1 := six_mul_tetrahedralNumber (2 * m + 1)
    have h6 : 6 * tetrahedralNumber (2 * m + 1) =
        6 * ((m + 1) * ((m + 1) ^ 2 - 1) / 3 + (m + 1) * (m + 1) ^ 2) := by
      calc
        6 * tetrahedralNumber (2 * m + 1)
            = (2 * m + 1) * (2 * m + 1 + 1) * (2 * m + 1 + 2) := ht1
        _ = 2 * ((m + 1) * (m * (m + 2))) + 6 * ((m + 1) * (m + 1) ^ 2) := by ring
        _ = 2 * ((m + 1) * ((m + 1) ^ 2 - 1)) + 6 * ((m + 1) * (m + 1) ^ 2) := by rw [hsq]
        _ = 2 * (3 * ((m + 1) * ((m + 1) ^ 2 - 1) / 3)) + 6 * ((m + 1) * (m + 1) ^ 2) := by
            rw [hdvd]
        _ = 6 * ((m + 1) * ((m + 1) ^ 2 - 1) / 3 + (m + 1) * (m + 1) ^ 2) := by ring
    omega

/-- **Watson Odd-Sum Tetrahedral Triangular Pair Identity**:
For every `a : ℕ` and `b ≤ a`, pairing `x = a + b` with `y = tetrahedralCompanionIndex a b` gives
`T(x) + T(y) = P_a + (2a + 1) · Δ_b`. -/
theorem tetrahedral_odd_pair_triangular {a b : ℕ} (hb : b ≤ a) :
    tetrahedralNumber (a + b) + tetrahedralNumber (tetrahedralCompanionIndex a b) =
      squarePyramidalNumber a + (2 * a + 1) * triangularNumber b := by
  have hp := six_mul_squarePyramidalNumber a
  have htr := two_mul_triangularNumber b
  by_cases hlt : b < a
  · rcases Nat.exists_eq_add_of_le' (Nat.one_le_of_lt hlt) with ⟨m, rfl⟩
    have hlt' : b < m + 1 := hlt
    have hcomp : tetrahedralCompanionIndex (m + 1) b = m - b := by
      simp [tetrahedralCompanionIndex, hlt']
    rw [hcomp]
    rcases Nat.exists_eq_add_of_le (Nat.le_of_lt_succ hlt') with ⟨d, hd⟩
    have hsub : m - b = d := by omega
    rw [hsub]
    have ht1 := six_mul_tetrahedralNumber (m + 1 + b)
    have ht2 := six_mul_tetrahedralNumber d
    have h6 : 6 * (tetrahedralNumber (m + 1 + b) + tetrahedralNumber d) =
        6 * (squarePyramidalNumber (m + 1) + (2 * (m + 1) + 1) * triangularNumber b) := by
      rw [hd] at ht1 hp ⊢
      calc
        6 * (tetrahedralNumber (b + d + 1 + b) + tetrahedralNumber d)
            = 6 * tetrahedralNumber (b + d + 1 + b) + 6 * tetrahedralNumber d := by ring
        _ = (b + d + 1 + b) * (b + d + 1 + b + 1) * (b + d + 1 + b + 2) +
              d * (d + 1) * (d + 2) := by rw [ht1, ht2]
        _ = (b + d + 1) * (b + d + 1 + 1) * (2 * (b + d + 1) + 1) +
              3 * (2 * (b + d + 1) + 1) * (b * (b + 1)) := by ring
        _ = 6 * squarePyramidalNumber (b + d + 1) +
              3 * (2 * (b + d + 1) + 1) * (2 * triangularNumber b) := by rw [hp, htr]
        _ = 6 * (squarePyramidalNumber (b + d + 1) +
              (2 * (b + d + 1) + 1) * triangularNumber b) := by ring
    omega
  · have hbeq : b = a := by omega
    subst hbeq
    have hcomp : tetrahedralCompanionIndex b b = 0 := by
      simp [tetrahedralCompanionIndex]
    rw [hcomp, tetrahedralNumber_zero, Nat.add_zero]
    have ht1 := six_mul_tetrahedralNumber (b + b)
    have h6 : 6 * tetrahedralNumber (b + b) =
        6 * (squarePyramidalNumber b + (2 * b + 1) * triangularNumber b) := by
      calc
        6 * tetrahedralNumber (b + b)
            = (b + b) * (b + b + 1) * (b + b + 2) := ht1
        _ = b * (b + 1) * (2 * b + 1) + 3 * (2 * b + 1) * (b * (b + 1)) := by ring
        _ = 6 * squarePyramidalNumber b + 3 * (2 * b + 1) * (2 * triangularNumber b) := by
            rw [hp, htr]
        _ = 6 * (squarePyramidalNumber b + (2 * b + 1) * triangularNumber b) := by ring
    omega

/-- **Six-Tetrahedral Odd-Fiber Divisibility Cancellation**:
Because `3 P_a = (2a + 1) Δ_a`, summing three odd-sum tetrahedral pairs (`6` tetrahedral numbers)
on fiber `a` factors cleanly as `(2a + 1)(Δ_a + Δ_{b_1} + Δ_{b_2} + Δ_{b_3})`. -/
theorem six_tetrahedral_odd_fiber_factorization {a b₁ b₂ b₃ : ℕ}
    (hb₁ : b₁ ≤ a) (hb₂ : b₂ ≤ a) (hb₃ : b₃ ≤ a) :
    (tetrahedralNumber (a + b₁) + tetrahedralNumber (tetrahedralCompanionIndex a b₁)) +
      (tetrahedralNumber (a + b₂) + tetrahedralNumber (tetrahedralCompanionIndex a b₂)) +
      (tetrahedralNumber (a + b₃) + tetrahedralNumber (tetrahedralCompanionIndex a b₃)) =
      (2 * a + 1) * (triangularNumber a + triangularNumber b₁ +
        triangularNumber b₂ + triangularNumber b₃) := by
  rw [tetrahedral_odd_pair_triangular hb₁,
      tetrahedral_odd_pair_triangular hb₂,
      tetrahedral_odd_pair_triangular hb₃]
  have h3 := three_mul_squarePyramidalNumber a
  linarith [show 3 * squarePyramidalNumber a +
      ((2 * a + 1) * triangularNumber b₁ + (2 * a + 1) * triangularNumber b₂ +
        (2 * a + 1) * triangularNumber b₃) =
      (2 * a + 1) * (triangularNumber a + triangularNumber b₁ +
        triangularNumber b₂ + triangularNumber b₃) by
    calc
      3 * squarePyramidalNumber a +
          ((2 * a + 1) * triangularNumber b₁ + (2 * a + 1) * triangularNumber b₂ +
            (2 * a + 1) * triangularNumber b₃)
          = (2 * a + 1) * triangularNumber a +
              ((2 * a + 1) * triangularNumber b₁ + (2 * a + 1) * triangularNumber b₂ +
                (2 * a + 1) * triangularNumber b₃) := by rw [h3]
      _ = (2 * a + 1) * (triangularNumber a + triangularNumber b₁ +
            triangularNumber b₂ + triangularNumber b₃) := by ring]

/-- **Brady Even-Sum Octahedral Quadratic Pair Identity**:
For every `b ≤ a`, `O(a + b) + O(a - b) = 2 O_a + 4 a · b^2`. -/
theorem octahedral_even_pair_quadratic {a b : ℕ} (hb : b ≤ a) :
    octahedralNumber (a + b) + octahedralNumber (a - b) =
      2 * octahedralNumber a + 4 * a * b ^ 2 := by
  rcases Nat.exists_eq_add_of_le hb with ⟨d, rfl⟩
  have hsub : b + d - b = d := Nat.add_sub_cancel_left b d
  rw [hsub]
  have ho1 := three_mul_octahedralNumber (b + d + b)
  have ho2 := three_mul_octahedralNumber d
  have ho0 := three_mul_octahedralNumber (b + d)
  have h3 : 3 * (octahedralNumber (b + d + b) + octahedralNumber d) =
      3 * (2 * octahedralNumber (b + d) + 4 * (b + d) * b ^ 2) := by
    calc
      3 * (octahedralNumber (b + d + b) + octahedralNumber d)
          = 3 * octahedralNumber (b + d + b) + 3 * octahedralNumber d := by ring
      _ = (b + d + b) * (2 * (b + d + b) ^ 2 + 1) + d * (2 * d ^ 2 + 1) := by rw [ho1, ho2]
      _ = 2 * ((b + d) * (2 * (b + d) ^ 2 + 1)) + 12 * (b + d) * b ^ 2 := by ring
      _ = 2 * (3 * octahedralNumber (b + d)) + 12 * (b + d) * b ^ 2 := by rw [ho0]
      _ = 3 * (2 * octahedralNumber (b + d) + 4 * (b + d) * b ^ 2) := by ring
  omega

/-- **Odd-Sum Octahedral Triangular Pair Identity**:
For every `b ≤ a`, `O(a + b + 1) + O(a - b) = (O_{a + 1} + O_a) + 4(2a + 1) · Δ_b`. -/
theorem octahedral_odd_pair_triangular {a b : ℕ} (hb : b ≤ a) :
    octahedralNumber (a + b + 1) + octahedralNumber (a - b) =
      octahedralNumber (a + 1) + octahedralNumber a + 4 * (2 * a + 1) * triangularNumber b := by
  rcases Nat.exists_eq_add_of_le hb with ⟨d, rfl⟩
  have hsub : b + d - b = d := Nat.add_sub_cancel_left b d
  rw [hsub]
  have ho1 := three_mul_octahedralNumber (b + d + b + 1)
  have ho2 := three_mul_octahedralNumber d
  have hoa1 := three_mul_octahedralNumber (b + d + 1)
  have hoa0 := three_mul_octahedralNumber (b + d)
  have htr := two_mul_triangularNumber b
  have h3 : 3 * (octahedralNumber (b + d + b + 1) + octahedralNumber d) =
      3 * (octahedralNumber (b + d + 1) + octahedralNumber (b + d) +
        4 * (2 * (b + d) + 1) * triangularNumber b) := by
    calc
      3 * (octahedralNumber (b + d + b + 1) + octahedralNumber d)
          = 3 * octahedralNumber (b + d + b + 1) + 3 * octahedralNumber d := by ring
      _ = (b + d + b + 1) * (2 * (b + d + b + 1) ^ 2 + 1) + d * (2 * d ^ 2 + 1) := by
          rw [ho1, ho2]
      _ = (b + d + 1) * (2 * (b + d + 1) ^ 2 + 1) + (b + d) * (2 * (b + d) ^ 2 + 1) +
            6 * (2 * (b + d) + 1) * (b * (b + 1)) := by ring
      _ = 3 * octahedralNumber (b + d + 1) + 3 * octahedralNumber (b + d) +
            6 * (2 * (b + d) + 1) * (2 * triangularNumber b) := by rw [hoa1, hoa0, htr]
      _ = 3 * (octahedralNumber (b + d + 1) + octahedralNumber (b + d) +
            4 * (2 * (b + d) + 1) * triangularNumber b) := by ring
  omega

/-! ## Section 3: Unconditional Lagrange Four-Square Cubic-Band Theorems and `7`-Octahedral Reduction -/

theorem le_of_sq_le_sq {b a : ℕ} (h : b ^ 2 ≤ a ^ 2) : b ≤ a := by
  by_contra hgt
  have hab : a + 1 ≤ b := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
  have hsq : (a + 1) ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left hab 2
  nlinarith

/-- **Unconditional Watson Eight-Tetrahedral Cubic-Band Theorem**:
For every `a ≥ 1` with `3 ∣ (a^2 - 1)` (i.e. `a % 3 ≠ 0`) and every `K` in the quadratic band
`4((a^2 - 1) / 3) ≤ K ≤ 4((a^2 - 1) / 3) + a^2`, the multiple `a · K` is unconditionally a sum of
at most `8` tetrahedral numbers. -/
theorem isSumOfTetrahedral_eight_of_cubic_band {a K : ℕ}
    (ha : 1 ≤ a) (ha3 : 3 ∣ a ^ 2 - 1)
    (hlo : 4 * ((a ^ 2 - 1) / 3) ≤ K) (hhi : K ≤ 4 * ((a ^ 2 - 1) / 3) + a ^ 2) :
    IsSumOfTetrahedral 8 (a * K) := by
  set M := K - 4 * ((a ^ 2 - 1) / 3)
  have hM_le : M ≤ a ^ 2 := by omega
  have hK_eq : K = 4 * ((a ^ 2 - 1) / 3) + M := by omega
  rcases Nat.sum_four_squares M with ⟨b₁, b₂, b₃, b₄, hb⟩
  have hb₁ : b₁ ≤ a := le_of_sq_le_sq (by linarith [sq_nonneg b₂, sq_nonneg b₃, sq_nonneg b₄])
  have hb₂ : b₂ ≤ a := le_of_sq_le_sq (by linarith [sq_nonneg b₁, sq_nonneg b₃, sq_nonneg b₄])
  have hb₃ : b₃ ≤ a := le_of_sq_le_sq (by linarith [sq_nonneg b₁, sq_nonneg b₂, sq_nonneg b₄])
  have hb₄ : b₄ ≤ a := le_of_sq_le_sq (by linarith [sq_nonneg b₁, sq_nonneg b₂, sq_nonneg b₃])
  have hbase : a * (a ^ 2 - 1) / 3 = a * ((a ^ 2 - 1) / 3) :=
    Nat.mul_div_assoc a ha3
  refine ⟨![a + b₁ - 1, tetrahedralCompanionIndex a b₁,
            a + b₂ - 1, tetrahedralCompanionIndex a b₂,
            a + b₃ - 1, tetrahedralCompanionIndex a b₃,
            a + b₄ - 1, tetrahedralCompanionIndex a b₄], ?_⟩
  have hp₁ := tetrahedral_even_pair_quadratic ha hb₁
  have hp₂ := tetrahedral_even_pair_quadratic ha hb₂
  have hp₃ := tetrahedral_even_pair_quadratic ha hb₃
  have hp₄ := tetrahedral_even_pair_quadratic ha hb₄
  have hsum8 : ∀ f : Fin 8 → ℕ,
      (∑ i : Fin 8, f i) = (f 0 + f 1) + (f 2 + f 3) + (f 4 + f 5) + (f 6 + f 7) := by
    intro f
    rw [Fin.sum_univ_eight]
    ring
  rw [hsum8]
  dsimp
  rw [hp₁, hp₂, hp₃, hp₄, hbase, hK_eq, ← hb]
  ring

/-- **Unconditional Eight-Octahedral Cubic-Band Theorem**:
For every `a : ℕ` and every `M ≤ a^2`, `8 O_a + 4 a · M` is unconditionally a sum of at most `8`
octahedral numbers (via Lagrange's four-square theorem with automatic nonnegativity `b_i ≤ a`). -/
theorem isSumOfOctahedral_eight_of_cubic_band {a M : ℕ} (hM : M ≤ a ^ 2) :
    IsSumOfOctahedral 8 (8 * octahedralNumber a + 4 * a * M) := by
  rcases Nat.sum_four_squares M with ⟨b₁, b₂, b₃, b₄, hb⟩
  have hb₁ : b₁ ≤ a := le_of_sq_le_sq (by linarith [sq_nonneg b₂, sq_nonneg b₃, sq_nonneg b₄])
  have hb₂ : b₂ ≤ a := le_of_sq_le_sq (by linarith [sq_nonneg b₁, sq_nonneg b₃, sq_nonneg b₄])
  have hb₃ : b₃ ≤ a := le_of_sq_le_sq (by linarith [sq_nonneg b₁, sq_nonneg b₂, sq_nonneg b₄])
  have hb₄ : b₄ ≤ a := le_of_sq_le_sq (by linarith [sq_nonneg b₁, sq_nonneg b₂, sq_nonneg b₃])
  refine ⟨![a + b₁, a - b₁, a + b₂, a - b₂, a + b₃, a - b₃, a + b₄, a - b₄], ?_⟩
  have hp₁ := octahedral_even_pair_quadratic hb₁
  have hp₂ := octahedral_even_pair_quadratic hb₂
  have hp₃ := octahedral_even_pair_quadratic hb₃
  have hp₄ := octahedral_even_pair_quadratic hb₄
  have hsum8 : ∀ f : Fin 8 → ℕ,
      (∑ i : Fin 8, f i) = (f 0 + f 1) + (f 2 + f 3) + (f 4 + f 5) + (f 6 + f 7) := by
    intro f
    rw [Fin.sum_univ_eight]
    ring
  rw [hsum8]
  dsimp
  rw [hp₁, hp₂, hp₃, hp₄, ← hb]
  ring

/-- **Single-Fiber `7`-Octahedral Three-Square Reduction**:
Whenever `M = b_1^2 + b_2^2 + b_3^2 ≤ a^2`, `O_c + 6 O_a + 4 a · M` is a sum of `7` octahedral
numbers. -/
theorem isSumOfOctahedral_seven_of_three_squares {a c M b₁ b₂ b₃ : ℕ}
    (hM : M ≤ a ^ 2) (hb : b₁ ^ 2 + b₂ ^ 2 + b₃ ^ 2 = M) :
    IsSumOfOctahedral 7 (octahedralNumber c + 6 * octahedralNumber a + 4 * a * M) := by
  have hb₁ : b₁ ≤ a := le_of_sq_le_sq (by linarith [sq_nonneg b₂, sq_nonneg b₃])
  have hb₂ : b₂ ≤ a := le_of_sq_le_sq (by linarith [sq_nonneg b₁, sq_nonneg b₃])
  have hb₃ : b₃ ≤ a := le_of_sq_le_sq (by linarith [sq_nonneg b₁, sq_nonneg b₂])
  refine ⟨![c, a + b₁, a - b₁, a + b₂, a - b₂, a + b₃, a - b₃], ?_⟩
  have hp₁ := octahedral_even_pair_quadratic hb₁
  have hp₂ := octahedral_even_pair_quadratic hb₂
  have hp₃ := octahedral_even_pair_quadratic hb₃
  have hsum7 : ∀ f : Fin 7 → ℕ,
      (∑ i : Fin 7, f i) = f 0 + (f 1 + f 2) + (f 3 + f 4) + (f 5 + f 6) := by
    intro f
    rw [Fin.sum_univ_seven]
    ring
  rw [hsum7]
  dsimp
  rw [hp₁, hp₂, hp₃, ← hb]
  ring

/-! ## Section 4: Single-Fiber Quadratic/Triangular Barriers, Anisotropic Escapes, and Mod-`5` Collapse -/

/-- **Five-Tetrahedral Even-Fiber `3 (mod 4)` Obstruction**:
In any two-pair even-sum `5`-tetrahedral ansatz `T_c + 2(a(a^2 - 1)/3) + a(b_1^2 + b_2^2)`, the
quadratic offset `M = b_1^2 + b_2^2` can never satisfy `M % 4 = 3`. -/
theorem not_two_squares_of_mod_four_eq_three {M : ℕ} (hM : M % 4 = 3) :
    ¬ ∃ b₁ b₂ : ℕ, b₁ ^ 2 + b₂ ^ 2 = M := by
  rintro ⟨b₁, b₂, rfl⟩
  have h1 : (b₁ ^ 2) % 4 = 0 ∨ (b₁ ^ 2) % 4 = 1 := by
    have : b₁ % 2 = 0 ∨ b₁ % 2 = 1 := by omega
    rcases this with h | h
    · left
      have hb : b₁ = 2 * (b₁ / 2) := by omega
      rw [hb]
      have : (2 * (b₁ / 2)) ^ 2 = 4 * (b₁ / 2) ^ 2 := by ring
      rw [this, Nat.mul_mod_right]
    · right
      have hb : b₁ = 2 * (b₁ / 2) + 1 := by omega
      rw [hb]
      have : (2 * (b₁ / 2) + 1) ^ 2 = 4 * ((b₁ / 2) ^ 2 + b₁ / 2) + 1 := by ring
      rw [this]; omega
  have h2 : (b₂ ^ 2) % 4 = 0 ∨ (b₂ ^ 2) % 4 = 1 := by
    have : b₂ % 2 = 0 ∨ b₂ % 2 = 1 := by omega
    rcases this with h | h
    · left
      have hb : b₂ = 2 * (b₂ / 2) := by omega
      rw [hb]
      have : (2 * (b₂ / 2)) ^ 2 = 4 * (b₂ / 2) ^ 2 := by ring
      rw [this, Nat.mul_mod_right]
    · right
      have hb : b₂ = 2 * (b₂ / 2) + 1 := by omega
      rw [hb]
      have : (2 * (b₂ / 2) + 1) ^ 2 = 4 * ((b₂ / 2) ^ 2 + b₂ / 2) + 1 := by ring
      rw [this]; omega
  omega

/-- Exact odd-square completion for sums of two triangular numbers:
`8(Δ_{b_1} + Δ_{b_2}) + 2 = (2 b_1 + 1)^2 + (2 b_2 + 1)^2`. -/
theorem eight_mul_two_triangular_add_two (b₁ b₂ : ℕ) :
    8 * (triangularNumber b₁ + triangularNumber b₂) + 2 =
      (2 * b₁ + 1) ^ 2 + (2 * b₂ + 1) ^ 2 := by
  have h1 := two_mul_triangularNumber b₁
  have h2 := two_mul_triangularNumber b₂
  linarith [show 8 * (triangularNumber b₁ + triangularNumber b₂) + 2 =
      4 * (2 * triangularNumber b₁) + 4 * (2 * triangularNumber b₂) + 2 by ring,
    show 4 * (b₁ * (b₁ + 1)) + 4 * (b₂ * (b₂ + 1)) + 2 =
      (2 * b₁ + 1) ^ 2 + (2 * b₂ + 1) ^ 2 by ring]

/-- **Five-Tetrahedral Odd-Fiber `5, 8 (mod 9)` Triangular Obstruction**:
In any two-pair odd-sum `5`-tetrahedral ansatz `T_c + 2 P_a + (2a + 1)(Δ_{b_1} + Δ_{b_2})`, no
integer `M` with `M % 9 = 5` or `M % 9 = 8` is representable as `Δ_{b_1} + Δ_{b_2}` (because
`8 M + 2 ≡ 3` or `6 (mod 9)`, whereas `u^2 + v^2 ≡ 0 (mod 3) ⟹ 9 ∣ u^2 + v^2`). -/
theorem not_two_triangular_of_mod_nine {M : ℕ} (hM : M % 9 = 5 ∨ M % 9 = 8) :
    ¬ ∃ b₁ b₂ : ℕ, triangularNumber b₁ + triangularNumber b₂ = M := by
  rintro ⟨b₁, b₂, rfl⟩
  have hsq := eight_mul_two_triangular_add_two b₁ b₂
  set u := (2 * b₁ + 1) % 9
  set v := (2 * b₂ + 1) % 9
  have hu : u < 9 := Nat.mod_lt _ (by decide)
  have hv : v < 9 := Nat.mod_lt _ (by decide)
  have hmod9 : ((2 * b₁ + 1) ^ 2 + (2 * b₂ + 1) ^ 2) % 9 = (u ^ 2 + v ^ 2) % 9 := by
    rw [Nat.add_mod, Nat.pow_mod (2 * b₁ + 1), Nat.pow_mod (2 * b₂ + 1), ← Nat.add_mod]
  have htarget : ((2 * b₁ + 1) ^ 2 + (2 * b₂ + 1) ^ 2) % 9 = 6 ∨
      ((2 * b₁ + 1) ^ 2 + (2 * b₂ + 1) ^ 2) % 9 = 3 := by
    rw [← hsq]
    omega
  rw [hmod9] at htarget
  interval_cases u <;> interval_cases v <;> omega

/-- **Seven-Octahedral Equal-Fiber Legendre `7 (mod 8)` Obstruction**:
The equal-fiber `7`-octahedral reduction `O_c + 6 O_a + 4 a(b_1^2 + b_2^2 + b_3^2)` is
unconditionally blocked whenever `M % 8 = 7`. -/
theorem not_three_squares_of_mod_eight_eq_seven {M : ℕ} (hM : M % 8 = 7) :
    ¬ ∃ b₁ b₂ b₃ : ℕ, b₁ ^ 2 + b₂ ^ 2 + b₃ ^ 2 = M := by
  rintro ⟨b₁, b₂, b₃, rfl⟩
  set u := b₁ % 8
  set v := b₂ % 8
  set w := b₃ % 8
  have hu : u < 8 := Nat.mod_lt _ (by decide)
  have hv : v < 8 := Nat.mod_lt _ (by decide)
  have hw : w < 8 := Nat.mod_lt _ (by decide)
  have hmod8 : (b₁ ^ 2 + b₂ ^ 2 + b₃ ^ 2) % 8 = (u ^ 2 + v ^ 2 + w ^ 2) % 8 := by
    have h1 : (b₁ ^ 2) % 8 = (u ^ 2) % 8 := Nat.pow_mod b₁ 2 8
    have h2 : (b₂ ^ 2) % 8 = (v ^ 2) % 8 := Nat.pow_mod b₂ 2 8
    have h3 : (b₃ ^ 2) % 8 = (w ^ 2) % 8 := Nat.pow_mod b₃ 2 8
    omega
  rw [hmod8] at hM
  have hsq8 : ∀ z : ℕ, z < 8 → (z ^ 2) % 8 = 0 ∨ (z ^ 2) % 8 = 1 ∨ (z ^ 2) % 8 = 4 := by
    intro z hz
    interval_cases z <;> decide
  rcases hsq8 u hu with hu' | hu' | hu' <;>
    rcases hsq8 v hv with hv' | hv' | hv' <;>
    rcases hsq8 w hw with hw' | hw' | hw' <;>
    omega

/-- **Brady's Anisotropic `(a, a, 2a)` Three-Fiber `7`-Octahedral Reduction and Mod-`8` Escape**:
Coupling unequal fibers `(a, a, 2a)` yields
`O_c + 4 O_a + 2 O_{2a} + 4 a (b_1^2 + b_2^2 + 2 b_3^2)`, whose ternary quadratic kernel
`b_1^2 + b_2^2 + 2 b_3^2` surjects onto all `8` residue classes modulo `8` (escaping `7 mod 8`)
while failing at `14 (mod 16)`. -/
theorem isSumOfOctahedral_seven_of_anisotropic_one_one_two {a c b₁ b₂ b₃ : ℕ}
    (hb₁ : b₁ ≤ a) (hb₂ : b₂ ≤ a) (hb₃ : b₃ ≤ 2 * a) :
    IsSumOfOctahedral 7
      (octahedralNumber c + 4 * octahedralNumber a + 2 * octahedralNumber (2 * a) +
        4 * a * (b₁ ^ 2 + b₂ ^ 2 + 2 * b₃ ^ 2)) := by
  refine ⟨![c, a + b₁, a - b₁, a + b₂, a - b₂, 2 * a + b₃, 2 * a - b₃], ?_⟩
  have hp₁ := octahedral_even_pair_quadratic hb₁
  have hp₂ := octahedral_even_pair_quadratic hb₂
  have hp₃ := octahedral_even_pair_quadratic hb₃
  have hsum7 : ∀ f : Fin 7 → ℕ,
      (∑ i : Fin 7, f i) = f 0 + (f 1 + f 2) + (f 3 + f 4) + (f 5 + f 6) := by
    intro f
    rw [Fin.sum_univ_seven]
    ring
  rw [hsum7]
  dsimp
  rw [hp₁, hp₂, hp₃]
  ring

theorem anisotropic_one_one_two_mod_eight_surjective (Q : ℕ) :
    ∃ b₁ b₂ b₃ : ℕ, (b₁ ^ 2 + b₂ ^ 2 + 2 * b₃ ^ 2) % 8 = Q % 8 := by
  set r := Q % 8
  have hr : r < 8 := Nat.mod_lt _ (by decide)
  interval_cases r
  · exact ⟨0, 0, 0, by decide⟩
  · exact ⟨1, 0, 0, by decide⟩
  · exact ⟨0, 0, 1, by decide⟩
  · exact ⟨1, 0, 1, by decide⟩
  · exact ⟨2, 0, 0, by decide⟩
  · exact ⟨2, 1, 0, by decide⟩
  · exact ⟨2, 0, 1, by decide⟩
  · exact ⟨2, 1, 1, by decide⟩

theorem not_anisotropic_one_one_two_mod_sixteen_eq_fourteen {M : ℕ} (hM : M % 16 = 14) :
    ¬ ∃ b₁ b₂ b₃ : ℕ, b₁ ^ 2 + b₂ ^ 2 + 2 * b₃ ^ 2 = M := by
  rintro ⟨b₁, b₂, b₃, rfl⟩
  have hsq16 : ∀ z : ℕ,
      (z ^ 2) % 16 = 0 ∨ (z ^ 2) % 16 = 1 ∨ (z ^ 2) % 16 = 4 ∨ (z ^ 2) % 16 = 9 := by
    intro z
    set r := z % 16
    have hr : r < 16 := Nat.mod_lt _ (by decide)
    have hpow : (z ^ 2) % 16 = (r ^ 2) % 16 := Nat.pow_mod z 2 16
    rw [hpow]
    interval_cases r <;> decide
  rcases hsq16 b₁ with h1 | h1 | h1 | h1 <;>
    rcases hsq16 b₂ with h2 | h2 | h2 | h2 <;>
    rcases hsq16 b₃ with h3 | h3 | h3 | h3 <;>
    omega

/-- **Anisotropic `(a, a, 3a)` Three-Fiber `7`-Octahedral Escape of `14 (mod 16)` and Mod-`9`
Relocation**: coupling `(a, a, 3a)` induces `b_1^2 + b_2^2 + 3 b_3^2`, which surjects onto all
`16` residue classes modulo `16` while relocating finite-place anisotropy to `M % 9 = 6`. -/
theorem isSumOfOctahedral_seven_of_anisotropic_one_one_three {a c b₁ b₂ b₃ : ℕ}
    (hb₁ : b₁ ≤ a) (hb₂ : b₂ ≤ a) (hb₃ : b₃ ≤ 3 * a) :
    IsSumOfOctahedral 7
      (octahedralNumber c + 4 * octahedralNumber a + 2 * octahedralNumber (3 * a) +
        4 * a * (b₁ ^ 2 + b₂ ^ 2 + 3 * b₃ ^ 2)) := by
  refine ⟨![c, a + b₁, a - b₁, a + b₂, a - b₂, 3 * a + b₃, 3 * a - b₃], ?_⟩
  have hp₁ := octahedral_even_pair_quadratic hb₁
  have hp₂ := octahedral_even_pair_quadratic hb₂
  have hp₃ := octahedral_even_pair_quadratic hb₃
  have hsum7 : ∀ f : Fin 7 → ℕ,
      (∑ i : Fin 7, f i) = f 0 + (f 1 + f 2) + (f 3 + f 4) + (f 5 + f 6) := by
    intro f
    rw [Fin.sum_univ_seven]
    ring
  rw [hsum7]
  dsimp
  rw [hp₁, hp₂, hp₃]
  ring

theorem anisotropic_one_one_three_mod_sixteen_surjective (Q : ℕ) :
    ∃ b₁ b₂ b₃ : ℕ, (b₁ ^ 2 + b₂ ^ 2 + 3 * b₃ ^ 2) % 16 = Q % 16 := by
  set r := Q % 16
  have hr : r < 16 := Nat.mod_lt _ (by decide)
  interval_cases r
  · exact ⟨0, 0, 0, by decide⟩
  · exact ⟨1, 0, 0, by decide⟩
  · exact ⟨1, 1, 0, by decide⟩
  · exact ⟨0, 0, 1, by decide⟩
  · exact ⟨2, 0, 0, by decide⟩
  · exact ⟨2, 1, 0, by decide⟩
  · exact ⟨1, 3, 2, by decide⟩
  · exact ⟨2, 0, 1, by decide⟩
  · exact ⟨2, 2, 0, by decide⟩
  · exact ⟨3, 0, 0, by decide⟩
  · exact ⟨3, 1, 0, by decide⟩
  · exact ⟨2, 2, 1, by decide⟩
  · exact ⟨0, 0, 2, by decide⟩
  · exact ⟨3, 2, 0, by decide⟩
  · exact ⟨1, 1, 2, by decide⟩
  · exact ⟨2, 0, 3, by decide⟩

theorem not_anisotropic_one_one_three_mod_nine_eq_six {M : ℕ} (hM : M % 9 = 6) :
    ¬ ∃ b₁ b₂ b₃ : ℕ, b₁ ^ 2 + b₂ ^ 2 + 3 * b₃ ^ 2 = M := by
  rintro ⟨b₁, b₂, b₃, rfl⟩
  have hsq9 : ∀ z : ℕ,
      (z ^ 2) % 9 = 0 ∨ (z ^ 2) % 9 = 1 ∨ (z ^ 2) % 9 = 4 ∨ (z ^ 2) % 9 = 7 := by
    intro z
    set r := z % 9
    have hr : r < 9 := Nat.mod_lt _ (by decide)
    have hpow : (z ^ 2) % 9 = (r ^ 2) % 9 := Nat.pow_mod z 2 9
    rw [hpow]
    interval_cases r <;> decide
  rcases hsq9 b₁ with h1 | h1 | h1 | h1 <;>
    rcases hsq9 b₂ with h2 | h2 | h2 | h2 <;>
    rcases hsq9 b₃ with h3 | h3 | h3 | h3 <;>
    omega

/-- **Modulo-`5` Quadratic-Residue Collapse vs. Two-Summand Surjectivity**:
Both `T_n % 5` and `O_n % 5` take values only in `{0, 1, 4}` (missing `2` and `3` for one summand),
whereas two summands cover all `5` residue classes modulo `5`. -/
theorem tetrahedralNumber_mod_five_in_quadratic_residues (n : ℕ) :
    tetrahedralNumber n % 5 = 0 ∨ tetrahedralNumber n % 5 = 1 ∨ tetrahedralNumber n % 5 = 4 := by
  have h6 := six_mul_tetrahedralNumber n
  set r := n % 5
  have hr : r < 5 := Nat.mod_lt _ (by decide)
  have hmod : (6 * tetrahedralNumber n) % 5 = (r * (r + 1) * (r + 2)) % 5 := by
    have : (n * (n + 1) * (n + 2)) % 5 = (r * (r + 1) * (r + 2)) % 5 := by
      have hn : n = 5 * (n / 5) + r := (Nat.div_add_mod n 5).symm
      rw [hn]
      have hpoly : (5 * (n / 5) + r) * (5 * (n / 5) + r + 1) * (5 * (n / 5) + r + 2) =
          5 * ((n / 5) * (25 * (n / 5) ^ 2 + 15 * (n / 5) * r + 15 * (n / 5) +
            3 * r ^ 2 + 6 * r + 2)) + r * (r + 1) * (r + 2) := by ring
      rw [hpoly]; omega
    rw [h6, this]
  have h6mod : (6 * tetrahedralNumber n) % 5 = tetrahedralNumber n % 5 := by omega
  rw [h6mod] at hmod
  rw [hmod]
  interval_cases r <;> decide

theorem octahedralNumber_mod_five_in_quadratic_residues (n : ℕ) :
    octahedralNumber n % 5 = 0 ∨ octahedralNumber n % 5 = 1 ∨ octahedralNumber n % 5 = 4 := by
  have h3 := three_mul_octahedralNumber n
  set r := n % 5
  have hr : r < 5 := Nat.mod_lt _ (by decide)
  have hmod : (3 * octahedralNumber n) % 5 = (r * (2 * r ^ 2 + 1)) % 5 := by
    have : (n * (2 * n ^ 2 + 1)) % 5 = (r * (2 * r ^ 2 + 1)) % 5 := by
      have hn : n = 5 * (n / 5) + r := (Nat.div_add_mod n 5).symm
      rw [hn]
      have hpoly : (5 * (n / 5) + r) * (2 * (5 * (n / 5) + r) ^ 2 + 1) =
          5 * ((n / 5) * (50 * (n / 5) ^ 2 + 30 * (n / 5) * r + 6 * r ^ 2 + 1)) +
            r * (2 * r ^ 2 + 1) := by ring
      rw [hpoly]; omega
    rw [h3, this]
  interval_cases r <;> omega

theorem two_tetrahedral_mod_five_surjective (Q : ℕ) :
    ∃ x y : ℕ, (tetrahedralNumber x + tetrahedralNumber y) % 5 = Q % 5 := by
  set r := Q % 5
  have hr : r < 5 := Nat.mod_lt _ (by decide)
  interval_cases r
  · exact ⟨0, 0, by decide⟩
  · exact ⟨1, 0, by decide⟩
  · exact ⟨1, 1, by decide⟩
  · exact ⟨2, 2, by decide⟩
  · exact ⟨2, 0, by decide⟩

theorem two_octahedral_mod_five_surjective (Q : ℕ) :
    ∃ x y : ℕ, (octahedralNumber x + octahedralNumber y) % 5 = Q % 5 := by
  set r := Q % 5
  have hr : r < 5 := Nat.mod_lt _ (by decide)
  interval_cases r
  · exact ⟨0, 0, by decide⟩
  · exact ⟨1, 0, by decide⟩
  · exact ⟨1, 1, by decide⟩
  · exact ⟨3, 3, by decide⟩
  · exact ⟨3, 0, by decide⟩

end TruthMines.PollockPlatonicNumbers
