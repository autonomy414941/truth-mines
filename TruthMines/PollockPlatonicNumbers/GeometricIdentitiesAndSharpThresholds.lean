import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Platonic Figurate Polyhedral Identities and Sharp Lower-Bound Thresholds for Pollock's Conjectures

In 1850 (*Abstracts of the Papers Communicated to the Royal Society of London* 5, 922–924),
Sir Frederick Pollock proposed five additive-basis conjectures extending Fermat's polygonal number
theorem to the figurate numbers associated with the five Platonic solids:
* **Tetrahedron** (`T_n = n(n + 1)(n + 2) / 6`): every natural number is a sum of at most `5`
  tetrahedral numbers (**open**; Watson 1952 proved `8` suffice).
* **Octahedron** (`O_n = n(2n^2 + 1) / 3`): every natural number is a sum of at most `7`
  octahedral numbers (**open**; Brady 2016 proved `7` suffice for `N > exp(exp(107))`).
* **Cube** (`C_n = n^3`): every natural number is a sum of at most `9` cubes (Wieferich 1909,
  Kempner 1912).
* **Icosahedron** (`I_n = n(5n^2 - 5n + 2) / 2`): Pollock conjectured `13`, refuted at `N = 95`,
  which requires `15` icosahedral numbers.
* **Dodecahedron** (`D_n = n(3n - 1)(3n - 2) / 2`): Pollock conjectured `21`, refuted at `N = 79`,
  which requires `22` dodecahedral numbers.

This module develops the unified exact integer algebra of the Platonic polyhedral sequences,
proves their geometric `h*`-vector and polyhedral gluing decompositions into tetrahedral and
square-pyramidal numbers, establishes additive transfer bounds across Platonic families, and gives
pure-kernel proofs (without `native_decide`) of:
1. the sharp tetrahedral lower bound `g(T) ≥ 5` at `N = 17` (and `N = 27`);
2. the sharp octahedral lower bound `g(O) ≥ 7` both at the minimal exception `N = 17` and at the
   conjectural largest six-octahedral exception `N = 309`;
3. exact refutations of Pollock's original icosahedral bound `13` (and `14`) at `N = 95` and
   Pollock's original dodecahedral bound `21` at `N = 79`, together with explicit `15`-icosahedral
   and `22`-dodecahedral decompositions matching the sharp thresholds.
-/

set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.PollockPlatonicNumbers

/-! ## Section 1: Platonic Figurate Sequences and Exact Cleared-Denominator Identities -/

/-- The `n`-th triangular number `n(n + 1) / 2` (`n = 0` gives `0`). -/
def triangularNumber (n : ℕ) : ℕ :=
  n * (n + 1) / 2

/-- The `n`-th square pyramidal number `n(n + 1)(2n + 1) / 6` (`n = 0` gives `0`). -/
def squarePyramidalNumber (n : ℕ) : ℕ :=
  n * (n + 1) * (2 * n + 1) / 6

/-- The `n`-th tetrahedral number `T_n = n(n + 1)(n + 2) / 6` (`T_0 = 0, T_1 = 1, T_2 = 4, ...`). -/
def tetrahedralNumber (n : ℕ) : ℕ :=
  n * (n + 1) * (n + 2) / 6

/-- The `n`-th octahedral number `O_n = n(2n^2 + 1) / 3` (`O_0 = 0, O_1 = 1, O_2 = 6, O_3 = 19`). -/
def octahedralNumber (n : ℕ) : ℕ :=
  n * (2 * n ^ 2 + 1) / 3

/-- The `n`-th icosahedral number `I_n = n(5n(n - 1) + 2) / 2`, agreeing with
`n(5n^2 - 5n + 2) / 2` for all `n ≥ 1` and satisfying `I_0 = 0`. -/
def icosahedralNumber (n : ℕ) : ℕ :=
  n * (5 * n * (n - 1) + 2) / 2

/-- The `n`-th dodecahedral number `D_n = n(3n - 1)(3n - 2) / 2`, satisfying `D_0 = 0, D_1 = 1,
D_2 = 20, D_3 = 84`. -/
def dodecahedralNumber (n : ℕ) : ℕ :=
  n * (3 * n - 1) * (3 * n - 2) / 2

/-- Additive representation predicate: `N` is a sum of `s` values of `f` (allowing `f 0 = 0` so
that `s` summands represent "at most `s` positive values" whenever `f 0 = 0`). -/
def IsSumOfSeq (f : ℕ → ℕ) (s N : ℕ) : Prop :=
  ∃ x : Fin s → ℕ, (∑ i : Fin s, f (x i)) = N

/-- `N` is a sum of at most `s` tetrahedral numbers. -/
def IsSumOfTetrahedral (s N : ℕ) : Prop :=
  IsSumOfSeq tetrahedralNumber s N

/-- `N` is a sum of at most `s` octahedral numbers. -/
def IsSumOfOctahedral (s N : ℕ) : Prop :=
  IsSumOfSeq octahedralNumber s N

/-- `N` is a sum of at most `s` icosahedral numbers. -/
def IsSumOfIcosahedral (s N : ℕ) : Prop :=
  IsSumOfSeq icosahedralNumber s N

/-- `N` is a sum of at most `s` dodecahedral numbers. -/
def IsSumOfDodecahedral (s N : ℕ) : Prop :=
  IsSumOfSeq dodecahedralNumber s N

@[simp] theorem triangularNumber_zero : triangularNumber 0 = 0 := rfl
@[simp] theorem squarePyramidalNumber_zero : squarePyramidalNumber 0 = 0 := rfl
@[simp] theorem tetrahedralNumber_zero : tetrahedralNumber 0 = 0 := rfl
@[simp] theorem octahedralNumber_zero : octahedralNumber 0 = 0 := rfl
@[simp] theorem icosahedralNumber_zero : icosahedralNumber 0 = 0 := rfl
@[simp] theorem dodecahedralNumber_zero : dodecahedralNumber 0 = 0 := rfl

theorem two_dvd_mul_add_one (n : ℕ) : 2 ∣ n * (n + 1) := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · refine ⟨k * (2 * k + 1), ?_⟩
    ring
  · refine ⟨(2 * k + 1) * (k + 1), ?_⟩
    ring

theorem two_mul_triangularNumber (n : ℕ) :
    2 * triangularNumber n = n * (n + 1) :=
  Nat.mul_div_cancel' (two_dvd_mul_add_one n)

theorem six_dvd_mul_add_one_two_mul_add_one (n : ℕ) :
    6 ∣ n * (n + 1) * (2 * n + 1) := by
  have h2 : 2 ∣ n * (n + 1) * (2 * n + 1) :=
    dvd_mul_of_dvd_left (two_dvd_mul_add_one n) (2 * n + 1)
  have h3 : 3 ∣ n * (n + 1) * (2 * n + 1) := by
    have hdiv : 3 * (n / 3) + n % 3 = n := Nat.div_add_mod n 3
    set q := n / 3
    have hr : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hr with h | h | h
    · have hn : n = 3 * q := by omega
      refine ⟨q * (3 * q + 1) * (6 * q + 1), ?_⟩
      rw [hn]; ring
    · have hn : n = 3 * q + 1 := by omega
      refine ⟨(3 * q + 1) * (3 * q + 2) * (2 * q + 1), ?_⟩
      rw [hn]; ring
    · have hn : n = 3 * q + 2 := by omega
      refine ⟨(3 * q + 2) * (q + 1) * (6 * q + 5), ?_⟩
      rw [hn]; ring
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 3) h2 h3

theorem six_mul_squarePyramidalNumber (n : ℕ) :
    6 * squarePyramidalNumber n = n * (n + 1) * (2 * n + 1) :=
  Nat.mul_div_cancel' (six_dvd_mul_add_one_two_mul_add_one n)

theorem three_mul_squarePyramidalNumber (n : ℕ) :
    3 * squarePyramidalNumber n = (2 * n + 1) * triangularNumber n := by
  have h1 := six_mul_squarePyramidalNumber n
  have h2 := two_mul_triangularNumber n
  have htwice : 2 * (3 * squarePyramidalNumber n) = 2 * ((2 * n + 1) * triangularNumber n) := by
    calc
      2 * (3 * squarePyramidalNumber n) = 6 * squarePyramidalNumber n := by ring
      _ = n * (n + 1) * (2 * n + 1) := h1
      _ = (2 * n + 1) * (n * (n + 1)) := by ring
      _ = (2 * n + 1) * (2 * triangularNumber n) := by rw [h2]
      _ = 2 * ((2 * n + 1) * triangularNumber n) := by ring
  omega

theorem six_dvd_tetrahedral_numer (n : ℕ) :
    6 ∣ n * (n + 1) * (n + 2) := by
  have h2 : 2 ∣ n * (n + 1) * (n + 2) :=
    dvd_mul_of_dvd_left (two_dvd_mul_add_one n) (n + 2)
  have h3 : 3 ∣ n * (n + 1) * (n + 2) := by
    have hdiv : 3 * (n / 3) + n % 3 = n := Nat.div_add_mod n 3
    set q := n / 3
    have hr : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hr with h | h | h
    · have hn : n = 3 * q := by omega
      refine ⟨q * (3 * q + 1) * (3 * q + 2), ?_⟩
      rw [hn]; ring
    · have hn : n = 3 * q + 1 := by omega
      refine ⟨(3 * q + 1) * (3 * q + 2) * (q + 1), ?_⟩
      rw [hn]; ring
    · have hn : n = 3 * q + 2 := by omega
      refine ⟨(3 * q + 2) * (q + 1) * (3 * q + 4), ?_⟩
      rw [hn]; ring
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 3) h2 h3

theorem six_mul_tetrahedralNumber (n : ℕ) :
    6 * tetrahedralNumber n = n * (n + 1) * (n + 2) :=
  Nat.mul_div_cancel' (six_dvd_tetrahedral_numer n)

theorem six_mul_tetrahedralNumber_centered (n : ℕ) :
    6 * tetrahedralNumber n + (n + 1) = (n + 1) ^ 3 := by
  have h := six_mul_tetrahedralNumber n
  linarith [show n * (n + 1) * (n + 2) + (n + 1) = (n + 1) ^ 3 by ring]

theorem three_dvd_octahedral_numer (n : ℕ) :
    3 ∣ n * (2 * n ^ 2 + 1) := by
  have hmod : (n * (2 * n ^ 2 + 1)) % 3 = 0 := by
    have hn : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hn with h | h | h
    · rw [Nat.mul_mod, h]; norm_num
    · have hsq : (2 * n ^ 2 + 1) % 3 = 0 := by
        rw [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, h]
      rw [Nat.mul_mod, hsq]; norm_num
    · have hsq : (2 * n ^ 2 + 1) % 3 = 0 := by
        rw [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, h]
      rw [Nat.mul_mod, hsq]; norm_num
  exact Nat.dvd_of_mod_eq_zero hmod

theorem three_mul_octahedralNumber (n : ℕ) :
    3 * octahedralNumber n = n * (2 * n ^ 2 + 1) :=
  Nat.mul_div_cancel' (three_dvd_octahedral_numer n)

theorem two_dvd_icosahedral_numer (n : ℕ) :
    2 ∣ n * (5 * n * (n - 1) + 2) := by
  rcases n with _ | m
  · simp
  · have hm : 2 ∣ m * (m + 1) := two_dvd_mul_add_one m
    rcases hm with ⟨k, hk⟩
    refine ⟨(m + 1) * (5 * k + 1), ?_⟩
    have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
    rw [hsub]
    have hmul : 5 * (m + 1) * m = 5 * (m * (m + 1)) := by ring
    rw [hmul, hk]
    ring

theorem two_mul_icosahedralNumber (n : ℕ) :
    2 * icosahedralNumber n = n * (5 * n * (n - 1) + 2) :=
  Nat.mul_div_cancel' (two_dvd_icosahedral_numer n)

theorem two_dvd_dodecahedral_numer (n : ℕ) :
    2 ∣ n * (3 * n - 1) * (3 * n - 2) := by
  rcases n with _ | m
  · simp
  · have h1 : 3 * (m + 1) - 2 = 3 * m + 1 := by omega
    have h2 : 3 * (m + 1) - 1 = (3 * m + 1) + 1 := by omega
    rw [h1, h2]
    rcases two_dvd_mul_add_one (3 * m + 1) with ⟨k, hk⟩
    refine ⟨(m + 1) * k, ?_⟩
    calc
      (m + 1) * (3 * m + 1 + 1) * (3 * m + 1)
          = (m + 1) * ((3 * m + 1) * (3 * m + 1 + 1)) := by ring
      _ = (m + 1) * (2 * k) := by rw [hk]
      _ = 2 * ((m + 1) * k) := by ring

theorem two_mul_dodecahedralNumber (n : ℕ) :
    2 * dodecahedralNumber n = n * (3 * n - 1) * (3 * n - 2) :=
  Nat.mul_div_cancel' (two_dvd_dodecahedral_numer n)

/-! ## Section 2: Geometric Polyhedral Decompositions and Additive Representation Transfers -/

/-- Every dodecahedral number `D_n` (`n : ℕ`) coincides with the `(3n - 2)`-th tetrahedral number
`T_{3n - 2}` (at `n = 0`, both vanish). -/
theorem dodecahedralNumber_eq_tetrahedralNumber (n : ℕ) :
    dodecahedralNumber n = tetrahedralNumber (3 * n - 2) := by
  rcases n with _ | m
  · rfl
  · have hsub1 : 3 * (m + 1) - 2 = 3 * m + 1 := by omega
    have hsub2 : 3 * (m + 1) - 1 = 3 * m + 2 := by omega
    have hd := two_mul_dodecahedralNumber (m + 1)
    have ht := six_mul_tetrahedralNumber (3 * m + 1)
    rw [hsub1]
    rw [hsub1, hsub2] at hd
    linarith [show 3 * ((m + 1) * (3 * m + 2) * (3 * m + 1)) =
      (3 * m + 1) * (3 * m + 1 + 1) * (3 * m + 1 + 2) by ring]

/-- **Bipyramid Decomposition**: splitting an octahedral packing of spheres along its equatorial
square partitions `O_n` (`n ≥ 1`) into two consecutive square pyramidal numbers `P_n + P_{n - 1}`. -/
theorem octahedralNumber_eq_pyramidal_pair {n : ℕ} (hn : 1 ≤ n) :
    octahedralNumber n = squarePyramidalNumber n + squarePyramidalNumber (n - 1) := by
  rcases Nat.exists_eq_add_of_le' hn with ⟨m, rfl⟩
  have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
  rw [hsub]
  have ho := three_mul_octahedralNumber (m + 1)
  have hp1 := six_mul_squarePyramidalNumber (m + 1)
  have hp0 := six_mul_squarePyramidalNumber m
  linarith [show 2 * ((m + 1) * (2 * (m + 1) ^ 2 + 1)) =
    (m + 1) * (m + 1 + 1) * (2 * (m + 1) + 1) + m * (m + 1) * (2 * m + 1) by ring]

/-- **Centered-Square Layer Recurrence**: consecutive octahedral numbers differ by the centered
square number `n^2 + (n - 1)^2` (`n ≥ 1`). -/
theorem octahedralNumber_eq_prev_add_centered_square {n : ℕ} (hn : 1 ≤ n) :
    octahedralNumber n = octahedralNumber (n - 1) + n ^ 2 + (n - 1) ^ 2 := by
  rcases Nat.exists_eq_add_of_le' hn with ⟨m, rfl⟩
  have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
  rw [hsub]
  have ho1 := three_mul_octahedralNumber (m + 1)
  have ho0 := three_mul_octahedralNumber m
  linarith [show (m + 1) * (2 * (m + 1) ^ 2 + 1) =
    m * (2 * m ^ 2 + 1) + 3 * ((m + 1) ^ 2 + m ^ 2) by ring]

/-- **Octahedron–Tetrahedron Gluing Identity**: gluing four regular tetrahedra of side `n - 1`
onto four non-adjacent faces of a regular octahedron of side `n` (`n ≥ 1`) produces a regular
tetrahedron of side `2n - 1`: `O_n + 4 T_{n - 1} = T_{2n - 1}`. -/
theorem octahedralNumber_add_four_tetrahedral_eq {n : ℕ} (hn : 1 ≤ n) :
    octahedralNumber n + 4 * tetrahedralNumber (n - 1) = tetrahedralNumber (2 * n - 1) := by
  rcases Nat.exists_eq_add_of_le' hn with ⟨m, rfl⟩
  have hsub1 : m + 1 - 1 = m := Nat.add_sub_cancel m 1
  have hsub2 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  rw [hsub1, hsub2]
  have ho := three_mul_octahedralNumber (m + 1)
  have ht0 := six_mul_tetrahedralNumber m
  have ht2 := six_mul_tetrahedralNumber (2 * m + 1)
  linarith [show 2 * ((m + 1) * (2 * (m + 1) ^ 2 + 1)) + 4 * (m * (m + 1) * (m + 2)) =
    (2 * m + 1) * (2 * m + 1 + 1) * (2 * m + 1 + 2) by ring]

/-- **Octahedral `h*`-Vector Decomposition `(1, 2, 1)`**: for every `n ≥ 2`,
`O_n = T_n + 2 T_{n - 1} + T_{n - 2}`. -/
theorem octahedralNumber_eq_four_tetrahedral {n : ℕ} (hn : 2 ≤ n) :
    octahedralNumber n =
      tetrahedralNumber n + 2 * tetrahedralNumber (n - 1) + tetrahedralNumber (n - 2) := by
  rcases Nat.exists_eq_add_of_le' hn with ⟨m, rfl⟩
  have hsub1 : m + 2 - 1 = m + 1 := by omega
  have hsub2 : m + 2 - 2 = m := by omega
  rw [hsub1, hsub2]
  have ho := three_mul_octahedralNumber (m + 2)
  have ht2 := six_mul_tetrahedralNumber (m + 2)
  have ht1 := six_mul_tetrahedralNumber (m + 1)
  have ht0 := six_mul_tetrahedralNumber m
  linarith [show 2 * ((m + 2) * (2 * (m + 2) ^ 2 + 1)) =
    (m + 2) * (m + 2 + 1) * (m + 2 + 2) + 2 * ((m + 1) * (m + 1 + 1) * (m + 1 + 2)) +
      m * (m + 1) * (m + 2) by ring]

/-- **Cubic `h*`-Vector (Eulerian) Decomposition `(1, 4, 1)`**: for every `n ≥ 2`,
`n^3 = T_n + 4 T_{n - 1} + T_{n - 2}`. -/
theorem cube_eq_six_tetrahedral {n : ℕ} (hn : 2 ≤ n) :
    n ^ 3 =
      tetrahedralNumber n + 4 * tetrahedralNumber (n - 1) + tetrahedralNumber (n - 2) := by
  rcases Nat.exists_eq_add_of_le' hn with ⟨m, rfl⟩
  have hsub1 : m + 2 - 1 = m + 1 := by omega
  have hsub2 : m + 2 - 2 = m := by omega
  rw [hsub1, hsub2]
  have ht2 := six_mul_tetrahedralNumber (m + 2)
  have ht1 := six_mul_tetrahedralNumber (m + 1)
  have ht0 := six_mul_tetrahedralNumber m
  linarith [show 6 * (m + 2) ^ 3 =
    (m + 2) * (m + 2 + 1) * (m + 2 + 2) + 4 * ((m + 1) * (m + 1 + 1) * (m + 1 + 2)) +
      m * (m + 1) * (m + 2) by ring]

/-- **Icosahedral `h*`-Vector Decomposition `(1, 8, 6)`**: for every `n ≥ 2`,
`I_n = T_n + 8 T_{n - 1} + 6 T_{n - 2}` (an exact nonnegative sum of `15` tetrahedral numbers). -/
theorem icosahedralNumber_eq_fifteen_tetrahedral {n : ℕ} (hn : 2 ≤ n) :
    icosahedralNumber n =
      tetrahedralNumber n + 8 * tetrahedralNumber (n - 1) + 6 * tetrahedralNumber (n - 2) := by
  rcases Nat.exists_eq_add_of_le' hn with ⟨m, rfl⟩
  have hsub1 : m + 2 - 1 = m + 1 := by omega
  have hsub2 : m + 2 - 2 = m := by omega
  rw [hsub1, hsub2]
  have hi := two_mul_icosahedralNumber (m + 2)
  rw [hsub1] at hi
  have ht2 := six_mul_tetrahedralNumber (m + 2)
  have ht1 := six_mul_tetrahedralNumber (m + 1)
  have ht0 := six_mul_tetrahedralNumber m
  linarith [show 3 * ((m + 2) * (5 * (m + 2) * (m + 1) + 2)) =
    (m + 2) * (m + 2 + 1) * (m + 2 + 2) + 8 * ((m + 1) * (m + 1 + 1) * (m + 1 + 2)) +
      6 * (m * (m + 1) * (m + 2)) by ring]

theorem IsSumOfSeq.zero (f : ℕ → ℕ) : IsSumOfSeq f 0 0 :=
  ⟨fun i => Fin.elim0 i, by simp⟩

theorem IsSumOfSeq.single (f : ℕ → ℕ) (n : ℕ) : IsSumOfSeq f 1 (f n) :=
  ⟨fun _ => n, by simp⟩

theorem IsSumOfSeq.add {f : ℕ → ℕ} {s₁ s₂ N₁ N₂ : ℕ}
    (h₁ : IsSumOfSeq f s₁ N₁) (h₂ : IsSumOfSeq f s₂ N₂) :
    IsSumOfSeq f (s₁ + s₂) (N₁ + N₂) := by
  rcases h₁ with ⟨x₁, rfl⟩
  rcases h₂ with ⟨x₂, rfl⟩
  refine ⟨Fin.append x₁ x₂, ?_⟩
  rw [Fin.sum_univ_add]
  simp [Fin.append_left, Fin.append_right]

theorem IsSumOfSeq.mono {f : ℕ → ℕ} (hf0 : f 0 = 0) {s₁ s₂ N : ℕ}
    (hs : s₁ ≤ s₂) (h : IsSumOfSeq f s₁ N) :
    IsSumOfSeq f s₂ N := by
  rcases Nat.exists_eq_add_of_le hs with ⟨k, rfl⟩
  have hk0 : IsSumOfSeq f k 0 := ⟨fun _ => 0, by simp [hf0]⟩
  simpa using h.add hk0

/-- Every single octahedral number `O_n` is a sum of at most `4` tetrahedral numbers. -/
theorem isSumOfTetrahedral_four_of_octahedralNumber (n : ℕ) :
    IsSumOfTetrahedral 4 (octahedralNumber n) := by
  rcases n with _ | _ | m
  · refine ⟨fun _ => 0, ?_⟩
    simp
  · refine ⟨![1, 0, 0, 0], ?_⟩
    simp [Fin.sum_univ_four, tetrahedralNumber, octahedralNumber]
  · refine ⟨![m + 2, m + 1, m + 1, m], ?_⟩
    have h := octahedralNumber_eq_four_tetrahedral (n := m + 2) (by omega)
    have hsub1 : m + 2 - 1 = m + 1 := by omega
    have hsub2 : m + 2 - 2 = m := by omega
    rw [hsub1, hsub2] at h
    rw [Fin.sum_univ_four]
    dsimp
    linarith

/-- Any sum of `s` dodecahedral numbers is already a sum of `s` tetrahedral numbers. -/
theorem isSumOfTetrahedral_of_isSumOfDodecahedral {s N : ℕ}
    (h : IsSumOfDodecahedral s N) : IsSumOfTetrahedral s N := by
  rcases h with ⟨x, rfl⟩
  refine ⟨fun i => 3 * x i - 2, ?_⟩
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (dodecahedralNumber_eq_tetrahedralNumber (x i)).symm

/-- Any sum of `s` octahedral numbers is a sum of `4 * s` tetrahedral numbers. -/
theorem isSumOfTetrahedral_four_mul_of_isSumOfOctahedral {s N : ℕ}
    (h : IsSumOfOctahedral s N) : IsSumOfTetrahedral (4 * s) N := by
  induction s generalizing N with
  | zero =>
      rcases h with ⟨x, hx⟩
      simp at hx
      subst hx
      exact IsSumOfSeq.zero tetrahedralNumber
  | succ s ih =>
      rcases h with ⟨x, rfl⟩
      rw [Fin.sum_univ_castSucc]
      have hhead : IsSumOfOctahedral s (∑ i : Fin s, octahedralNumber (x i.castSucc)) :=
        ⟨fun i => x i.castSucc, rfl⟩
      have h1 := ih hhead
      have h2 := isSumOfTetrahedral_four_of_octahedralNumber (x (Fin.last s))
      have hcomb := h1.add h2
      simpa [IsSumOfTetrahedral, Nat.mul_add] using hcomb

/-! ## Section 3: Monotonicity, Sharp Lower Bounds (`17` and `309`), and Exact Refutations (`95` and `79`) -/

theorem tetrahedralNumber_mono {a b : ℕ} (h : a ≤ b) :
    tetrahedralNumber a ≤ tetrahedralNumber b := by
  have ha := six_mul_tetrahedralNumber a
  have hb := six_mul_tetrahedralNumber b
  have hnum : a * (a + 1) * (a + 2) ≤ b * (b + 1) * (b + 2) := by
    exact Nat.mul_le_mul (Nat.mul_le_mul h (Nat.add_le_add_right h 1)) (Nat.add_le_add_right h 2)
  linarith

theorem octahedralNumber_mono {a b : ℕ} (h : a ≤ b) :
    octahedralNumber a ≤ octahedralNumber b := by
  have ha := three_mul_octahedralNumber a
  have hb := three_mul_octahedralNumber b
  have hsq : 2 * a ^ 2 + 1 ≤ 2 * b ^ 2 + 1 := by
    have : a ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left h 2
    omega
  have hnum : a * (2 * a ^ 2 + 1) ≤ b * (2 * b ^ 2 + 1) := Nat.mul_le_mul h hsq
  linarith

theorem icosahedralNumber_mono {a b : ℕ} (h : a ≤ b) :
    icosahedralNumber a ≤ icosahedralNumber b := by
  have ha := two_mul_icosahedralNumber a
  have hb := two_mul_icosahedralNumber b
  have hmid : 5 * a * (a - 1) + 2 ≤ 5 * b * (b - 1) + 2 := by
    have h1 : a - 1 ≤ b - 1 := Nat.sub_le_sub_right h 1
    have h2 : 5 * a ≤ 5 * b := by omega
    have h3 : 5 * a * (a - 1) ≤ 5 * b * (b - 1) := Nat.mul_le_mul h2 h1
    omega
  have hnum : a * (5 * a * (a - 1) + 2) ≤ b * (5 * b * (b - 1) + 2) := Nat.mul_le_mul h hmid
  linarith

theorem dodecahedralNumber_mono {a b : ℕ} (h : a ≤ b) :
    dodecahedralNumber a ≤ dodecahedralNumber b := by
  rw [dodecahedralNumber_eq_tetrahedralNumber a, dodecahedralNumber_eq_tetrahedralNumber b]
  exact tetrahedralNumber_mono (by omega)

/-- **`17` Requires at Least `5` Tetrahedral Numbers (`g(T) ≥ 5`)**:
No four tetrahedral numbers sum to `17` (the smallest element of Salzer–Levine's sequence
OEIS A000797). Every positive tetrahedral number below `T_4 = 20` (`1, 4, 10`) is congruent to
`1 (mod 3)`, forcing any four-term representation of `17 ≡ 2 (mod 3)` to have exactly two nonzero
summands, at most one of which can be `10`, capping the sum at `10 + 4 = 14 < 17`. -/
theorem not_isSumOfTetrahedral_four_seventeen : ¬ IsSumOfTetrahedral 4 17 := by
  rintro ⟨x, hx⟩
  have hlt : ∀ i : Fin 4, x i < 4 := by
    intro i
    by_contra hge
    have hle : 4 ≤ x i := Nat.le_of_not_lt hge
    have h20 : 20 ≤ tetrahedralNumber (x i) := by
      have : tetrahedralNumber 4 = 20 := by norm_num [tetrahedralNumber]
      rw [← this]
      exact tetrahedralNumber_mono hle
    have hsum : tetrahedralNumber (x i) ≤ ∑ j : Fin 4, tetrahedralNumber (x j) :=
      Finset.single_le_sum (f := fun j => tetrahedralNumber (x j))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  let c1 : Fin 4 → ℕ := fun i => if x i = 1 then 1 else 0
  let c2 : Fin 4 → ℕ := fun i => if x i = 2 then 1 else 0
  let c3 : Fin 4 → ℕ := fun i => if x i = 3 then 1 else 0
  have hpt : ∀ i : Fin 4,
      tetrahedralNumber (x i) = c1 i + 4 * c2 i + 10 * c3 i ∧ c1 i + c2 i + c3 i ≤ 1 := by
    intro i
    have hi := hlt i
    dsimp only [c1, c2, c3]
    interval_cases x i <;> simp [tetrahedralNumber]
  have hval : ∑ i : Fin 4, tetrahedralNumber (x i) =
      (∑ i, c1 i) + 4 * (∑ i, c2 i) + 10 * (∑ i, c3 i) := by
    calc
      ∑ i : Fin 4, tetrahedralNumber (x i)
          = ∑ i : Fin 4, (c1 i + 4 * c2 i + 10 * c3 i) :=
              Finset.sum_congr rfl fun i _ => (hpt i).1
      _ = (∑ i, c1 i) + 4 * (∑ i, c2 i) + 10 * (∑ i, c3 i) := by
              simp [Finset.sum_add_distrib, Finset.mul_sum]
  have hcnt : (∑ i, c1 i) + (∑ i, c2 i) + (∑ i, c3 i) ≤ 4 := by
    calc
      (∑ i, c1 i) + (∑ i, c2 i) + (∑ i, c3 i)
          = ∑ i : Fin 4, (c1 i + c2 i + c3 i) := by simp [Finset.sum_add_distrib]
      _ ≤ ∑ _i : Fin 4, 1 := Finset.sum_le_sum fun i _ => (hpt i).2
      _ = 4 := by simp
  omega

/-- Explicit `5`-tetrahedral representation `17 = T_3 + T_2 + T_1 + T_1 + T_1 = 10 + 4 + 1 + 1 + 1`. -/
theorem isSumOfTetrahedral_five_seventeen : IsSumOfTetrahedral 5 17 := by
  refine ⟨![3, 2, 1, 1, 1], ?_⟩
  simp [Fin.sum_univ_five, tetrahedralNumber]

/-- **`27` Also Requires `5` Tetrahedral Numbers**: second smallest element of OEIS A000797. -/
theorem not_isSumOfTetrahedral_four_twentySeven : ¬ IsSumOfTetrahedral 4 27 := by
  rintro ⟨x, hx⟩
  have hlt : ∀ i : Fin 4, x i < 5 := by
    intro i
    by_contra hge
    have h35 : 35 ≤ tetrahedralNumber (x i) := by
      have : tetrahedralNumber 5 = 35 := by norm_num [tetrahedralNumber]
      rw [← this]
      exact tetrahedralNumber_mono (Nat.le_of_not_lt hge)
    have hsum : tetrahedralNumber (x i) ≤ ∑ j : Fin 4, tetrahedralNumber (x j) :=
      Finset.single_le_sum (f := fun j => tetrahedralNumber (x j))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  let c1 : Fin 4 → ℕ := fun i => if x i = 1 then 1 else 0
  let c2 : Fin 4 → ℕ := fun i => if x i = 2 then 1 else 0
  let c3 : Fin 4 → ℕ := fun i => if x i = 3 then 1 else 0
  let c4 : Fin 4 → ℕ := fun i => if x i = 4 then 1 else 0
  have hpt : ∀ i : Fin 4,
      tetrahedralNumber (x i) = c1 i + 4 * c2 i + 10 * c3 i + 20 * c4 i ∧
        c1 i + c2 i + c3 i + c4 i ≤ 1 := by
    intro i
    have hi := hlt i
    dsimp only [c1, c2, c3, c4]
    interval_cases x i <;> simp [tetrahedralNumber]
  have hval : ∑ i : Fin 4, tetrahedralNumber (x i) =
      (∑ i, c1 i) + 4 * (∑ i, c2 i) + 10 * (∑ i, c3 i) + 20 * (∑ i, c4 i) := by
    calc
      ∑ i : Fin 4, tetrahedralNumber (x i)
          = ∑ i : Fin 4, (c1 i + 4 * c2 i + 10 * c3 i + 20 * c4 i) :=
              Finset.sum_congr rfl fun i _ => (hpt i).1
      _ = (∑ i, c1 i) + 4 * (∑ i, c2 i) + 10 * (∑ i, c3 i) + 20 * (∑ i, c4 i) := by
              simp [Finset.sum_add_distrib, Finset.mul_sum]
  have hcnt : (∑ i, c1 i) + (∑ i, c2 i) + (∑ i, c3 i) + (∑ i, c4 i) ≤ 4 := by
    calc
      (∑ i, c1 i) + (∑ i, c2 i) + (∑ i, c3 i) + (∑ i, c4 i)
          = ∑ i : Fin 4, (c1 i + c2 i + c3 i + c4 i) := by simp [Finset.sum_add_distrib]
      _ ≤ ∑ _i : Fin 4, 1 := Finset.sum_le_sum fun i _ => (hpt i).2
      _ = 4 := by simp
  set C4 := ∑ i, c4 i
  have hC4 : C4 ≤ 1 := by omega
  interval_cases C4 <;> omega

/-- **`17` Requires at Least `7` Octahedral Numbers (`g(O) ≥ 7`, Minimal Exception)**:
Since `O_3 = 19 > 17`, any six-term representation of `17` uses only `{0, 1, 6}`, requiring at
least `2 + 5 = 7` nonzero terms. -/
theorem not_isSumOfOctahedral_six_seventeen : ¬ IsSumOfOctahedral 6 17 := by
  rintro ⟨x, hx⟩
  have hlt : ∀ i : Fin 6, x i < 3 := by
    intro i
    by_contra hge
    have h19 : 19 ≤ octahedralNumber (x i) := by
      have : octahedralNumber 3 = 19 := by norm_num [octahedralNumber]
      rw [← this]
      exact octahedralNumber_mono (Nat.le_of_not_lt hge)
    have hsum : octahedralNumber (x i) ≤ ∑ j : Fin 6, octahedralNumber (x j) :=
      Finset.single_le_sum (f := fun j => octahedralNumber (x j))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  let c1 : Fin 6 → ℕ := fun i => if x i = 1 then 1 else 0
  let c2 : Fin 6 → ℕ := fun i => if x i = 2 then 1 else 0
  have hpt : ∀ i : Fin 6,
      octahedralNumber (x i) = c1 i + 6 * c2 i ∧ c1 i + c2 i ≤ 1 := by
    intro i
    have hi := hlt i
    dsimp only [c1, c2]
    interval_cases x i <;> simp [octahedralNumber]
  have hval : ∑ i : Fin 6, octahedralNumber (x i) = (∑ i, c1 i) + 6 * (∑ i, c2 i) := by
    calc
      ∑ i : Fin 6, octahedralNumber (x i)
          = ∑ i : Fin 6, (c1 i + 6 * c2 i) := Finset.sum_congr rfl fun i _ => (hpt i).1
      _ = (∑ i, c1 i) + 6 * (∑ i, c2 i) := by simp [Finset.sum_add_distrib, Finset.mul_sum]
  have hcnt : (∑ i, c1 i) + (∑ i, c2 i) ≤ 6 := by
    calc
      (∑ i, c1 i) + (∑ i, c2 i) = ∑ i : Fin 6, (c1 i + c2 i) := by simp [Finset.sum_add_distrib]
      _ ≤ ∑ _i : Fin 6, 1 := Finset.sum_le_sum fun i _ => (hpt i).2
      _ = 6 := by simp
  omega

/-- Explicit `7`-octahedral representation `17 = O_2 + O_2 + 5 · O_1 = 6 + 6 + 1 + 1 + 1 + 1 + 1`. -/
theorem isSumOfOctahedral_seven_seventeen : IsSumOfOctahedral 7 17 := by
  refine ⟨![2, 2, 1, 1, 1, 1, 1], ?_⟩
  exact by decide

/-- **`309` Requires at Least `7` Octahedral Numbers (Conjectural Largest `7`-Summand Exception)**:
No six octahedral numbers sum to `309` (`O_8 = 344 > 309`), whereas
`309 = O_7 + 4 · O_3 + 2 · O_1 = 231 + 4 · 19 + 2 · 1`. -/
theorem not_isSumOfOctahedral_six_threeHundredNine : ¬ IsSumOfOctahedral 6 309 := by
  rintro ⟨x, hx⟩
  have hlt : ∀ i : Fin 6, x i < 8 := by
    intro i
    by_contra hge
    have h344 : 344 ≤ octahedralNumber (x i) := by
      have : octahedralNumber 8 = 344 := by norm_num [octahedralNumber]
      rw [← this]
      exact octahedralNumber_mono (Nat.le_of_not_lt hge)
    have hsum : octahedralNumber (x i) ≤ ∑ j : Fin 6, octahedralNumber (x j) :=
      Finset.single_le_sum (f := fun j => octahedralNumber (x j))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  let f : ℕ → ℕ → ℕ := fun k n => if n = k then 1 else 0
  have hpt : ∀ i : Fin 6,
      octahedralNumber (x i) =
        f 1 (x i) + 6 * f 2 (x i) + 19 * f 3 (x i) + 44 * f 4 (x i) +
          85 * f 5 (x i) + 146 * f 6 (x i) + 231 * f 7 (x i) ∧
      f 1 (x i) + f 2 (x i) + f 3 (x i) + f 4 (x i) +
        f 5 (x i) + f 6 (x i) + f 7 (x i) ≤ 1 := by
    intro i
    have hi := hlt i
    dsimp only [f]
    interval_cases x i <;> simp [octahedralNumber]
  let C1 := ∑ i : Fin 6, f 1 (x i)
  let C2 := ∑ i : Fin 6, f 2 (x i)
  let C3 := ∑ i : Fin 6, f 3 (x i)
  let C4 := ∑ i : Fin 6, f 4 (x i)
  let C5 := ∑ i : Fin 6, f 5 (x i)
  let C6 := ∑ i : Fin 6, f 6 (x i)
  let C7 := ∑ i : Fin 6, f 7 (x i)
  have hval : C1 + 6 * C2 + 19 * C3 + 44 * C4 + 85 * C5 + 146 * C6 + 231 * C7 = 309 := by
    have hsum : ∑ i : Fin 6, octahedralNumber (x i) =
        C1 + 6 * C2 + 19 * C3 + 44 * C4 + 85 * C5 + 146 * C6 + 231 * C7 := by
      calc
        ∑ i : Fin 6, octahedralNumber (x i)
            = ∑ i : Fin 6, (f 1 (x i) + 6 * f 2 (x i) + 19 * f 3 (x i) + 44 * f 4 (x i) +
                85 * f 5 (x i) + 146 * f 6 (x i) + 231 * f 7 (x i)) :=
                Finset.sum_congr rfl fun i _ => (hpt i).1
        _ = C1 + 6 * C2 + 19 * C3 + 44 * C4 + 85 * C5 + 146 * C6 + 231 * C7 := by
                simp [C1, C2, C3, C4, C5, C6, C7, Finset.sum_add_distrib, Finset.mul_sum]
    omega
  have hcnt : C1 + C2 + C3 + C4 + C5 + C6 + C7 ≤ 6 := by
    calc
      C1 + C2 + C3 + C4 + C5 + C6 + C7
          = ∑ i : Fin 6, (f 1 (x i) + f 2 (x i) + f 3 (x i) + f 4 (x i) +
              f 5 (x i) + f 6 (x i) + f 7 (x i)) := by
              simp [C1, C2, C3, C4, C5, C6, C7, Finset.sum_add_distrib]
      _ ≤ ∑ _i : Fin 6, 1 := Finset.sum_le_sum fun i _ => (hpt i).2
      _ = 6 := by simp
  have hC7 : C7 ≤ 1 := by omega
  have hC6 : C6 ≤ 2 := by omega
  interval_cases C7 <;> interval_cases C6 <;> try omega
  all_goals
    have hC5 : C5 ≤ 3 := by omega
    interval_cases C5 <;> try omega
    all_goals
      have hC4 : C4 ≤ 3 := by omega
      interval_cases C4 <;> try omega
      all_goals
        have hC3 : C3 ≤ 4 := by omega
        interval_cases C3 <;> omega

/-- Explicit `7`-octahedral representation `309 = O_7 + 4 · O_3 + 2 · O_1 = 231 + 76 + 2`. -/
theorem isSumOfOctahedral_seven_threeHundredNine : IsSumOfOctahedral 7 309 := by
  refine ⟨![7, 3, 3, 3, 3, 1, 1], ?_⟩
  exact by decide

/-- **Refutation of Pollock's Original Icosahedral Bound (`13`, and even `14`) at `N = 95`**:
Since `I_4 = 124 > 95`, any representation of `95` uses only `{0, 1, 12, 48}`, requiring at least
`15` summands (`95 = 48 + 3 · 12 + 11 · 1`). -/
theorem not_isSumOfIcosahedral_fourteen_ninetyFive : ¬ IsSumOfIcosahedral 14 95 := by
  rintro ⟨x, hx⟩
  have hlt : ∀ i : Fin 14, x i < 4 := by
    intro i
    by_contra hge
    have h124 : 124 ≤ icosahedralNumber (x i) := by
      have : icosahedralNumber 4 = 124 := by norm_num [icosahedralNumber]
      rw [← this]
      exact icosahedralNumber_mono (Nat.le_of_not_lt hge)
    have hsum : icosahedralNumber (x i) ≤ ∑ j : Fin 14, icosahedralNumber (x j) :=
      Finset.single_le_sum (f := fun j => icosahedralNumber (x j))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  let c1 : Fin 14 → ℕ := fun i => if x i = 1 then 1 else 0
  let c2 : Fin 14 → ℕ := fun i => if x i = 2 then 1 else 0
  let c3 : Fin 14 → ℕ := fun i => if x i = 3 then 1 else 0
  have hpt : ∀ i : Fin 14,
      icosahedralNumber (x i) = c1 i + 12 * c2 i + 48 * c3 i ∧ c1 i + c2 i + c3 i ≤ 1 := by
    intro i
    have hi := hlt i
    dsimp only [c1, c2, c3]
    interval_cases x i <;> simp [icosahedralNumber]
  have hval : ∑ i : Fin 14, icosahedralNumber (x i) =
      (∑ i, c1 i) + 12 * (∑ i, c2 i) + 48 * (∑ i, c3 i) := by
    calc
      ∑ i : Fin 14, icosahedralNumber (x i)
          = ∑ i : Fin 14, (c1 i + 12 * c2 i + 48 * c3 i) :=
              Finset.sum_congr rfl fun i _ => (hpt i).1
      _ = (∑ i, c1 i) + 12 * (∑ i, c2 i) + 48 * (∑ i, c3 i) := by
              simp [Finset.sum_add_distrib, Finset.mul_sum]
  have hcnt : (∑ i, c1 i) + (∑ i, c2 i) + (∑ i, c3 i) ≤ 14 := by
    calc
      (∑ i, c1 i) + (∑ i, c2 i) + (∑ i, c3 i)
          = ∑ i : Fin 14, (c1 i + c2 i + c3 i) := by simp [Finset.sum_add_distrib]
      _ ≤ ∑ _i : Fin 14, 1 := Finset.sum_le_sum fun i _ => (hpt i).2
      _ = 14 := by simp
  omega

theorem not_isSumOfIcosahedral_thirteen_ninetyFive : ¬ IsSumOfIcosahedral 13 95 := by
  intro h13
  exact not_isSumOfIcosahedral_fourteen_ninetyFive
    (h13.mono icosahedralNumber_zero (by decide))

/-- Explicit `15`-icosahedral representation `95 = I_3 + 3 · I_2 + 11 · I_1 = 48 + 36 + 11`. -/
theorem isSumOfIcosahedral_fifteen_ninetyFive : IsSumOfIcosahedral 15 95 := by
  refine ⟨fun i => if i.val = 0 then 3 else if i.val < 4 then 2 else 1, ?_⟩
  exact by decide

/-- **Refutation of Pollock's Original Dodecahedral Bound (`21`) at `N = 79`**:
Since `D_3 = 84 > 79`, any representation of `79` uses only `{0, 1, 20}`, forcing
`C_2 ≤ 3` and `C_1 + C_2 = 79 - 19 C_2 ≥ 22`. -/
theorem not_isSumOfDodecahedral_twentyOne_seventyNine : ¬ IsSumOfDodecahedral 21 79 := by
  rintro ⟨x, hx⟩
  have hlt : ∀ i : Fin 21, x i < 3 := by
    intro i
    by_contra hge
    have h84 : 84 ≤ dodecahedralNumber (x i) := by
      have : dodecahedralNumber 3 = 84 := by norm_num [dodecahedralNumber]
      rw [← this]
      exact dodecahedralNumber_mono (Nat.le_of_not_lt hge)
    have hsum : dodecahedralNumber (x i) ≤ ∑ j : Fin 21, dodecahedralNumber (x j) :=
      Finset.single_le_sum (f := fun j => dodecahedralNumber (x j))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  let c1 : Fin 21 → ℕ := fun i => if x i = 1 then 1 else 0
  let c2 : Fin 21 → ℕ := fun i => if x i = 2 then 1 else 0
  have hpt : ∀ i : Fin 21,
      dodecahedralNumber (x i) = c1 i + 20 * c2 i ∧ c1 i + c2 i ≤ 1 := by
    intro i
    have hi := hlt i
    dsimp only [c1, c2]
    interval_cases x i <;> simp [dodecahedralNumber]
  have hval : ∑ i : Fin 21, dodecahedralNumber (x i) = (∑ i, c1 i) + 20 * (∑ i, c2 i) := by
    calc
      ∑ i : Fin 21, dodecahedralNumber (x i)
          = ∑ i : Fin 21, (c1 i + 20 * c2 i) := Finset.sum_congr rfl fun i _ => (hpt i).1
      _ = (∑ i, c1 i) + 20 * (∑ i, c2 i) := by simp [Finset.sum_add_distrib, Finset.mul_sum]
  have hcnt : (∑ i, c1 i) + (∑ i, c2 i) ≤ 21 := by
    calc
      (∑ i, c1 i) + (∑ i, c2 i) = ∑ i : Fin 21, (c1 i + c2 i) := by simp [Finset.sum_add_distrib]
      _ ≤ ∑ _i : Fin 21, 1 := Finset.sum_le_sum fun i _ => (hpt i).2
      _ = 21 := by simp
  omega

/-- Explicit `22`-dodecahedral representation `79 = 3 · D_2 + 19 · D_1 = 60 + 19`. -/
theorem isSumOfDodecahedral_twentyTwo_seventyNine : IsSumOfDodecahedral 22 79 := by
  refine ⟨fun i => if i.val < 3 then 2 else 1, ?_⟩
  exact by decide

end TruthMines.PollockPlatonicNumbers
