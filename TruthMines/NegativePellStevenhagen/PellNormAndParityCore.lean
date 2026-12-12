import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Negative Pell Equation: Norm-Form Parity, Modular Obstructions, and Descent

This module formalizes the foundational arithmetic of the negative Pell equation
`x^2 - d * y^2 = -1` over `ℤ`:
- Multiplicative Pell norm `pellNorm d (x, y) = x^2 - d * y^2` and odd/even power closure.
- Unconditional obstructions: `d ≡ 3 [MOD 4]`, `4 ∣ d`, and any prime `p ≡ 3 [MOD 4]` dividing `d`.
- Infinite solvable families (`d = m^2 + 1`) and concrete solutions (`d = 2, 5, 10, 13, 17, 29`).
- Exact infinite-descent non-solvability proof for `d = 34 = 2 * 17` (the smallest admissible
  squarefree integer with no negative Pell solution).
- Exact square-class fundamental-unit criterion (`x - 1 = 2 * u^2` and `x + 1 = 2 * d * v^2`)
  and index-three order norm invariance (`N(u^3) = -1 ↔ N(u) = -1`).
-/

namespace TruthMines.NegativePellStevenhagen

/-- The negative Pell equation `x^2 - d * y^2 = -1` admits an integer solution. -/
def HasNegativePellSolution (d : ℕ) : Prop :=
  ∃ x y : ℤ, x ^ 2 - (d : ℤ) * y ^ 2 = -1

/-- The positive Pell equation `x^2 - d * y^2 = 1` admits a nontrivial positive integer solution. -/
def HasPositivePellSolution (d : ℕ) : Prop :=
  ∃ x y : ℤ, 1 < x ∧ 0 < y ∧ x ^ 2 - (d : ℤ) * y ^ 2 = 1

/-- Admissible base integers `d > 1`: squarefree integers with no prime factor `p ≡ 3 [MOD 4]`. -/
def IsAdmissiblePellBase (d : ℕ) : Prop :=
  Squarefree d ∧ 1 < d ∧ ∀ p : ℕ, p.Prime → p ∣ d → p = 2 ∨ p % 4 = 1

/-- Pell norm `x^2 - d * y^2` on `ℤ × ℤ`. -/
def pellNorm (d : ℤ) (u : ℤ × ℤ) : ℤ :=
  u.1 ^ 2 - d * u.2 ^ 2

/-- Multiplication in the quadratic order `ℤ[√d]`. -/
def pellMul (d : ℤ) (u v : ℤ × ℤ) : ℤ × ℤ :=
  (u.1 * v.1 + d * u.2 * v.2, u.1 * v.2 + u.2 * v.1)

/-- Repeated Pell multiplication starting from `(1, 0)`. -/
def pellPow (d : ℤ) (u : ℤ × ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 => pellMul d (pellPow d u n) u

theorem pellNorm_one (d : ℤ) : pellNorm d (1, 0) = 1 := by
  simp [pellNorm]

theorem pellNorm_mul (d : ℤ) (u v : ℤ × ℤ) :
    pellNorm d (pellMul d u v) = pellNorm d u * pellNorm d v := by
  simp only [pellNorm, pellMul]
  ring

theorem pellNorm_pow (d : ℤ) (u : ℤ × ℤ) (n : ℕ) :
    pellNorm d (pellPow d u n) = (pellNorm d u) ^ n := by
  induction n with
  | zero => simp [pellPow, pellNorm]
  | succ n ih =>
    simp only [pellPow, pellNorm_mul, ih, pow_succ]

theorem pellNorm_odd_pow_of_neg_one (d : ℤ) (u : ℤ × ℤ)
    (hu : pellNorm d u = -1) (k : ℕ) :
    pellNorm d (pellPow d u (2 * k + 1)) = -1 := by
  rw [pellNorm_pow, hu, Odd.neg_one_pow ⟨k, rfl⟩]

theorem pellNorm_even_pow_of_neg_one (d : ℤ) (u : ℤ × ℤ)
    (hu : pellNorm d u = -1) (k : ℕ) :
    pellNorm d (pellPow d u (2 * k)) = 1 := by
  rw [pellNorm_pow, hu, Even.neg_one_pow ⟨k, two_mul k⟩]

theorem hasNegativePellSolution_succ_sq (m : ℕ) :
    HasNegativePellSolution (m ^ 2 + 1) := by
  refine ⟨(m : ℤ), 1, ?_⟩
  push_cast
  ring

theorem hasNegativePellSolution_two : HasNegativePellSolution 2 :=
  hasNegativePellSolution_succ_sq 1

theorem hasNegativePellSolution_five : HasNegativePellSolution 5 :=
  hasNegativePellSolution_succ_sq 2

theorem hasNegativePellSolution_ten : HasNegativePellSolution 10 :=
  hasNegativePellSolution_succ_sq 3

theorem hasNegativePellSolution_thirteen : HasNegativePellSolution 13 :=
  ⟨18, 5, by norm_num⟩

theorem hasNegativePellSolution_seventeen : HasNegativePellSolution 17 :=
  hasNegativePellSolution_succ_sq 4

theorem hasNegativePellSolution_twenty_nine : HasNegativePellSolution 29 :=
  ⟨70, 13, by norm_num⟩

private lemma int_sq_mod_four (z : ℤ) : z ^ 2 % 4 = 0 ∨ z ^ 2 % 4 = 1 := by
  have hz : z % 4 = 0 ∨ z % 4 = 1 ∨ z % 4 = 2 ∨ z % 4 = 3 := by omega
  rcases hz with h | h | h | h <;>
    · rw [sq, Int.mul_emod, h]
      norm_num

theorem not_hasNegativePellSolution_of_mod_four_eq_three {d : ℕ} (hd : d % 4 = 3) :
    ¬ HasNegativePellSolution d := by
  rintro ⟨x, y, hxy⟩
  have hmod : (x ^ 2 - (d : ℤ) * y ^ 2) % 4 = (-1 : ℤ) % 4 := congrArg (· % 4) hxy
  have hxd : (d : ℤ) % 4 = 3 := by omega
  rcases int_sq_mod_four x with hx | hx <;> rcases int_sq_mod_four y with hy | hy <;>
    · rw [Int.sub_emod, Int.mul_emod, hxd, hx, hy] at hmod
      norm_num at hmod

theorem not_hasNegativePellSolution_of_four_dvd {d : ℕ} (hd : 4 ∣ d) :
    ¬ HasNegativePellSolution d := by
  rintro ⟨x, y, hxy⟩
  have hmod : (x ^ 2 - (d : ℤ) * y ^ 2) % 4 = (-1 : ℤ) % 4 := congrArg (· % 4) hxy
  have hxd : (d : ℤ) % 4 = 0 := by omega
  rcases int_sq_mod_four x with hx | hx
  · rw [Int.sub_emod, Int.mul_emod, hxd, hx] at hmod
    norm_num at hmod
  · rw [Int.sub_emod, Int.mul_emod, hxd, hx] at hmod
    norm_num at hmod

theorem not_hasNegativePellSolution_of_prime_mod_four_eq_three_dvd
    {d p : ℕ} (hp : p.Prime) (hp3 : p % 4 = 3) (hpd : p ∣ d) :
    ¬ HasNegativePellSolution d := by
  rintro ⟨x, y, hxy⟩
  have : Fact p.Prime := ⟨hp⟩
  have hcast : ((x ^ 2 - (d : ℤ) * y ^ 2 : ℤ) : ZMod p) = ((-1 : ℤ) : ZMod p) :=
    congrArg (Int.cast : ℤ → ZMod p) hxy
  rcases hpd with ⟨k, rfl⟩
  push_cast at hcast
  have hpz : ((p : ℕ) : ZMod p) = 0 := ZMod.natCast_self p
  rw [hpz, zero_mul, zero_mul, sub_zero] at hcast
  have hsq : IsSquare (-1 : ZMod p) := ⟨(x : ZMod p), by rw [← sq]; exact hcast.symm⟩
  have hne : p % 4 ≠ 3 := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp (by
    rcases hsq with ⟨r, hr⟩
    exact ⟨r, hr⟩)
  exact hne hp3

/-- Infinite descent shows `x^2 - 34 * y^2 = -1` has no integer solutions. -/
theorem not_hasNegativePellSolution_thirty_four : ¬ HasNegativePellSolution 34 := by
  rintro ⟨x, y, hxy⟩
  have hy_ne : y ≠ 0 := by
    rintro rfl
    norm_num at hxy
    nlinarith [sq_nonneg x]
  have hrec : ∀ n : ℕ, 0 < n →
      ∀ a b : ℤ, b = (n : ℤ) → 0 < a → a ^ 2 - 34 * b ^ 2 = -1 → False := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn a b hb ha hab
      subst hb
      have h17 : (17 : ℤ) * (n : ℤ) ^ 2 > 9 := by
        have : (n : ℤ) ≥ 1 := by omega
        nlinarith
      have ha_lb : 3 * a > 17 * (n : ℤ) := by nlinarith
      have ha_ub : 6 * a < 35 * (n : ℤ) := by nlinarith
      set a' : ℤ := |35 * a - 204 * (n : ℤ)|
      set n' : ℕ := (35 * (n : ℤ) - 6 * a).toNat
      have hn'_pos : 0 < (35 * (n : ℤ) - 6 * a) := by omega
      have hn'_cast : (n' : ℤ) = 35 * (n : ℤ) - 6 * a := Int.toNat_of_nonneg hn'_pos.le
      have hn'_lt : n' < n := by omega
      have hn'_gt : 0 < n' := by omega
      have ha'_pos : 0 < a' := by
        by_contra h0
        have ha'_le : a' ≤ 0 := not_lt.mp h0
        have ha'_nn : 0 ≤ a' := abs_nonneg _
        have ha'_eq : a' = 0 := le_antisymm ha'_le ha'_nn
        have hab' : a' ^ 2 - 34 * (n' : ℤ) ^ 2 = -1 := by
          rw [hn'_cast]
          have hsq : a' ^ 2 = (35 * a - 204 * (n : ℤ)) ^ 2 := sq_abs _
          rw [hsq]
          nlinarith
        rw [ha'_eq] at hab'
        nlinarith [sq_nonneg (n' : ℤ)]
      have hab' : a' ^ 2 - 34 * (n' : ℤ) ^ 2 = -1 := by
        rw [hn'_cast]
        have hsq : a' ^ 2 = (35 * a - 204 * (n : ℤ)) ^ 2 := sq_abs _
        rw [hsq]
        nlinarith
      exact ih n' hn'_lt hn'_gt a' (n' : ℤ) rfl ha'_pos hab'
  have hx_ne : x ≠ 0 := by
    rintro rfl
    norm_num at hxy
    have hy1 : y ≤ -1 ∨ 1 ≤ y := by omega
    rcases hy1 with h | h <;> nlinarith
  have habs : |x| ^ 2 - 34 * |y| ^ 2 = -1 := by
    rw [sq_abs, sq_abs]
    exact hxy
  exact hrec y.natAbs (Int.natAbs_pos.mpr hy_ne) |x| |y| (Int.natCast_natAbs y).symm
    (abs_pos.mpr hx_ne) habs

/-- Exact square-class criterion characterizing when `(x, y)` on `x^2 - d * y^2 = 1`
is the square of a norm-`(-1)` unit `(u, v)`. -/
theorem pell_square_class_iff {d x y : ℤ} (_hxy : x ^ 2 - d * y ^ 2 = 1) :
    (∃ u v : ℤ, u ^ 2 - d * v ^ 2 = -1 ∧ x = u ^ 2 + d * v ^ 2 ∧ y = 2 * u * v) ↔
      (∃ u v : ℤ, x - 1 = 2 * u ^ 2 ∧ x + 1 = 2 * d * v ^ 2 ∧ y = 2 * u * v) := by
  constructor
  · rintro ⟨u, v, huv, hx, hy⟩
    refine ⟨u, v, ?_, ?_, hy⟩ <;> linarith
  · rintro ⟨u, v, hxm, hxp, hy⟩
    refine ⟨u, v, ?_, ?_, hy⟩ <;> linarith

/-- Index-three order norm invariance: cubing a unit preserves norm `-1`.
Since `[O_K^× : ℤ[√d]^×] ∈ {1, 3}`, `N(ε_K) = -1` iff `x^2 - d * y^2 = -1` is solvable in `ℤ`. -/
theorem neg_one_norm_cube_iff (d : ℤ) (u : ℤ × ℤ)
    (hunit : pellNorm d u = 1 ∨ pellNorm d u = -1) :
    pellNorm d (pellPow d u 3) = -1 ↔ pellNorm d u = -1 := by
  rw [pellNorm_pow]
  rcases hunit with h | h <;> rw [h] <;> norm_num

end TruthMines.NegativePellStevenhagen
