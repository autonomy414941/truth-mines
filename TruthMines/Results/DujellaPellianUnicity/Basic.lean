module

public import TruthMines.Results.DujellaPellianUnicity.Statement
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.Ring.Int.Parity
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Dujella's Unicity Conjecture: Fundamental Solutions and Small-Norm Exclusion

For an integer `k ≥ 2`, Dujella's unicity conjecture (Problem 4.1 in Dujella's
December 1, 2026 *Open problems on Diophantine m-tuples and elliptic curves*)
asserts that the Pellian equation

`x^2 - (k^2 + 1) * y^2 = k^2`

admits at most one integer solution `(x, y)` satisfying `0 < x` and `0 < y < k - 1`.
-/

@[expose] public section

namespace TruthMines.Results.DujellaPellianUnicity

/-- Every `k` admits the trivial solution `(k, 0)`. -/
theorem isDujellaPellSolution_trivial (k : ℤ) :
    IsDujellaPellSolution k k 0 := by
  unfold IsDujellaPellSolution
  ring

/-- Every `k` admits the universal boundary solution `(k^2 - k + 1, k - 1)`. -/
theorem isDujellaPellSolution_boundary (k : ℤ) :
    IsDujellaPellSolution k (k ^ 2 - k + 1) (k - 1) := by
  unfold IsDujellaPellSolution
  ring

/-- For every `m ≥ 2`, `k = 2 * m^2` admits the explicit exceptional solution
`(m * (2 * m^2 + 1), m)` in the strip `0 < y < k - 1`. -/
theorem isExceptionalDujellaSolution_two_mul_sq {m : ℤ} (hm : 2 ≤ m) :
    IsExceptionalDujellaSolution (2 * m ^ 2) (m * (2 * m ^ 2 + 1)) m := by
  refine ⟨?_, ?_, by omega, ?_⟩
  · unfold IsDujellaPellSolution
    ring
  · have : 0 < 2 * m ^ 2 + 1 := by positivity
    exact mul_pos (by omega) this
  · nlinarith

/-- Two solutions `(x, y)` and `(x', y')` lie in the same Pell unit class modulo `k^2`. -/
def PellEquiv (k x y x' y' : ℤ) : Prop :=
  (k ^ 2 : ℤ) ∣ (x * x' - (k ^ 2 + 1) * y * y') ∧
  (k ^ 2 : ℤ) ∣ (x * y' - y * x')

theorem pellEquiv_refl (k x y : ℤ) (h : IsDujellaPellSolution k x y) :
    PellEquiv k x y x y := by
  refine ⟨⟨1, ?_⟩, ⟨0, by ring⟩⟩
  unfold IsDujellaPellSolution at h
  linarith

theorem pellEquiv_symm {k x y x' y' : ℤ} (h : PellEquiv k x y x' y') :
    PellEquiv k x' y' x y := by
  rcases h with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  refine ⟨⟨a, by linarith⟩, ⟨-b, by linarith⟩⟩

/-- Brahmagupta-Pell composition identity for solutions of `X^2 - (k^2 + 1) Y^2 = k^2`. -/
theorem brahmagupta_pell_identity (k x y x' y' : ℤ) :
    (x * x' - (k ^ 2 + 1) * y * y') ^ 2 - (k ^ 2 + 1) * (x * y' - y * x') ^ 2 =
      (x ^ 2 - (k ^ 2 + 1) * y ^ 2) * (x' ^ 2 - (k ^ 2 + 1) * y' ^ 2) := by
  ring

private lemma lt_of_sq_lt_sq_nonneg {a b : ℤ} (hb : 0 ≤ b) (h : a ^ 2 < b ^ 2) : a < b := by
  by_contra hge
  have hge : b ≤ a := le_of_not_gt hge
  have : b ^ 2 ≤ a ^ 2 := by nlinarith
  linarith

/-- Sharp small-norm exclusion (generalizing Fujita 2006 / Le-Srinivasan Lemma 3.8
from `|N| ≤ k` to the exact threshold `|N| < 2 * k`): for `k ≥ 1`, there is no
coprime pair `(X, Y)` solving `X^2 - (k^2 + 1) * Y^2 = N` with `1 < |N| < 2 * k`. -/
theorem no_coprime_pell_of_abs_lt_two_mul :
    ∀ (Y_nat : ℕ) {k X Y N : ℤ},
      1 ≤ k →
      Y.natAbs = Y_nat →
      IsCoprime X Y →
      X ^ 2 - (k ^ 2 + 1) * Y ^ 2 = N →
      1 < |N| →
      |N| < 2 * k →
      False
  | 0, k, X, Y, N, _hk, hYnat, hcop, hsol, hN1, _hN2 => by
      have hY0 : Y = 0 := Int.natAbs_eq_zero.mp hYnat
      subst hY0
      have hXunit : IsUnit X := by
        simpa [isCoprime_zero_right] using hcop
      have hXsq : X ^ 2 = 1 := by
        rcases Int.isUnit_iff.mp hXunit with rfl | rfl <;> norm_num
      have hN_eq : N = 1 := by linarith
      rw [hN_eq] at hN1
      norm_num at hN1
  | n + 1, k, X, Y, N, hk, hYnat, hcop, hsol, hN1, hN2 => by
      have hYa_eq : |Y| = ((n + 1 : ℕ) : ℤ) := by
        rw [← Int.natCast_natAbs, hYnat]
      have hYa_pos : 1 ≤ |Y| := by
        rw [hYa_eq]
        exact_mod_cast Nat.succ_pos n
      have hXa_nonneg : 0 ≤ |X| := abs_nonneg X
      have hsol_a : |X| ^ 2 - (k ^ 2 + 1) * |Y| ^ 2 = N := by
        rw [sq_abs, sq_abs]
        exact hsol
      have hN_bounds : -(2 * k) < N ∧ N < 2 * k := abs_lt.mp hN2
      have hYa2_ge : 1 ≤ |Y| ^ 2 := by nlinarith
      have hlow_sq : ((k - 1) * |Y|) ^ 2 < |X| ^ 2 := by
        have hid : |X| ^ 2 - ((k - 1) * |Y|) ^ 2 = N + 2 * k * |Y| ^ 2 := by
          linear_combination hsol_a
        have hpos : 0 < N + 2 * k * |Y| ^ 2 := by nlinarith [hN_bounds.1]
        linarith
      have hhigh_sq : |X| ^ 2 < ((k + 1) * |Y|) ^ 2 := by
        have hid : ((k + 1) * |Y|) ^ 2 - |X| ^ 2 = 2 * k * |Y| ^ 2 - N := by
          linear_combination -hsol_a
        have hpos : 0 < 2 * k * |Y| ^ 2 - N := by nlinarith [hN_bounds.2]
        linarith
      have hlow : (k - 1) * |Y| < |X| :=
        lt_of_sq_lt_sq_nonneg hXa_nonneg hlow_sq
      have hhigh : |X| < (k + 1) * |Y| :=
        lt_of_sq_lt_sq_nonneg (by positivity) hhigh_sq
      let X' : ℤ := k * |X| - (k ^ 2 + 1) * |Y|
      let Y' : ℤ := |X| - k * |Y|
      have hY'_abs : |Y'| < |Y| := by
        rw [abs_lt]
        dsimp [Y']
        constructor <;> linarith
      have hY'_nat_lt : Y'.natAbs < n + 1 := by
        have h1 : (Y'.natAbs : ℤ) < ((n + 1 : ℕ) : ℤ) := by
          rw [Int.natCast_natAbs, ← hYa_eq]
          exact hY'_abs
        exact_mod_cast h1
      have hsol' : X' ^ 2 - (k ^ 2 + 1) * Y' ^ 2 = -N := by
        dsimp [X', Y']
        linear_combination -hsol_a
      have hcop_a : IsCoprime |X| |Y| := by
        rcases le_or_gt 0 X with hX0 | hX0 <;> rcases le_or_gt 0 Y with hY0 | hY0
        · simpa [abs_of_nonneg hX0, abs_of_nonneg hY0] using hcop
        · simpa [abs_of_nonneg hX0, abs_of_neg hY0] using hcop.neg_right
        · simpa [abs_of_neg hX0, abs_of_nonneg hY0] using hcop.neg_left
        · simpa [abs_of_neg hX0, abs_of_neg hY0] using hcop.neg_left.neg_right
      have hcop' : IsCoprime X' Y' := by
        rcases hcop_a with ⟨a, b, hab⟩
        refine ⟨a * (-k) + b * (-1), a * (k ^ 2 + 1) + b * k, ?_⟩
        dsimp [X', Y']
        linear_combination hab
      have hN1' : 1 < |-N| := by simpa [abs_neg] using hN1
      have hN2' : |-N| < 2 * k := by simpa [abs_neg] using hN2
      exact no_coprime_pell_of_abs_lt_two_mul Y'.natAbs hk rfl hcop' hsol' hN1' hN2'
termination_by Y_nat => Y_nat
decreasing_by exact hY'_nat_lt

/-- Convenient wrapper around `no_coprime_pell_of_abs_lt_two_mul`. -/
theorem no_coprime_pell_small_norm {k X Y N : ℤ} (hk : 1 ≤ k)
    (hcop : IsCoprime X Y) (hsol : X ^ 2 - (k ^ 2 + 1) * Y ^ 2 = N)
    (hN1 : 1 < |N|) (hN2 : |N| < 2 * k) : False :=
  no_coprime_pell_of_abs_lt_two_mul Y.natAbs hk rfl hcop hsol hN1 hN2

/-- Two positive solutions `(x, y)` and `(x', y')` in `0 < y, y' < k` satisfying
`k^2 ∣ (x * y' - y * x')` must coincide (cf. Le-Srinivasan Definition 3.1). -/
theorem eq_of_dvd_cross_of_lt {k x y x' y' : ℤ} (hk : 2 ≤ k)
    (hsol : IsDujellaPellSolution k x y) (hsol' : IsDujellaPellSolution k x' y')
    (hdvd : (k ^ 2 : ℤ) ∣ (x * y' - y * x'))
    (hx : 0 < x) (hx' : 0 < x') (hy : 0 < y) (hy' : 0 < y')
    (hylt : y < k) (hy'lt : y' < k) :
    x = x' ∧ y = y' := by
  unfold IsDujellaPellSolution at hsol hsol'
  rcases hdvd with ⟨v, hv⟩
  have hx_gt : k * y < x := by
    apply lt_of_sq_lt_sq_nonneg (le_of_lt hx)
    have : x ^ 2 - (k * y) ^ 2 = k ^ 2 + y ^ 2 := by linear_combination hsol
    have : 0 < k ^ 2 + y ^ 2 := by positivity
    linarith
  have hx'_gt : k * y' < x' := by
    apply lt_of_sq_lt_sq_nonneg (le_of_lt hx')
    have : x' ^ 2 - (k * y') ^ 2 = k ^ 2 + y' ^ 2 := by linear_combination hsol'
    have : 0 < k ^ 2 + y' ^ 2 := by positivity
    linarith
  have hsum_pos : 0 < x * y' + y * x' := by positivity
  have hsum_gt : 2 * k * y * y' < x * y' + y * x' := by
    have h1 : k * y * y' < x * y' := mul_lt_mul_of_pos_right hx_gt hy'
    have h2 : k * y' * y < x' * y := mul_lt_mul_of_pos_right hx'_gt hy
    linarith
  have hsq_diff : (x * y' - y * x') * (x * y' + y * x') = k ^ 2 * (y' ^ 2 - y ^ 2) := by
    linear_combination y' ^ 2 * hsol - y ^ 2 * hsol'
  have hv_zero : v = 0 := by
    by_contra hv0
    rcases lt_or_gt_of_ne hv0 with hv_neg | hv_pos
    · have hle : x * y' - y * x' ≤ -(k ^ 2) := by
        rw [hv]
        have : 0 ≤ k ^ 2 := by positivity
        nlinarith
      have hprod_le : (x * y' - y * x') * (x * y' + y * x') < -(k ^ 2 * (2 * k * y * y')) := by
        have h1 : (-(k ^ 2)) * (x * y' + y * x') < (-(k ^ 2)) * (2 * k * y * y') := by
          have hk2n : -(k ^ 2) < 0 := by
            have : 0 < k ^ 2 := by positivity
            linarith
          exact mul_lt_mul_of_neg_left hsum_gt hk2n
        have h2 : (x * y' - y * x') * (x * y' + y * x') ≤ (-(k ^ 2)) * (x * y' + y * x') :=
          mul_le_mul_of_nonneg_right hle (le_of_lt hsum_pos)
        linarith
      have hrhs_gt : -(k ^ 2 * (2 * k * y * y')) < k ^ 2 * (y' ^ 2 - y ^ 2) := by
        have hk2p : 0 < k ^ 2 := by positivity
        have : -(2 * k * y * y') < y' ^ 2 - y ^ 2 := by
          have : y ^ 2 < 2 * k * y * y' := by
            have : y < 2 * k * y' := by nlinarith
            nlinarith
          nlinarith
        have hmul := mul_lt_mul_of_pos_left this hk2p
        linarith
      linarith
    · have hge : k ^ 2 ≤ x * y' - y * x' := by
        rw [hv]
        have : 0 ≤ k ^ 2 := by positivity
        nlinarith
      have hprod_gt : k ^ 2 * (2 * k * y * y') < (x * y' - y * x') * (x * y' + y * x') := by
        have h1 : k ^ 2 * (2 * k * y * y') < k ^ 2 * (x * y' + y * x') := by
          have hk2p : 0 < k ^ 2 := by positivity
          exact mul_lt_mul_of_pos_left hsum_gt hk2p
        have h2 : k ^ 2 * (x * y' + y * x') ≤ (x * y' - y * x') * (x * y' + y * x') :=
          mul_le_mul_of_nonneg_right hge (le_of_lt hsum_pos)
        linarith
      have hrhs_lt : k ^ 2 * (y' ^ 2 - y ^ 2) < k ^ 2 * (2 * k * y * y') := by
        have hk2p : 0 < k ^ 2 := by positivity
        have : y' ^ 2 - y ^ 2 < 2 * k * y * y' := by
          have : y' ^ 2 < 2 * k * y * y' := by
            have : y' < 2 * k * y := by nlinarith
            nlinarith
          nlinarith
        have hmul := mul_lt_mul_of_pos_left this hk2p
        linarith
      linarith
  subst hv_zero
  have hxy : x * y' = y * x' := by linarith
  rw [show x * y' - y * x' = 0 by linarith, zero_mul] at hsq_diff
  have hy2_eq : y' ^ 2 = y ^ 2 := by
    have hk2_ne : (k ^ 2 : ℤ) ≠ 0 := by positivity
    have : y' ^ 2 - y ^ 2 = 0 := (mul_eq_zero.mp hsq_diff.symm).resolve_left hk2_ne
    linarith
  have hy_eq : y = y' := by nlinarith
  subst hy_eq
  have hx_eq : x = x' := by
    apply mul_right_cancel₀ (ne_of_gt hy)
    linarith
  exact ⟨hx_eq, rfl⟩

/-- Two Pell-equivalent positive solutions in `0 < y, y' < k` must coincide. -/
theorem eq_of_pellEquiv_of_lt {k x y x' y' : ℤ} (hk : 2 ≤ k)
    (hsol : IsDujellaPellSolution k x y) (hsol' : IsDujellaPellSolution k x' y')
    (heq : PellEquiv k x y x' y')
    (hx : 0 < x) (hx' : 0 < x') (hy : 0 < y) (hy' : 0 < y')
    (hylt : y < k) (hy'lt : y' < k) :
    x = x' ∧ y = y' :=
  eq_of_dvd_cross_of_lt hk hsol hsol' heq.2 hx hx' hy hy' hylt hy'lt

end TruthMines.Results.DujellaPellianUnicity
