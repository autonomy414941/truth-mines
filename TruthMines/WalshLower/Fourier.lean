module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fin.Basic

/-!
# Real Walsh coefficients on a finite sign cube
-/

@[expose] public section

noncomputable section

namespace TruthMines.WalshLower

open Finset Real
open scoped Classical BigOperators

variable {ι J : Type} [Fintype ι] [Fintype J] [DecidableEq ι]

/-- We use true for −1, false for +1. -/
def sgn (x : Bool) : ℝ := if x then -1 else 1

@[simp] theorem abs_sgn (x : Bool) : |sgn x| = 1 := by cases x <;> norm_num [sgn]

@[simp] theorem sgn_sq (x : Bool) : sgn x ^ 2 = 1 := by cases x <;> norm_num [sgn]

theorem sgn_inj : Function.Injective sgn := by
  intro a b
  cases a <;> cases b <;> norm_num [sgn]

/-- A mask is identified with the set of its true coordinates. -/
def wt (a : ι → Bool) : ℕ := ∑ i, if a i then 1 else 0

def bit (a x : Bool) : ℝ := if a then sgn x else 1

def chi (a x : ι → Bool) : ℝ := ∏ i, bit (a i) (x i)

/-- Normalized real Walsh coefficient. -/
def coeff (f : (ι → Bool) → ℝ) (a : ι → Bool) : ℝ := 𝔼 x, f x * chi a x

def Degree (f : (ι → Bool) → ℝ) (d : ℕ) : Prop :=
  ∀ a, d < wt a → coeff f a = 0

def energy (f : (ι → Bool) → ℝ) : ℝ := 𝔼 x, f x ^ 2

theorem expect_pi (f : ι → J → ℝ) :
    (𝔼 x : ι → J, ∏ i, f i (x i)) = ∏ i, 𝔼 y, f i y := by
  simp only [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Nat.cast_pow]
  rw [← Fintype.prod_sum f, prod_div_distrib, prod_const, card_univ]

omit [DecidableEq ι] in
@[simp] theorem abs_chi (a x : ι → Bool) : |chi a x| = 1 := by
  unfold chi
  rw [Finset.abs_prod]
  exact prod_eq_one fun i _ => by unfold bit; split <;> simp

omit [DecidableEq ι] in
theorem chi_comm (a x : ι → Bool) : chi a x = chi x a := by
  apply prod_congr rfl
  intro i _
  cases a i <;> cases x i <;> norm_num [bit, sgn]

theorem orthogonal (a b : ι → Bool) :
    (𝔼 x, chi a x * chi b x) = if a = b then 1 else 0 := by
  have he (r s : Bool) :
      (𝔼 x, bit r x * bit s x) = if r = s then 1 else 0 := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool]
    cases r <;> cases s <;> norm_num [bit, sgn]
  simp only [chi, ← prod_mul_distrib]
  rw [expect_pi (fun i x => bit (a i) x * bit (b i) x)]
  simp only [he]
  split
  · subst b; simp
  · rename_i h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

theorem inverse (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    ∑ a, coeff f a * chi a x = f x := by
  simp only [coeff, expect_mul, ← expect_sum_comm]
  have he (y : ι → Bool) :
      (∑ a, f y * chi a y * chi a x) =
        Fintype.card (ι → Bool) * (if y = x then f y else 0) := by
    simp only [mul_assoc, ← mul_sum, fun a => chi_comm a x, fun a => chi_comm a y]
    rw [← Fintype.card_mul_expect, orthogonal]
    split <;> ring
  simp only [he, ← mul_expect]
  rw [Fintype.card_mul_expect]
  simp

theorem parseval (f : (ι → Bool) → ℝ) : ∑ a, coeff f a ^ 2 = energy f := by
  calc
    _ = ∑ a, coeff f a * (𝔼 x, f x * chi a x) := by simp only [sq, coeff]
    _ = 𝔼 x, f x * ∑ a, coeff f a * chi a x := by
      simp only [mul_expect, mul_sum, ← expect_sum_comm]
      exact expect_congr rfl fun x _ => sum_congr rfl fun i _ => by ring
    _ = energy f := by simp only [inverse, energy, sq]

omit [DecidableEq ι] in
theorem wt_le (a : ι → Bool) : wt a ≤ Fintype.card ι := by
  calc
    _ ≤ ∑ _i : ι, 1 := sum_le_sum fun i _ => by split <;> simp
    _ = _ := by simp

theorem coeff_le (f : (ι → Bool) → ℝ) (a : ι → Bool) :
    |coeff f a| ≤ 𝔼 x, |f x| := by
  apply (abs_expect_le _ _).trans
  simp only [abs_mul, abs_chi, mul_one, le_refl]

end TruthMines.WalshLower
