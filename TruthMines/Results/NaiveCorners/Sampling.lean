module

public import TruthMines.Results.NaiveCorners.Statement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Finite averages and independent uniform samples -/
@[expose] public section

noncomputable section
namespace TruthMines.Results.NaiveCorners
open Finset
open scoped BigOperators

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

lemma avg_eq {f h : X → ℝ} (p : ∀ i, f i = h i) : (𝔼 i, f i) = 𝔼 i, h i :=
  expect_congr rfl fun i _ => p i

lemma avg_le {f h : X → ℝ} (p : ∀ i, f i ≤ h i) : (𝔼 i, f i) ≤ 𝔼 i, h i :=
  expect_le_expect fun i _ => p i

lemma bound [Nonempty X] {f : X → ℝ} {a : ℝ} (h : ∀ i, f i ≤ a) : (𝔼 i, f i) ≤ a :=
  expect_le univ_nonempty fun i _ => h i

lemma swap3 (f : X → Y → Z → ℝ) :
    (𝔼 x, 𝔼 y, 𝔼 z, f x y z) = 𝔼 z, 𝔼 x, 𝔼 y, f x y z := by
  rw [expect_comm (f := fun z x => 𝔼 y, f x y z)]
  exact avg_eq fun _ => expect_comm ..

lemma sq_avg (f : X → ℝ) :
    (𝔼 x, f x)^2 = 𝔼 x, 𝔼 y, f x * f y := by rw [sq, Fintype.expect_mul_expect]

lemma jensen [Nonempty X] (f : X → ℝ) : (𝔼 i, f i)^2 ≤ 𝔼 i, f i^2 := by
  simpa only [one_mul, one_pow, Fintype.expect_const] using
    expect_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ)) f

lemma contract [Nonempty X] [Nonempty Y] (f v : X → Y → ℝ) (hf : ∀ x y, |f x y| ≤ 1) :
    (𝔼 x, 𝔼 y, f x y * v x y)^2 ≤ 𝔼 x, 𝔼 y, v x y ^ 2 := by
  refine (jensen _).trans (avg_le fun x => (jensen _).trans (avg_le fun y => ?_))
  rw [mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (by
    simpa using pow_le_pow_left₀ (abs_nonneg _) (hf x y) 2)

lemma prod_bound {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a*b| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans hb

lemma square_bound {a : ℝ} (ha : |a| ≤ 1) : a^2 ≤ 1 := by
  simpa using pow_le_pow_left₀ (abs_nonneg _) ha 2

lemma avg_abs [Nonempty X] {f : X → ℝ} (hf : ∀ x, |f x| ≤ 1) : |𝔼 x, f x| ≤ 1 :=
  (abs_expect_le _ _).trans (bound hf)

variable {G : Type*} [Group G] [Fintype G] {n : ℕ}

lemma avg_right (g : G) (f : G → ℝ) : (𝔼 x, f (x*g)) = 𝔼 x, f x :=
  Fintype.expect_equiv (Equiv.mulRight g) _ _ fun _ => rfl

private lemma independent (K : G → G → ℝ) (i j : Fin n) (h : i ≠ j) :
    (𝔼 b : Fin n → G, K (b i) (b j)) = 𝔼 x, 𝔼 y, K x y := by
  let t (x y : G) (k : Fin n) := if k = i then x else y
  have shift (x y : G) : (𝔼 b : Fin n → G, K (x*b i) (y*b j)) =
      (𝔼 b : Fin n → G, K (b i) (b j)) := by
    refine Fintype.expect_equiv (Equiv.mulLeft (t x y)) _ _ fun b => ?_
    change K _ _ = K (t x y i * b i) (t x y j * b j)
    simp [t,h.symm]
  trans 𝔼 x, 𝔼 y, 𝔼 b : Fin n → G, K (x*b i) (y*b j)
  · simp_rw [shift,Fintype.expect_const]
  rw [swap3]
  simp_rw [avg_right _ (K _)]
  rw [← Fintype.expect_const (ι := Fin n → G) (𝔼 x, 𝔼 y, K x y)]
  exact avg_eq fun b => avg_right (b i) (fun x => 𝔼 y, K x y)

/-- Sampling a two-variable expression on the same tuple costs one diagonal term.
Only a diagonal bound and a bound for two independent draws are needed. -/
lemma sample [NeZero n] (K : G → G → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (diag : ∀ x, K x x ≤ 1) (off : (𝔼 x, 𝔼 y, K x y) ≤ a) :
    (𝔼 b : Fin n → G, 𝔼 i, 𝔼 j, K (b i) (b j)) ≤ 1 / (n:ℝ) + a := by
  rw [← swap3 (fun i j (b : Fin n → G) => K (b i) (b j))]
  refine bound fun i => ?_
  trans 𝔼 j : Fin n, ((if i = j then (1:ℝ) else 0) + a)
  · refine avg_le fun j => ?_
    by_cases h : i = j
    · subst j
      simp only [ite_true]
      exact bound fun b => (diag _).trans (le_add_of_nonneg_right ha)
    · rw [ite_eq_right h,zero_add,independent K i j h]
      exact off
  rw [expect_add_distrib, Fintype.expect_const, Fintype.expect_eq_sum_div_card]
  simp

end TruthMines.Results.NaiveCorners
