module

public import TruthMines.Results.ChainSandglass.Statement
public import TruthMines.Results.CancellativeDensity.Matrix
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Data.Fintype.BigOperators

/-!
# Weighted tests on one finite chain

The chain has letters 0 through d, inclusive. For each fixed
second letter y use a subprobability M(y,·) on possible joins,
and for fixed first letter x a subprobability N(x,·) on meets.
Their product at the two observed symbols must factor through
weights on x and y.
-/

@[expose] public section

noncomputable section

namespace TruthMines.ChainSandglass

open Finset Real
open scoped Classical


structure Test (d : ℕ) where
  r : Letter d → ℝ
  s : Letter d → ℝ
  M : Letter d → Letter d → ℝ
  N : Letter d → Letter d → ℝ
  r_bounds : ∀ x, 0 ≤ r x ∧ r x ≤ 1
  s_bounds : ∀ y, 0 ≤ s y ∧ s y ≤ 1
  m_nn : ∀ y z, 0 ≤ M y z
  n_nn : ∀ x z, 0 ≤ N x z
  m_sum : ∀ y, ∑ z, M y z ≤ 1
  n_sum : ∀ x, ∑ z, N x z ≤ 1
  factor : ∀ x y, M y (x ⊔ y) * N x (x ⊓ y) = r x * s y

variable {d : ℕ}

def delta (x z : Letter d) : ℝ := if z = x then 1 else 0

theorem delta_nonneg (x z : Letter d) : 0 ≤ delta x z := by
  unfold delta
  split <;> norm_num

theorem delta_sum (x : Letter d) : ∑ z, delta x z = 1 := by simp [delta]

theorem delta_bounds (x z : Letter d) : 0 ≤ delta x z ∧ delta x z ≤ 1 := by
  unfold delta
  split <;> norm_num

/-- Select a single pair of slices. -/
def single (u v : Letter d) : Test d where
  r := delta u
  s := delta v
  M := fun y z ↦ delta v y * delta (u ⊔ v) z
  N := fun x z ↦ delta u x * delta (u ⊓ v) z
  r_bounds := delta_bounds u
  s_bounds := delta_bounds v
  m_nn y z := mul_nonneg (delta_nonneg ..) (delta_nonneg ..)
  n_nn x z := mul_nonneg (delta_nonneg ..) (delta_nonneg ..)
  m_sum y := by rw [← mul_sum,delta_sum,mul_one]; exact (delta_bounds ..).2
  n_sum x := by rw [← mul_sum,delta_sum,mul_one]; exact (delta_bounds ..).2
  factor x y := by
    by_cases hx : x = u
    · subst x
      by_cases hy : y = v
      · subst y
        simp [delta]
      simp [delta,hy]
    simp [delta,hx]

theorem single_left (u v : Letter d) (f : Letter d → ℝ) :
    ∑ x, (single u v).r x * f x = f u := by simp [single,delta]

theorem single_right (u v : Letter d) (f : Letter d → ℝ) :
    ∑ y, (single u v).s y * f y = f v := by simp [single,delta]


end TruthMines.ChainSandglass
