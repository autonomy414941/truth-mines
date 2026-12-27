module

public import TruthMines.Core.MeasureTheory.GaugeTheory.PrismColorProjection
import Mathlib.Tactic

/-!
# A price for iterated cycle flips

Deleting one vertex reduces four times the cycle rank minus the
edge count by at most ten or fourteen. The comparison uses only
permutations on the original assignment space, with a new averaged
bound at each deletion. No product distribution on vertices is required.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.PrismColor

open Finset

def potential (g m b : ℕ) := 4*g - (m+b)

inductive Size
  | three
  | five

def Size.cost : Size → ℝ
  | .three => 5/8
  | .five => 7/16

def Size.loss : Size → ℕ
  | .three => 10
  | .five => 14

theorem Size.nonneg (s : Size) : 0 ≤ s.cost := by cases s <;> norm_num [cost]

/-- r ports at the deleted vertex and j components of neighbors
in the graph that remains. If r ≥ 5 and j = 1, take five ports. -/
theorem deletion {g m b g' m' r j : ℕ} (hg : g+j = g'+r)
    (hm : m = m'+r) (hr : r ≤ 6) (hj : 1 ≤ j) :
    potential g m b ≤ potential g' m' b +
      (if 5 ≤ r ∧ j = 1 then Size.five else Size.three).loss := by
  unfold potential
  split <;> simp only [Size.loss] <;> omega

def price (t : ℕ) : ℝ :=
  if t = 0 then 1 else
    max (5/8 * price (t-10)) (7/16 * price (t-14))
termination_by t
decreasing_by all_goals omega

@[simp] theorem price_zero : price 0 = 1 := by rw [price]; simp

theorem price_pos (t : ℕ) : 0 < price t := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases ht : t = 0
    · simp [ht]
    rw [price, ite_eq_right ht]
    exact lt_max_of_lt_left (mul_pos (by norm_num) (ih (t-10) (by omega)))

theorem price_step (n : ℕ) : price (n+1) ≤ price n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      rw [price.eq_def 1, price_zero]
      norm_num
    have hs (k : ℕ) (hk : 0 < k) : price (n+1-k) ≤ price (n-k) := by
      by_cases h : n < k
      · rw [show n+1-k = n-k by omega]
      · rw [show n+1-k = n-k+1 by omega]
        exact ih _ (by omega)
    rw [price.eq_def (n+1), ite_eq_right (by omega), price.eq_def n, ite_eq_right hn]
    exact max_le_max (mul_le_mul_of_nonneg_left (hs 10 (by decide)) (by norm_num))
      (mul_le_mul_of_nonneg_left (hs 14 (by decide)) (by norm_num))

theorem price_decreasing : Antitone price := antitone_nat_of_succ_le price_step

theorem step (s : Size) {n m : ℕ} (h : n ≤ m+s.loss) :
    s.cost * price m ≤ price n := by
  have hs : s.cost * price m ≤ s.cost * price (n-s.loss) :=
    mul_le_mul_of_nonneg_left (price_decreasing (by omega)) s.nonneg
  apply hs.trans
  by_cases hn : n = 0
  · subst n
    cases s <;> norm_num [Size.cost, Size.loss]
  rw [price.eq_def n, ite_eq_right hn]
  cases s
  · exact le_max_left _ _
  · exact le_max_right _ _

variable {A : Type*} [Fintype A]

/-- Each link in this certificate allows its own family of flips.
A later vertex may use fewer ports than its degree in the original
graph. The inductive parameter bounds the original excess. -/
inductive Reduction (A : Type*) (u : A → ℝ) : ℕ → (A → ℝ) → Prop
  | done : Reduction A u 0 u
  | pay {f g : A → ℝ} {n m l : ℕ} (s : Size) (flip : Fin (l+1) → Equiv.Perm A)
      (localBound : ∀ a, ∑ k, f (flip k a) ≤ Fintype.card (Fin (l+1)) * (s.cost * g a))
      (rank : n ≤ m+s.loss) (tail : Reduction A u m g) : Reduction A u n f

theorem Reduction.total {u f : A → ℝ} {n : ℕ} (h : Reduction A u n f)
    (hu : ∀ a, 0 ≤ u a) : ∑ a, f a ≤ price n * ∑ a, u a := by
  induction h with
  | done => simp
  | pay s flip bound rank _ ih =>
    exact (average flip _ _ _ bound).trans
      ((mul_le_mul_of_nonneg_left ih s.nonneg).trans
        ((mul_assoc _ _ _).ge.trans (mul_le_mul_of_nonneg_right
          (step s rank) (sum_nonneg fun a _ => hu a))))

end TruthMines.Core.MeasureTheory.GaugeTheory.PrismColor
