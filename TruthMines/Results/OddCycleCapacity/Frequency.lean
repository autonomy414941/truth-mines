module

public import TruthMines.Results.OddCycleCapacity.Signals
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.NormNum

/-! Pairing complementary choices on the chain gives uniform lower
bounds for the two marker probabilities, without any asymptotics. -/

@[expose] public noncomputable section

open scoped Classical
namespace TruthMines.Results.OddCycleCapacity

variable {k m d e : ℕ}

def hi (A : Block k m d) (x : ℕ) := (A.table x).prob Pattern.high
def lo (A : Block k m d) (x : ℕ) := (A.table x).prob Pattern.low

structure Frequent (A : Block k m d) : Prop where
  high : m+1 ≤ k → ∀ x y, Valid m x → Valid m y → 2*m < x+y →
    1/2 ≤ hi A x + hi A y
  low : m+2 ≤ k → ∀ x y, Valid m x → Valid m y → x+y < 2*m →
    1/2 ≤ lo A x + lo A y
  center : m+3 ≤ k → ∀ x, Valid m x → x ≤ m → 1/8 ≤ lo A x

namespace Frequent

theorem leaf (hk : 0 < k) (hm : k ≤ m) : Frequent (Block.leaf hk hm) :=
  ⟨fun h => by omega, fun h => by omega, fun h => by omega⟩

variable (A : Block k (m+1) d) (B : Block k (2*m) e)

private theorem hi_step {x : ℕ} (hx : Valid m x) :
    hi (A.split B (High k m) (Low k m)) x =
    ((if m+1 = k ∧ k ≤ x then 1 else hi A x) + hi A (x+2)) / 2 := by
  simp only [hi, Block.split, Family.prob_two, Family.prob_high,
    A.half _ (hx.left _), B.half _ (hx.right _)]
  norm_num [High, L]
  split_ifs <;> ring

private theorem lo_step {x : ℕ} (hx : Valid m x) :
    lo (A.split B (High k m) (Low k m)) x =
    (lo A x + if m+2 = k ∧ x < m then 1 else lo A (x+2)) / 2 := by
  simp only [lo, Block.split, Family.prob_two, Family.prob_low,
    A.half _ (hx.left _), B.half _ (hx.right _)]
  norm_num [Low, L]
  split_ifs <;> ring

private theorem hi_nonneg (C : Block k m d) (x : ℕ) : 0 ≤ hi C x :=
  Family.prob_nonneg _ _

private theorem lo_nonneg (C : Block k m d) (x : ℕ) : 0 ≤ lo C x :=
  Family.prob_nonneg _ _

theorem extend (h : Frequent A) :
    Frequent (A.split B (High k m) (Low k m)) where
  high hk x y hx hy he := by
    rw [hi_step A B hx, hi_step A B hy]
    by_cases h' : m+1 = k
    · split_ifs <;> try omega
      all_goals linarith [hi_nonneg A x, hi_nonneg A y, hi_nonneg A (x+2), hi_nonneg A (y+2)]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      have h₁ := h.high (by omega) x (y+2) (by unfold Valid at *; omega)
        (by unfold Valid at *; omega) (by omega)
      have h₂ := h.high (by omega) (x+2) y (by unfold Valid at *; omega)
        (by unfold Valid at *; omega) (by omega)
      linarith
  low hk x y hx hy he := by
    rw [lo_step A B hx, lo_step A B hy]
    by_cases h' : m+2 = k
    · split_ifs <;> try omega
      all_goals linarith [lo_nonneg A x, lo_nonneg A y, lo_nonneg A (x+2), lo_nonneg A (y+2)]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      have h₁ := h.low (by omega) x (y+2) (by unfold Valid at *; omega)
        (by unfold Valid at *; omega) (by omega)
      have h₂ := h.low (by omega) (x+2) y (by unfold Valid at *; omega)
        (by unfold Valid at *; omega) (by omega)
      linarith
  center hk x hx he := by
    rw [lo_step A B hx, ite_eq_right (by omega)]
    have h₁ : Valid (m+1) x := by unfold Valid at *; omega
    linarith [h.low (by omega) x x h₁ h₁ (by omega), lo_nonneg A (x+2)]

/-- At least a sixteenth of the mass, after averaging the two branches. -/
theorem saving {C : Block k (2*m) d} (h : Frequent C) (hk : 2*m+3 ≤ k)
    {x : ℕ} (hx : Valid m x) : 1/8 ≤ lo C (R x 0) + hi C (R x 1) := by
  by_cases he : x ≤ m
  · exact (h.center hk _ (hx.right 0) (by simp [R]; omega)).trans
      (le_add_of_nonneg_right (hi_nonneg _ _))
  · have hh := h.high (by omega) _ _ (hx.right 1) (hx.right 1) (by simp [R]; omega)
    linarith [lo_nonneg C (R x 0)]

end Frequent
end TruthMines.Results.OddCycleCapacity
