module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Consecutive digits and fractional parts

Digits are numbered from zero after the radix point. Using floors
selects the terminating expansion at points with two expansions.
-/

@[expose] public section
noncomputable section

namespace TruthMines.MahlerPeriods.Digits

def block {α : Type} (d : ℕ → α) (t i : ℕ) : Fin t → α := fun r => d (i + r.val)

def pref (b : ℕ) (x : ℝ) (i : ℕ) : ℤ := ⌊(b : ℝ) ^ i * x⌋

def tail (b : ℕ) (x : ℝ) (i : ℕ) : ℝ := Int.fract ((b : ℝ) ^ i * x)

def code (b : ℕ) (x : ℝ) (t i : ℕ) : ℤ :=
  pref b x (i + t) - (b : ℤ) ^ t * pref b x i

/-- The base b digits after the radix point, for any real number. -/
def digit (b : ℕ) (x : ℝ) (i : ℕ) : ℤ := code b x 1 i

variable {b n i j : ℕ} {x : ℝ}

theorem tail_bounds (b : ℕ) (x : ℝ) (i : ℕ) : 0 ≤ tail b x i ∧ tail b x i < 1 :=
  ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

theorem tail_eq (b : ℕ) (x : ℝ) (i : ℕ) :
    tail b x i = (b : ℝ) ^ i * x - (pref b x i : ℝ) := rfl

theorem code_eq (b : ℕ) (x : ℝ) (t i : ℕ) :
    (code b x t i : ℝ) = (b : ℝ) ^ t * tail b x i - tail b x (i + t) := by
  rw [code, tail_eq, tail_eq, pow_add]
  push_cast
  ring

theorem code_bounds (hb : 1 < b) (x : ℝ) (t i : ℕ) :
    0 ≤ code b x t i ∧ code b x t i < (b : ℤ) ^ t := by
  have hp : 0 < (b : ℝ) ^ t := by positivity
  obtain ⟨h, h'⟩ := tail_bounds b x i
  obtain ⟨k, k'⟩ := tail_bounds b x (i + t)
  have hlo : (-1 : ℤ) < code b x t i := by
    suffices (-1 : ℝ) < (code b x t i : ℝ) by exact_mod_cast this
    rw [code_eq]
    linarith [mul_nonneg hp.le h]
  refine ⟨by omega, ?_⟩
  suffices (code b x t i : ℝ) < (b : ℝ) ^ t by exact_mod_cast this
  rw [code_eq]
  linarith [mul_lt_mul_of_pos_left h' hp]

theorem code_of_block (h : block (digit b x) n i = block (digit b x) n j) :
    code b x n i = code b x n j := by
  induction n with
  | zero => simp [code]
  | succ n ih =>
    have h₀ : block (digit b x) n i = block (digit b x) n j :=
      funext fun r => congrFun h r.castSucc
    have h₁ : digit b x (i + n) = digit b x (j + n) := congrFun h (Fin.last n)
    have he (k : ℕ) : code b x (n + 1) k = b * code b x n k + digit b x (k + n) := by
      simp only [digit, code, ← Nat.add_assoc, pow_succ]
      ring
    rw [he, he, ih h₀, h₁]

theorem tail_close (hb : 1 < b) (h : block (digit b x) n i = block (digit b x) n j) :
    |tail b x j - tail b x i| ≤ ((b : ℝ) ^ n)⁻¹ := by
  have he := congrArg (Int.cast : ℤ → ℝ) (code_of_block h)
  rw [code_eq, code_eq] at he
  have h₁ := tail_bounds b x (i + n)
  have h₂ := tail_bounds b x (j + n)
  rw [← one_div, le_div_iff₀ (by positivity), mul_comm, ← abs_of_pos (show 0 < (b : ℝ) ^ n by positivity),
    ← abs_mul, abs_le]
  constructor <;> linarith

end TruthMines.MahlerPeriods.Digits
