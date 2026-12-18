module

public import TruthMines.ContinuedFractions.Expansion
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Projective.Spec
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Shifts and nonquadratic values
-/

@[expose] public section
noncomputable section

namespace TruthMines.ContinuedFractions

open Core.NumberTheory.Transcendence.CurvePeriods Core.Combinatorics.Words

/-- No nonzero rational polynomial of degree at most two vanishes at x. -/
def Nonquadratic (x : ℝ) : Prop :=
  ∀ a b c : ℚ, (a : ℝ) + b*x + c*x^2 = 0 → a = 0 ∧ b = 0 ∧ c = 0

theorem Nonquadratic.linear {x : ℝ} (h : Nonquadratic x)
    {a b : ℚ} (he : (a : ℝ) + b*x = 0) : a = 0 ∧ b = 0 := by
  obtain ⟨ha,hb,_⟩ := h a b 0 (by simpa using he)
  exact ⟨ha,hb⟩

private theorem next_nonquadratic {x y : ℝ} {a : ℤ}
    (h : Nonquadratic x) (he : x * (a + y) = 1) : Nonquadratic y := by
  intro r s t ht
  have hh : (t : ℝ) + ((s-2*t*a : ℚ) : ℝ)*x +
      ((r-s*a+t*a^2 : ℚ) : ℝ)*x^2 = 0 := by
    push_cast
    linear_combination x^2 * ht - ((s : ℝ)*x + t*(1+x*(y-a))) * he
  obtain ⟨h₁,h₂,h₃⟩ := h _ _ _ hh
  simp only [h₁, mul_zero, zero_mul, sub_zero, add_zero] at h₂ h₃
  exact ⟨by simpa [h₂] using h₃,h₂,h₁⟩

variable {d : ℕ → ℤ} {b : ℕ} {x : ℕ → ℝ}

def tail {A : Type} (x : ℕ → A) (i j : ℕ) := x (i+j)

theorem Alphabet.tail (hd : Alphabet d b) (i : ℕ) :
    Alphabet (ContinuedFractions.tail d i) b := fun _ => hd _

theorem tail_block (i j k : ℕ) : block (tail d i) k j = block d k (i+j) := by
  funext t
  simp only [block, tail, add_assoc]

namespace Expansion

variable (hx : Expansion d x)
include hx

theorem tail (i : ℕ) :
    Expansion (ContinuedFractions.tail d i) (ContinuedFractions.tail x i) :=
  ⟨fun _ => hx.range _, fun j => by simpa [ContinuedFractions.tail, add_assoc] using hx.step (i+j)⟩

theorem nonquadratic (h : Nonquadratic (x 0)) (i : ℕ) : Nonquadratic (x i) := by
  induction i with
  | zero => exact h
  | succ i ih => exact next_nonquadratic ih (hx.step i)

theorem period (h : x 0 ∈ PeriodReal) (i : ℕ) : x i ∈ PeriodReal := by
  induction i with
  | zero => exact h
  | succ i ih =>
    have he : x (i+1) = (x i)⁻¹ - d i := by
      rw [inv_eq_of_mul_eq_one_right (hx.step i)]
      ring
    rw [he]
    exact sub_mem (inv_mem ih) (intCast_mem _ _)

end Expansion
end TruthMines.ContinuedFractions
