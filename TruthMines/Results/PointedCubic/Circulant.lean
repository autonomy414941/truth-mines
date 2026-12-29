module

public import TruthMines.Results.PointedCubic.Statement
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! The inverse of the cyclic recurrence. Its denominator is 145. -/

public section

namespace TruthMines.Results.PointedCubic

variable {M : Type*} [AddCommGroup M] [Module ℚ M]

private theorem inverse (a b c d e f g : M)
    (h0 : a + c + d + e - f + g + g = 0)
    (h1 : b + d + e + f - g + a + a = 0)
    (h2 : c + e + f + g - a + b + b = 0)
    (h3 : d + f + g + a - b + c + c = 0)
    (h4 : e + g + a + b - c + d + d = 0)
    (h5 : f + a + b + c - d + e + e = 0)
    (h6 : g + b + c + d - e + f + f = 0) : a = 0 := by
  have h : (145 : ℚ) • a = 0 := by
    linear_combination (norm := module)
      (57 : ℚ) • h0 + (22 : ℚ) • h1 - (78 : ℚ) • h2 -
      (53 : ℚ) • h3 - (23 : ℚ) • h4 + (42 : ℚ) • h5 + (62 : ℚ) • h6
  rw [← one_smul ℚ a, show (1 : ℚ) = (1 / 145) * 145 by norm_num,
    mul_smul, h, smul_zero]

theorem recurrence (E : Fin 7 → M)
    (h : ∀ i, E i + E (i+2) + E (i+3) + E (i+4) - E (i+5) +
      E (i+6) + E (i+6) = 0) (i : Fin 7) : E i = 0 := by
  have hs (j : Fin 7) := h (i+j)
  simp only [add_assoc i] at hs
  have zero : E (i+0) = E i := by rw [add_zero]
  rw [← zero]
  exact inverse (E (i+0)) (E (i+1)) (E (i+2)) (E (i+3))
    (E (i+4)) (E (i+5)) (E (i+6))
    (hs 0) (hs 1) (hs 2) (hs 3) (hs 4) (hs 5) (hs 6)

theorem solve (D E : Fin 7 → M)
    (h : ∀ i, D i + E i + E (i+3) = 0)
    (k : ∀ i, D (i+4) + E (i+5) + D (i+3) + D (i+6) = 0) :
    (∀ i, D i = 0) ∧ ∀ i, E i = 0 := by
  have hE : ∀ i, E i = 0 := by
    apply recurrence
    intro i
    have p := h (i+4)
    have q := h (i+3)
    have r := h (i+6)
    rw [add_assoc i, show (4 : Fin 7) + 3 = 0 by decide, add_zero] at p
    rw [add_assoc i, show (3 : Fin 7) + 3 = 6 by decide] at q
    rw [add_assoc i, show (6 : Fin 7) + 3 = 2 by decide] at r
    linear_combination (norm := module) p + q + r - k i
  refine ⟨fun i => ?_, hE⟩
  simpa only [hE, add_zero] using h i

end TruthMines.Results.PointedCubic
