module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Bounding the exceptional shape parameters on the real axis. -/
@[expose] public noncomputable section
namespace TruthMines.Results.RingSpinHolonomy

private lemma third_zero {a b c : ℂ} {r s z : ℝ}
    (hr : a + b*r + c*r^2 = 0) (hs : a + b*s + c*s^2 = 0)
    (hz : a + b*z + c*z^2 = 0)
    (hrs : r ≠ s) (hrz : r ≠ z) (hsz : s ≠ z) : a = c := by
  have hd : b+c*(r+s) = 0 := by
    apply (mul_eq_zero.mp (show (b+c*(r+s))*((r : ℂ)-s) = 0 by
      linear_combination hr - hs)).resolve_right
    exact sub_ne_zero.mpr (Complex.ofReal_injective.ne hrs)
  have he : b+c*(r+z) = 0 := by
    apply (mul_eq_zero.mp (show (b+c*(r+z))*((r : ℂ)-z) = 0 by
      linear_combination hr - hz)).resolve_right
    exact sub_ne_zero.mpr (Complex.ofReal_injective.ne hrz)
  have hc : c = 0 := by
    apply (mul_eq_zero.mp (show c*((s : ℂ)-z) = 0 by
      linear_combination hd - he)).resolve_right
    exact sub_ne_zero.mpr (Complex.ofReal_injective.ne hsz)
  simp [hc] at hd
  simpa [hc, hd] using hr

theorem quadratic_bound (a b c : ℂ) (h : a ≠ c) :
    ∃ B : Finset ℝ, B.card ≤ 2 ∧ ∀ x ∉ B, a+b*x+c*x^2 ≠ 0 := by
  classical
  by_cases hx : ∃ r : ℝ, a+b*r+c*r^2 = 0
  · obtain ⟨r, hr⟩ := hx
    by_cases hy : ∃ s : ℝ, r ≠ s ∧ a+b*s+c*s^2 = 0
    · obtain ⟨s, hrs, hs⟩ := hy
      refine ⟨{r,s}, by simp [hrs], fun z hz he => ?_⟩
      simp at hz
      exact h (third_zero hr hs he hrs (Ne.symm hz.1) (Ne.symm hz.2))
    · refine ⟨{r}, by simp, fun z hz he => ?_⟩
      exact hy ⟨z, Ne.symm (by simpa using hz), he⟩
  · exact ⟨∅, by simp, fun z _ he => hx ⟨z, he⟩⟩

end TruthMines.Results.RingSpinHolonomy
