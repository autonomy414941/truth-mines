module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.Linarith

/-!
# Action bound from two shells around a link

The two nonnegative exchange costs are denoted by B and C. Their lower
bounds come from the octahedral graph, before and after extending both
ends of the link. The constants below exceed the growth rate per unit
Wilson coupling of a four-dimensional box of fixed physical size.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.WilsonStaple

/-- This exponent leaves room to sum over all links in physical volume. -/
theorem rate_lt : 12 * Real.pi ^ 2 / 11 < (4043 : ℝ) / 375 := by
  nlinarith [Real.pi_pos, Real.pi_lt_d4]

/-- Three choices of coefficients in the exchange inequality give a lower
bound on the action for both small staples and nearly opposite links. -/
theorem optimize {S d h D y z u x B C : ℝ}
    (hh : 0 ≤ h) (hd : d ≤ h) (hD : 0 ≤ D)
    (hu : u ^ 2 = 1 - h ^ 2 / 36)
    (hs : 6 - d + 19 * D + 12 * (y - h / 6) ^ 2 +
          (3 / 2) * (z - y) ^ 2 + B + C / 3 ≤ S)
    (ht : 6 - d + 19 * D + 12 * (u - x) ^ 2 + B ≤ S)
    (hb : ∀ a : ℝ, 0 ≤ a → a < 1 →
      6 * (a * (1 - D - y ^ 2) - a / (1 - a) * D) ≤ B)
    (hc : ∀ a : ℝ, 0 ≤ a → a < 1 →
      6 * (a * (1 - D - z ^ 2) - a / (1 - a) * D) ≤ C)
    (hx : 6 * (19 / 25 * x ^ 2 - 19 / 6 * D) ≤ B)
    (bad : h ≤ 1 / 5 ∨ d ≤ -(5 / 6) * h) :
    4043 / 375 ≤ S := by
  have h₁ : 11 - d - 7 * h ^ 2 / 15 ≤ S := by
    linarith only [hs, hb (2/3) (by norm_num) (by norm_num),
      hc (1/2) (by norm_num) (by norm_num),
      sq_nonneg (z - 3*y), sq_nonneg (y - 2*h/5)]
  rcases bad with he | he
  · nlinarith only [h₁, hd, he, hh]
  rcases le_total h (3 / 2) with hlo | hlo
  · nlinarith only [h₁, he, hh, hlo]
  rcases le_total h (13 / 4) with hhi | hhi
  · have h₂ : 6 - d + 9/2 - 61 * h ^ 2 / 297 ≤ S := by
      linarith only [hs, hD, hb (7/10) (by norm_num) (by norm_num),
        hc (3/20) (by norm_num) (by norm_num),
        sq_nonneg (z - 5*y/4), sq_nonneg (y - 80*h/297)]
    nlinarith only [h₂, he, hlo, hhi]
  · have h₃ : 6 - d + 76/23 * u ^ 2 ≤ S := by
      linarith only [ht, hx, sq_nonneg (x - 50*u/69)]
    have hsix : h ≤ 6 := by nlinarith only [hu, sq_nonneg u]
    nlinarith only [h₃, hu, he, hhi, hsix]

end TruthMines.WilsonStaple
