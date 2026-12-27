module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Averaging local singlet projections over cycle flips

The triangle hypotheses are the two spectral identities of the three
pair projections on three defining spins. The six-port sum rules use
the spin-zero sector. The last bound averages over permutations, so it
also applies to a vector with arbitrary state on the remaining ports.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.PrismColor

open Finset
open scoped RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The variables are the images of one vector by a pair projector
and by the sum of all three pair projectors. -/
structure Triangle (x p t : H) : Prop where
  pair : ⟪p, p⟫ = ⟪x, p⟫
  sum : 2 * ⟪t, t⟫ = 3 * ⟪x, t⟫
  includePair : 2 * ⟪t, p⟫ = 3 * ⟪x, p⟫

namespace Triangle

variable {x p t : H} (h : Triangle x p t)

include h

theorem boundPair : ⟪x, p⟫ ≤ ⟪x, x⟫ := by
  have hh := real_inner_self_nonneg (x := x-p)
  rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm x p] at hh
  linarith only [hh, h.pair]

theorem upper : 2 * ⟪x, t⟫ ≤ 3 * ⟪x, x⟫ := by
  have hh := real_inner_self_nonneg (x := (3:ℝ) • x - (2:ℝ) • t)
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm x t] at hh
  linarith only [hh, h.sum]

theorem lower : 3 * ⟪x, p⟫ ≤ 2 * ⟪x, t⟫ := by
  have hh := real_inner_self_nonneg (x := (2:ℝ) • t - (3:ℝ) • p)
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm t p] at hh
  linarith only [hh, h.sum, h.pair, h.includePair]

theorem monochrome : (⟪x, x⟫ + ⟪x, t⟫) / 4 ≤ 5/8 * ⟪x, x⟫ := by
  linarith only [h.upper]

/-- Two fixed ports have one color and the third has the other.
The sum u over its three free partners is obtained by subtracting
the two fixed partners from the single-port sum rule. -/
theorem split {u : ℝ} (hport : u + ⟪x, t⟫ - ⟪x, p⟫ = 2 * ⟪x, x⟫) :
    (⟪x, p⟫ + u) / 4 ≤ 5/8 * ⟪x, x⟫ := by
  linarith only [hport, h.lower, h.boundPair]

end Triangle

/-- Each unordered pair occurs twice among all even choices of a
color on six ports. The two constant choices give the identity. -/
theorem six {x m : ℝ} (inc : Fin 6 → ℝ)
    (hr : ∀ i, inc i = 2*x) (hs : ∑ i, inc i = 2*m) :
    (2*x + 2*m) / 32 = 7/16*x := by
  simp only [hr, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  norm_num at hs
  linarith only [hs]

variable {A K : Type*} [Fintype A] [Fintype K] [Nonempty K]

/-- Apply the last selected vertex first. Earlier projector choices
are held fixed by the permutations used in the local comparison. -/
theorem average (flip : K → Equiv.Perm A) (f g : A → ℝ) (r : ℝ)
    (h : ∀ a, ∑ k, f (flip k a) ≤ Fintype.card K * (r * g a)) :
    ∑ a, f a ≤ r * ∑ a, g a := by
  have hp : 0 < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos
  apply le_of_mul_le_mul_left _ hp
  calc
    _ = ∑ k : K, ∑ a, f (flip k a) := by
      simp only [Equiv.sum_comp, sum_const, card_univ, nsmul_eq_mul]
    _ = ∑ a, ∑ k, f (flip k a) := sum_comm
    _ ≤ ∑ a, (Fintype.card K : ℝ) * (r * g a) := sum_le_sum fun a _ => h a
    _ = _ := by rw [← mul_sum, ← mul_sum]

end TruthMines.Core.MeasureTheory.GaugeTheory.PrismColor
