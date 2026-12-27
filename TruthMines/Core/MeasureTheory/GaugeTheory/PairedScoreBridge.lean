module

public import TruthMines.Core.MeasureTheory.GaugeTheory.PairedScoreSlope
import Mathlib.Tactic

/-!
# An exit via comparison of marked plaquette means

The response comparison applies on subintervals as well as from
zero. Its conclusion is the near-cube test for the original Wilson
partition functions, even if only auxiliary observations are used
to estimate the plaquette responses.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.PairedScore

open _root_.MeasureTheory WilsonCorner MatchedAspect WilsonShapeTwo
open Filter Topology

variable {a b e C : ℝ} {s : ℕ} [NeZero s]

theorem variation (hab : a ≤ b)
    (h : ∀ t ∈ Set.Ico a b, |change s t| ≤ C) :
    |logRatio s b - logRatio s a| ≤ 2304 * (s:ℝ)^4 * C * (b-a) := by
  have hh : ∀ t ∈ Set.Icc a b, HasDerivWithinAt (logRatio s)
      (2304 * (s:ℝ)^4 * change s t) (Set.Icc a b) t :=
    fun t _ => (exact_response s t).hasDerivWithinAt
  have hg (t : ℝ) (ht : t ∈ Set.Ico a b) :
      ‖2304 * (s:ℝ)^4 * change s t‖ ≤ 2304 * (s:ℝ)^4 * C := by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2304 * (s:ℝ)^4)]
    exact mul_le_mul_of_nonneg_left (h t ht) (by positivity)
  rw [← Real.norm_eq_abs]
  exact norm_image_sub_le_of_norm_deriv_le_segment' hh hg b (Set.right_mem_Icc.mpr hab)

theorem at_zero (s : ℕ) [NeZero s] : logRatio s 0 = 0 := by
  have hi (L : Fin 4 → ℕ) [∀ d, NeZero (L d)] :
      AdaptiveSecant.pressure 2 L 0 = 0 := by
    simp [AdaptiveSecant.pressure,partitionFunction,boltzmannWeight,wilsonAction]
  rw [matched,hi,hi]
  ring

theorem gate (h : logRatio s b ≤ 0.00492) : Test 2 b s := by
  have he : Real.exp 0.00492 ≤ 1.004975^2 := by
    apply (Real.exp_bound' (x := 0.00492) (by norm_num) (by norm_num)
      (n := 3) (by decide)).trans
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have hh := (Real.exp_le_exp.mpr h).trans he
  rw [logRatio,Real.exp_log (ratio_pos _ _ _ _ _ _)] at hh
  exact hh

theorem exit (hab : a ≤ b)
    (h : ∀ t ∈ Set.Ico a b, |change s t| ≤ C) (he : logRatio s a ≤ e)
    (hs : e + 2304 * (s:ℝ)^4 * C * (b-a) ≤ 0.00492) :
    Test 2 b s := by
  apply gate
  linarith only [(abs_le.mp (variation hab h)).2,he,hs]

theorem window {B : ℝ} (hb : 0 ≤ b) (hB : b ≤ B)
    (h : ∀ t ∈ Set.Ico 0 B, |change s t| ≤ C) (hc : 0 ≤ C)
    (he : 2304 * (s:ℝ)^4 * C * B ≤ 0.00492) : Test 2 b s := by
  apply exit hb (fun t ht => h t ⟨ht.1,ht.2.trans_le hB⟩) (at_zero s).le
  rw [sub_zero,zero_add]
  exact (mul_le_mul_of_nonneg_left hB (by positivity)).trans he

theorem large_windows
    (h : ∀ t ∈ Set.Ico 0 1.4, |change 8192 t| ≤ 3.38e-22)
    (h₁ : 0 ≤ b) (h₂ : b ≤ 1.4) : Test 2 b 8192 :=
  window h₁ h₂ h (by norm_num) (by norm_num)

end TruthMines.Core.MeasureTheory.GaugeTheory.PairedScore
