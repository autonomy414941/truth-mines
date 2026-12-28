module

public import TruthMines.Results.ZetaMultiplicity.Asymptotic
public import TruthMines.Results.ZetaMultiplicity.Weights
import Mathlib.Tactic.Linarith

/-!
# Logarithmic sums for zeros in a strip

An entire function with zeros in the closed critical strip and with
a specified rate of growth on the positive real axis. The first cutoff
is at radius `2R` about `-1`. Its size can depend on the scale `x` of
the test function.
-/

@[expose] public noncomputable section

open Set Metric Filter Topology

namespace TruthMines.ZetaMultiplicity

structure StripFunction (f : ℂ → ℂ) (d : ℝ) : Prop extends Regular f where
  growth : SmallGrowth f
  strip : ∀ z, f z = 0 → 0 ≤ z.re ∧ z.re ≤ 1
  nonneg : 0 ≤ d
  rate : Tendsto (fun x : ℝ => Real.log ‖f x‖ / scale x) atTop (𝓝 (d / 2))

namespace StripFunction

variable {f : ℂ → ℂ} {d : ℝ} (h : StripFunction f d)

include h

def zeros (R : ℝ) : Finset ℂ :=
  (finite_vanish (fun z _ => (h.analytic z).meromorphicAt)
    (isCompact_closedBall (-1 : ℂ) (2 * R))).toFinset

theorem mem_zeros (R : ℝ) (z : ℂ) :
    z ∈ h.zeros R ↔ ‖-1 - z‖ ≤ 2 * R ∧ f z = 0 := by
  simp only [zeros, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, mem_closedBall,
    dist_eq_norm_sub, norm_sub_rev z, ne_eq, h.vanish_iff, not_not]

theorem test_limit :
    Tendsto (fun x => test f x / scale x) atTop (𝓝 (d / 2)) := by
  have hp := affine_limit (f := fun x => Real.log ‖f x‖) h.rate zero_lt_one (-1)
  have hc := (tendsto_const_nhds (x := Real.log ‖f (-1)‖)).div_atTop scale_top
  have hl := linear_small (Real.log ‖f (-2)‖ - Real.log ‖f (-1)‖)
  simpa only [test, contrast, zero_sub, show (-1 : ℂ) - 1 = -2 by norm_num,
    one_mul, Complex.ofReal_sub, Complex.ofReal_one, ← sub_eq_add_neg,
    mul_one, sub_zero, add_zero, add_div, sub_div] using (hp.sub hc).add hl

private theorem estimate {x : ℝ} (hx : 4 ≤ x) :
    ∀ᶠ R in atTop, |test f x - ∑ z ∈ h.zeros R, (vanish f z : ℝ) * weight x z| ≤ 1 := by
  have h₂ : f (-2) ≠ 0 := by
    intro he
    have := (h.strip _ he).1
    norm_num at this
  have h₃ : f (x - 1) ≠ 0 := by
    intro he
    have := (h.strip _ he).2
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.one_re] at this
    linarith
  filter_upwards [h.product_estimate h.growth (by linarith : 1 ≤ x) h₂ h₃] with R hr
  apply hr
  · intro z hz
    rw [mem_closedBall, dist_comm, dist_eq_norm_sub]
    exact ((h.mem_zeros R z).mp hz).1
  · intro z hz hn
    rw [mem_closedBall, dist_comm, dist_eq_norm_sub] at hz
    exact (h.mem_zeros R z).mpr ⟨hz, by by_contra ht; exact hn ((h.vanish_iff z).mpr ht)⟩

/-- The error at the lower end of the squeeze includes a fixed linear
term, negligible compared with the main term of order `x log x`. -/
theorem squeeze {x : ℝ} (hx : 4 ≤ x) :
    ∀ᶠ R in atTop,
      2 * (test f x - 1) - x * (test f 4 + 1) ≤
        ∑ z ∈ h.zeros R, (vanish f z : ℝ) * Real.log (1 + x ^ 2 / ‖-1 - z‖ ^ 2) ∧
      ∑ z ∈ h.zeros R, (vanish f z : ℝ) * Real.log (1 + x ^ 2 / ‖-1 - z‖ ^ 2) ≤
        2 * (test f (x + 4) + 1) := by
  filter_upwards [h.estimate hx, h.estimate (le_refl 4), h.estimate (by linarith : 4 ≤ x + 4)]
    with R hr hr₄ hr'
  have hn (z : ℂ) : (0 : ℝ) ≤ vanish f z := by exact_mod_cast vanish_nonneg (h.analytic z)
  have hb (z : ℂ) (hz : z ∈ h.zeros R) :=
    h.strip _ ((h.mem_zeros R z).mp hz).2
  constructor
  · have hlo := (abs_le.mp hr).2
    have hc := (abs_le.mp hr₄).1
    refine le_trans (b := 2 * (∑ z ∈ h.zeros R, (vanish f z : ℝ) * weight x z) -
      x * ∑ z ∈ h.zeros R, (vanish f z : ℝ) * weight 4 z) ?_ ?_
    · apply sub_le_sub <;> apply mul_le_mul_of_nonneg_left <;> linarith
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun z hz => ?_
    have ht := potential_bounds (hb z hz).1 (hb z hz).2 hx
    rw [mul_left_comm 2, mul_left_comm x, ← mul_sub]
    exact mul_le_mul_of_nonneg_left ht.1 (hn z)
  · refine le_trans (b := 2 * ∑ z ∈ h.zeros R, (vanish f z : ℝ) * weight (x + 4) z) ?_ ?_
    · rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun z hz => ?_
      rw [mul_left_comm 2]
      exact mul_le_mul_of_nonneg_left (potential_bounds (hb z hz).1 (hb z hz).2 hx).2 (hn z)
    · linarith [(abs_le.mp hr').1]

end StripFunction
end TruthMines.ZetaMultiplicity
