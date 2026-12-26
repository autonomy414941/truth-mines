/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SharpCalabiProfile.Integral
public import TruthMines.Results.SharpCalabiProfile.Transition
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr

@[expose] public section

open Set Filter Topology Real MeasureTheory
open scoped ContDiff
namespace TruthMines.Results.SharpCalabiProfile
noncomputable section

namespace Window

variable (w : Window)

private def trial (d : ℝ) : ℝ → ℝ :=
  mix (w.b - 2 * d) d (mix (w.a + d) d first w.u) (last w.r)

private theorem trial_left {x d : ℝ} (hd : 0 < d) (hg : w.a + 6 * d < w.b)
    (hx : x ≤ w.a) : w.trial d =ᶠ[𝓝 x] first := by
  filter_upwards [gt_mem_nhds (show x < w.a + d by linarith)] with t ht
  simp [trial, mix, step_zero hd (show t ≤ w.b - 2 * d by linarith),
    step_zero hd ht.le]

private theorem trial_right {x d : ℝ} (hd : 0 < d) (hx : w.b ≤ x) :
    w.trial d =ᶠ[𝓝 x] last w.r := by
  filter_upwards [lt_mem_nhds (show w.b - d < x by linarith)] with t ht
  simp [trial, mix, step_one hd (show w.b - 2 * d + d ≤ t by linarith)]

private theorem trial_inside {x d : ℝ} (hd : 0 < d)
    (hx : x ∈ Icc (w.a + 3 * d) (w.b - 3 * d)) :
    w.trial d =ᶠ[𝓝 x] w.u := by
  have hl : w.a + 2 * d < x := by linarith [hx.1]
  have hr : x < w.b - 2 * d := by linarith [hx.2]
  filter_upwards [Ioo_mem_nhds hl hr] with t ht
  simp [trial, mix, step_one hd (show w.a + d + d ≤ t by linarith [ht.1]),
    step_zero hd ht.2.le]

private theorem trial_exterior {x d : ℝ} (hd : 0 < d) (hg : w.a + 6 * d < w.b)
    (hx : x ∈ ray w.r) (he : x ∉ Ioo w.a w.b) :
    ContDiffAt ℝ ∞ (w.trial d) x ∧ tide (w.trial d) x = 0 := by
  rcases le_or_gt x w.a with h | h
  · have hh := w.trial_left hd hg h
    exact ⟨(first_smooth hx.1).congr_of_eventuallyEq hh, (tide_agree hh).trans
      (first_tide hx.1)⟩
  · have hh := w.trial_right hd (le_of_not_gt (fun hu => he ⟨h,hu⟩))
    exact ⟨(last_smooth hx.2).congr_of_eventuallyEq hh, (tide_agree hh).trans
      (last_tide hx.2)⟩

private theorem trial_interior {x d : ℝ} (hd : 0 < d) (hx : x ∈ w.band) :
    ContDiffAt ℝ ∞ (w.trial d) x ∧ 0 ≤ tide (w.trial d) x := by
  have hs := w.sub hx
  have hf := first_smooth hs.1
  have hl := last_smooth hs.2
  have hu := w.u_smooth hx
  have hw := mix_smooth hf hu (w.a + d) d
  have hp : 0 ≤ tide w.u x := by
    unfold tide
    rw [(w.du hx).deriv]
    nlinarith [sq_nonneg (w.m x)]
  obtain ⟨ha,hb⟩ := w.u_bounds hx
  exact ⟨mix_smooth hw hl _ _, mix_tide hw hl
    (mix_tide hf hu (first_tide hs.1).ge hp hb _ hd)
    (last_tide hs.2).ge (ha.trans (mix_ge (f := first) (g := w.u) hb _ _)) _ hd⟩

private theorem trial_model {d : ℝ} (hd : 0 < d) (hg : w.a + 6 * d < w.b) :
    Admissible w.r (tide (w.trial d)) ∧ Model w.r w.a w.b (tide (w.trial d)) := by
  apply make_model
  · apply (ray_open _).contDiffOn_iff.2
    intro x hx
    by_cases he : x ∈ Ioo w.a w.b
    · exact (w.trial_interior hd (Ioo_subset_Icc_self he)).1
    · exact (w.trial_exterior hd hg hx he).1
  · intro x hx
    by_cases he : x ∈ Ioo w.a w.b
    · exact (w.trial_interior hd (Ioo_subset_Icc_self he)).2
    · exact (w.trial_exterior hd hg hx he).2.ge
  · exact fun _ hx he => (w.trial_exterior hd hg hx he).2

private theorem choose_width {c : ℝ} (hc : c < bound w.r w.a w.b) :
    ∃ d : ℝ, 0 < d ∧ w.a + 6 * d < w.b ∧
      c < w.primitive (w.b - 3 * d) - w.primitive (w.a + 3 * d) := by
  let f := fun t : ℝ => w.primitive (w.b - 3 * t) - w.primitive (w.a + 3 * t)
  have hl : ContinuousAt w.primitive (w.a + 3 * 0) := by
    simpa using (w.primitive_deriv w.atA).continuousAt
  have hr : ContinuousAt w.primitive (w.b - 3 * 0) := by
    simpa using (w.primitive_deriv w.atB).continuousAt
  have hf : ContinuousAt f 0 := by
    exact (hr.comp (f := fun t : ℝ => w.b - 3 * t) (show ContinuousAt (fun t : ℝ => w.b - 3 * t) 0 by fun_prop)).sub
      (hl.comp (f := fun t : ℝ => w.a + 3 * t) (show ContinuousAt (fun t : ℝ => w.a + 3 * t) 0 by fun_prop))
  have h₀ : c < f 0 := by
    simp only [f, mul_zero, sub_zero, add_zero]
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := w.primitive) (f' := w.m) (a := w.a) (b := w.b)
      (fun _ hx => w.primitive_deriv (by rw [uIcc_of_le w.hab.le] at hx; exact hx))
      (w.m_cts.intervalIntegrable_of_Icc w.hab.le), w.mass_formula]
    exact hc
  have h₁ : ∀ᶠ t in 𝓝[>] (0 : ℝ), c < f t :=
    (hf.eventually (lt_mem_nhds h₀)).filter_mono nhdsWithin_le_nhds
  have h₂ : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < (w.b - w.a) / 6 :=
    (gt_mem_nhds (show 0 < (w.b - w.a) / 6 by linarith [w.hab])).filter_mono
      nhdsWithin_le_nhds
  have h₃ : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨d,hd,hsmall,hgood⟩ := (h₃.and (h₂.and h₁)).exists
  exact ⟨d,hd,by linarith,hgood⟩

theorem sharp {c : ℝ} (hc : c < bound w.r w.a w.b) :
    ∃ K : ℝ → ℝ, Admissible w.r K ∧ Model w.r w.a w.b K ∧ c < mass w.a w.b K := by
  obtain ⟨d,hd,hg,hgood⟩ := w.choose_width hc
  obtain ⟨ha,hmodel⟩ := w.trial_model hd hg
  refine ⟨_,ha,hmodel,?_⟩
  have hl : w.a ≤ w.a + 3 * d := by linarith
  have hr : w.b - 3 * d ≤ w.b := by linarith
  have hi : w.a + 3 * d ≤ w.b - 3 * d := by linarith
  have hs := Icc_subset_Icc hl hr
  let f (t : ℝ) := √(tide (w.trial d) t)
  have hf : ContinuousOn f w.band := (ha.1.mono w.sub).sqrt
  have he (x : ℝ) (hx : x ∈ Icc (w.a + 3 * d) (w.b - 3 * d)) : f x = w.m x := by
    unfold f
    rw [tide_agree (w.trial_inside hd hx)]
    unfold tide
    rw [(w.du (hs hx)).deriv]
    ring_nf
    exact Real.sqrt_sq (w.m_pos (hs hx)).le
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := w.primitive) (f' := f)
    (fun x hx => by
      rw [uIcc_of_le hi] at hx
      rw [he x hx]
      exact w.primitive_deriv (hs hx)) ((hf.mono hs).intervalIntegrable_of_Icc hi)
  rw [← heq] at hgood
  exact hgood.trans_le (intervalIntegral.integral_mono_interval hl hi hr
    (Eventually.of_forall (fun _ => Real.sqrt_nonneg _))
    (hf.intervalIntegrable_of_Icc w.hab.le))

end Window

end
end TruthMines.Results.SharpCalabiProfile
