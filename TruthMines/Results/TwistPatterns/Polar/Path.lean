module

public import TruthMines.Results.TwistPatterns.Weights
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Calculus.SmoothSeries

/-! # The holomorphic part of one signed displacement -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.TwistPatterns.Polar

open TruthMines.Results.HybridDensity Reflection
open Complex Filter Set Topology
open scoped ComplexConjugate

open Metric
open scoped Interval

def lo : ℝ := -1 / 8 - (1 / 6) / 2

def path (H : ℂ → ℂ) (a : ℝ) (z : ℂ) :=
  ∫ x in (0 : ℝ)..-a, H (1 + z + x)

lemma along {a x : ℝ} (ha : |a| ≤ 1 / 24) (hx : x ∈ uIcc 0 (-a)) : |x| ≤ 1 / 24 := by
  rw [← abs_neg] at ha
  exact abs_le.mpr ((show uIcc 0 (-a) ⊆ Icc (-(1 / 24)) (1 / 24) from
    uIcc_subset_Icc (by constructor <;> norm_num) (abs_le.mp ha)) hx)

lemma along_re {a x : ℝ} {z : ℂ} (hz : lo ≤ z.re) (ha : |a| ≤ 1 / 24)
    (hx : x ∈ uIcc 0 (-a)) : 3 / 4 ≤ (1 + z + x).re := by
  simp only [add_re, one_re, ofReal_re]
  unfold lo at hz
  linarith [(abs_le.mp (along ha hx)).1]

lemma path_eq {H F : ℂ → ℂ} {a : ℝ} {z : ℂ}
    (h : ∀ x ∈ uIcc 0 (-a), HasDerivAt F (H (1 + z + (x : ℝ))) (1 + z + (x : ℝ)))
    (hc : ContinuousOn (fun x : ℝ => H (1 + z + x)) (uIcc 0 (-a))) :
    path H a z = F (1 + z - a) - F (1 + z) := by
  have hd (x : ℝ) (hx : x ∈ uIcc 0 (-a)) :
      HasDerivAt (fun y : ℝ => F (1 + z + y)) (H (1 + z + x)) x := by
    have he : HasDerivAt (fun y : ℂ => 1 + z + y) 1 x := (hasDerivAt_id _).const_add _
    simpa using ((h x hx).comp _ he).comp_ofReal
  have h₁ := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
  simpa only [path, ofReal_neg, ofReal_zero, add_zero, sub_eq_add_neg] using h₁

lemma path_diff {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H {w | 1 / 2 < w.re})
    {a : ℝ} (ha : |a| ≤ 1 / 24) {z : ℂ} (hz : lo ≤ z.re) :
    DifferentiableAt ℂ (path H a) z := by
  let V := ball (1 + z) (1 / 8)
  have hv : V ⊆ {w : ℂ | 1 / 2 < w.re} := by
    intro w hw
    have h := (abs_re_le_norm _).trans_lt (mem_ball_iff_norm.mp hw)
    rw [sub_re, add_re, one_re] at h
    unfold lo at hz
    show 1 / 2 < w.re
    linarith [(abs_lt.mp h).1]
  obtain ⟨F, hF⟩ := (hH.mono hv).isExactOn_ball
  have incl {w : ℂ} (hw : w ∈ ball z (1 / 24)) (x : ℝ) (hx : x ∈ uIcc 0 (-a)) :
      1 + w + x ∈ V := by
    rw [mem_ball_iff_norm] at hw
    apply mem_ball_iff_norm.mpr
    rw [show 1 + w + x - (1 + z) = w - z + x by ring]
    refine lt_of_le_of_lt (norm_add_le _ _) ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    linarith [along ha hx]
  have heq : path H a =ᶠ[𝓝 z] fun w => F (1 + w - a) - F (1 + w) := by
    filter_upwards [ball_mem_nhds z (by norm_num : (0 : ℝ) < 1 / 24)] with w hw
    exact path_eq (fun x hx => hF _ (incl hw x hx))
      ((hH.mono hv).continuousOn.comp' (by fun_prop) (fun x hx => incl hw x hx))
  have h₀ := incl (mem_ball_self (x := z) (by norm_num : (0 : ℝ) < 1 / 24))
  have hu : 1 + z - a ∈ V := by
    simpa only [ofReal_neg, sub_eq_add_neg] using h₀ (-a) (right_mem_uIcc)
  have hv' : 1 + z ∈ V := mem_ball_self (by norm_num)
  have h1 := (hF _ hu).differentiableAt
  have h2 := (hF _ hv').differentiableAt
  refine DifferentiableAt.congr_of_eventuallyEq ?_ heq
  exact (h1.comp z (show DifferentiableAt ℂ (fun w : ℂ => 1 + w - a) z by fun_prop)).sub
    (h2.comp z (show DifferentiableAt ℂ (fun w : ℂ => 1 + w) z by fun_prop))

/-- One signed step. The second step will be its negative. -/
structure Step (c : ℝ) where
  a : Twist → ℝ
  small : ∀ j, |a j| ≤ c / (j.q : ℝ) ^ 4
  realOnly : ∀ j, dual j ≠ j → a j = 0

variable {c : ℝ}

def Step.neg (A : Step c) : Step c where
  a j := -A.a j
  small j := by rw [abs_neg]; exact A.small j
  realOnly j hj := by rw [A.realOnly j hj, neg_zero]

lemma Step.narrow (A : Step c) (hc : c ≤ 1 / 24) (j : Twist) :
    |A.a j| ≤ 1 / 24 := by
  have h := q_pos j
  refine (A.small j).trans ?_
  rw [div_le_iff₀ (by positivity)]
  nlinarith [one_le_pow₀ (q_one j) (n := 4)]

end TruthMines.Results.TwistPatterns.Polar
