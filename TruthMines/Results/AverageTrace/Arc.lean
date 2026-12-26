module

public import TruthMines.Results.AverageTrace.Harnack
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

/-!
# A short circular arc with a large simultaneous value
-/

@[expose] public section

namespace TruthMines.Results.AverageTrace

noncomputable section

open Finset Real
open scoped ComplexConjugate

open InnerProductSpace Metric Polynomial

variable {r : ℝ} {a E L : ℝ} {u v : ℂ}

def bump (r : ℝ) (z : ℂ) := (((1-r:ℝ):ℂ) / (1 - r*z)).re

lemma bump_harmonic (hr : 0 ≤ r) (ht : r < 1) : HarmonicOnNhd (bump r) (closedBall 0 1) := by
  intro z hz
  simp only [mem_closedBall,dist_zero_right] at hz
  have hc : ‖(r:ℂ)*z‖ < 1 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr]
    exact (mul_le_of_le_one_right hr hz).trans_lt ht
  have he : 1 - r*z ≠ (0:ℂ) := sub_ne_zero.mpr (by rintro h; rw [← h,norm_one] at hc; exact lt_irrefl _ hc)
  apply AnalyticAt.harmonicAt_re
  exact analyticAt_const.div (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) he

lemma bump_center (hr : 0 ≤ r) (ht : r < 1) : 1/2 ≤ bump r r := by
  have hh : bump r r = (1-r)/(1-r*r) := by
    unfold bump
    rw [← Complex.ofReal_mul,← Complex.ofReal_one,← Complex.ofReal_sub,← Complex.ofReal_div,
      Complex.ofReal_re]
  rw [hh,le_div_iff₀ (by nlinarith : 0 < 1-r*r)]
  nlinarith [sq_nonneg (1-r)]

lemma bump_circle (hr : 0 ≤ r) (ht : r < 1) {z : ℂ} (hz : ‖z‖ = 1) :
    bump r z ≤ 1 ∧ (5*(1-r) < ‖1-z‖ → bump r z ≤ 1/4) := by
  have h₁ := norm_sub_norm_le (1:ℂ) ((r:ℂ)*z)
  rw [norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr,hz,mul_one] at h₁
  have h₂ : ‖(r:ℂ)*z-z‖ = 1-r := by
    rw [← sub_one_mul,norm_mul,hz,mul_one,← Complex.ofReal_one,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,abs_of_neg (by linarith)]
    ring
  have hh := Complex.re_le_norm (((1-r:ℝ):ℂ) / (1-r*z))
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith)] at hh
  have hu : 0 < ‖1-(r:ℂ)*z‖ := by linarith
  refine ⟨hh.trans ((div_le_iff₀ hu).mpr (by linarith)),fun h => ?_⟩
  apply hh.trans
  rw [div_le_iff₀ hu]
  linarith [norm_sub_le_norm_sub_add_norm_sub (1:ℂ) (r*z) z]

lemma good_arc (hr : 0 ≤ r) (ht : r < 1) {f : ℂ → ℝ}
    (hf : HarmonicOnNhd f (closedBall 0 1)) (h : ∀ z, ‖z‖ = 1 → 0 ≤ f z)
    (hE : 0 < E) (he : f r ≤ E) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ‖1-z‖ ≤ 5*(1-r) ∧ f z ≤ 8*E := by
  by_contra! hh
  let g := f - (8*E) • (bump r - fun _ => 1/4)
  have hg : HarmonicOnNhd g (closedBall 0 1) :=
    hf.sub (((bump_harmonic hr ht).sub (harmonicOnNhd_const _)).const_smul)
  have hp : ∀ z, ‖z‖ = 1 → 0 ≤ g z := by
    intro z hz
    obtain ⟨ha,hb⟩ := bump_circle hr ht hz
    change 0 ≤ f z - 8*E*(bump r z-1/4)
    by_cases hn : ‖1-z‖ ≤ 5*(1-r)
    · nlinarith [hh z hz hn]
    nlinarith [h z hz,hb (lt_of_not_ge hn)]
  have he' : ‖(r:ℂ)‖ < 1 := by simpa [abs_of_nonneg hr] using ht
  have hc := harmonic_pos he' hg hp
  change 0 ≤ f r - 8*E*(bump r r-1/4) at hc
  nlinarith [bump_center hr ht]

lemma loss_harmonic (Q : ℂ[X]) (h : ∀ z, ‖z‖ ≤ 1 → Q.eval z ≠ 0)
    (E : ℝ) (hu : ‖u‖ = 1) :
    HarmonicOnNhd (fun z => E - log ‖Q.eval (u*z)‖) (closedBall 0 1) := by
  apply (harmonicOnNhd_const E).sub (f₂ := fun z => log ‖Q.eval (u*z)‖)
  intro z hz
  simp only [mem_closedBall,dist_zero_right] at hz
  apply AnalyticAt.harmonicAt_log_norm
  · exact (poly_analytic Q _ (Set.mem_univ _)).comp (analyticAt_const.mul analyticAt_id)
  exact h _ (by simpa [norm_mul,hu])

end

end TruthMines.Results.AverageTrace
