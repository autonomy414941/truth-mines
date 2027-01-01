module

public import TruthMines.Results.CancellativeStability.Remainder
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Two estimates for the asymmetric part

The tangent to φ(2x)/x at one half is a lower bound. For the
opposite direction we need an upper bound on 2h(x)−φ(2x).
Its error has derivative twice the log ratio below.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Cancellative.Stability

open Finset Real Filter
open TruthMines.Core.InformationTheory
open scoped Classical
open TruthMines.Sandglass

private def line (x : ℝ) := phi (2*x)/x + 4*log 2*x

theorem phi_lower {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) :
    (6-4*x)*x*log 2 ≤ phi (2*x) := by
  rcases hx.eq_or_lt with rfl|hx
  · simp
  have hc : ContinuousOn line (Set.Ioc 0 1) := by
    have hh : Continuous (fun x : ℝ ↦ phi (2*x)) := continuous_phi.comp (by fun_prop)
    exact (hh.continuousOn.div continuousOn_id (fun _ h ↦ h.1.ne')).add (by fun_prop)
  have he : line (1/2) ≤ line x := by
    refine minimum_half (g := fun y ↦ -log (1+2*y)/y^2 + 4*log 2) hc ?_ ?_ ?_ hx hu
    · intro y hy _
      convert (phi_ratio hy).add ((hasDerivAt_id' y).const_mul (4*log 2)) using 1
      · rfl
      ring
    · intro y hy hy'
      have hl := strictConcaveOn_log_Ioi.concaveOn.2
        (show (1:ℝ) ∈ Set.Ioi 0 by norm_num) (show (2:ℝ) ∈ Set.Ioi 0 by norm_num)
        (show 0 ≤ 1-2*y by linarith) (show 0 ≤ 2*y by positivity) (by ring)
      simp only [smul_eq_mul,log_one,show (1-2*y)*1+2*y*2 = 1+2*y by ring] at hl
      rw [neg_div,neg_add_eq_sub,sub_nonpos,le_div_iff₀ (by positivity)]
      linarith only [hl,mul_nonneg (show 0 ≤ 2*y*(1-2*y) from mul_nonneg
        (by positivity) (by linarith)) (show 0 ≤ log 2 by linarith only [low_two])]
    intro y hy _
    have hp : 0 < 1+2*y := by linarith
    have hl := log_le_sub_one_of_pos (show 0 < (1+2*y)/2 by positivity)
    rw [log_div hp.ne' (by norm_num)] at hl
    rw [neg_div,neg_add_eq_sub,sub_nonneg,div_le_iff₀ (by positivity)]
    nlinarith only [hl,mul_nonneg (show 0 ≤ 2*y-1 by linarith)
      (show 0 ≤ (2*y+1)*log 2 - 1/2 by nlinarith only [low_two,hy])]
  have hh : line (1/2) = 6*log 2 := by
    rw [line,show (2:ℝ)*(1/2)=1 by norm_num,phi,log_one,one_add_one_eq_two]
    ring
  rw [hh,line] at he
  have ht := mul_le_mul_of_nonneg_right he hx.le
  rw [add_mul,div_mul_cancel₀ _ hx.ne'] at ht
  linarith

def tilt (x : ℝ) := log (1+2*x) - log (1-x) - 4*x*log 2

private theorem tilt_deriv {x : ℝ} (hx : 0 ≤ x) (hu : x < 1) :
    HasDerivAt tilt (3/((1+2*x)*(1-x)) - 4*log 2) x := by
  have hp := sub_pos.mpr hu
  have he := hasDerivAt_id' x
  convert ((((he.const_mul 2).const_add 1).log (by positivity)).sub
    ((he.const_sub 1).log hp.ne')).sub ((he.const_mul 4).mul_const (log 2)) using 1
  · rfl
  field_simp
  ring

theorem tilt_pos {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/4) : 0 ≤ tilt x := by
  have hh (y : ℝ) (hy : y ∈ Set.Icc (0:ℝ) (1/4)) := tilt_deriv hy.1
    (lt_of_le_of_lt hy.2 (by norm_num))
  have hc : ConcaveOn ℝ (Set.Icc 0 (1/4)) tilt := by
    apply AntitoneOn.concaveOn_of_deriv (convex_Icc ..)
      (fun y hy ↦ (hh y hy).continuousAt.continuousWithinAt)
      (fun y hy ↦ (hh y (interior_subset hy)).differentiableAt.differentiableWithinAt)
    intro a ha b hb hab
    rw [(hh a (interior_subset ha)).deriv,(hh b (interior_subset hb)).deriv]
    rw [interior_Icc] at ha hb
    refine sub_le_sub ?_ le_rfl
    exact div_le_div_of_nonneg_left (by norm_num) (mul_pos (by linarith [ha.1])
      (by linarith [ha.2])) (by nlinarith [hb.2])
  have ht := hc.2 (show (0:ℝ) ∈ Set.Icc 0 (1/4) by norm_num)
    (show (1/4:ℝ) ∈ Set.Icc 0 (1/4) by norm_num) (show 0 ≤ 1-4*x by linarith)
    (show 0 ≤ 4*x by positivity) (by ring)
  have h₀ : tilt 0 = 0 := by simp [tilt]
  have h₁ : tilt (1/4) = 0 := by
    rw [tilt,← log_div (by norm_num) (by norm_num),
      show (1+2*(1/4:ℝ))/(1-1/4)=2 by norm_num]
    ring
  simpa only [smul_eq_mul,h₀,h₁,mul_zero,zero_add,show 4*x*(1/4)=x by ring] using ht

theorem tilt_neg {x : ℝ} (hx : 1/4 ≤ x) (hu : x ≤ 1/2) : tilt x ≤ 0 := by
  have hh := tilt_pos (x := 1/2-x) (by linarith) (by linarith)
  unfold tilt at *
  rw [show (1:ℝ)+2*(1/2-x)=2*(1-x) by ring,show (1:ℝ)-(1/2-x)=(1+2*x)/2 by ring,
    log_mul (by norm_num) (by linarith),log_div (by linarith) (by norm_num)] at hh
  linarith


end TruthMines.Cancellative.Stability
