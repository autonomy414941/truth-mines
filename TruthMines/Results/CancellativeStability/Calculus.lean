module

public import TruthMines.Results.Sandglass.Aggregate
public import TruthMines.Results.CancellativeRegion.Slices
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.Deriv

/-!
# Two entropy derivatives and a minimum test

We work in nats. The derivatives of φ(2x)/x and h(x)/x
have the same denominator, so their difference is controlled
by a single logarithm.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Cancellative.Stability

open Finset Real Filter
open TruthMines.Core.InformationTheory
open scoped Classical
open TruthMines.Sandglass

theorem low_two : 0.69 ≤ log 2 := by linarith only [log_two_gt_d9]

theorem high_two : log 2 ≤ 0.7 := by linarith only [log_two_lt_d9]

theorem continuous_phi : Continuous phi := by
  unfold phi
  exact (continuous_mul_log.comp (by fun_prop : Continuous (fun x : ℝ ↦ 1+x))).sub
    continuous_mul_log

theorem phi_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y ↦ phi (2*y)) (2*(log (1+2*x)-log (2*x))) x := by
  have ha := (hasDerivAt_id' x).const_mul 2
  have hb := ha.const_add 1
  unfold phi
  convert ((hasDerivAt_mul_log (show 1+2*x ≠ 0 by positivity)).comp x hb).sub
    ((hasDerivAt_mul_log (show 2*x ≠ 0 by positivity)).comp x ha) using 1
  · rfl
  ring

theorem phi_ratio {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y ↦ phi (2*y)/y) (-log (1+2*x)/x^2) x := by
  convert (phi_deriv hx).div (hasDerivAt_id' x) hx.ne' using 1
  unfold phi
  ring

theorem entropy_ratio {x : ℝ} (hx : 0 < x) (hu : x < 1) :
    HasDerivAt (fun y ↦ binEntropy y / y) (log (1-x)/x^2) x := by
  convert (hasDerivAt_binEntropy hx.ne' hu.ne).div (hasDerivAt_id' x) hx.ne' using 1
  simp only [binEntropy_eq_negMulLog_add_negMulLog_one_sub,negMulLog_def]
  ring

theorem minimum_half {f g : ℝ → ℝ} (hf : ContinuousOn f (Set.Ioc 0 1))
    (hd : ∀ x, 0 < x → x < 1 → HasDerivAt f (g x) x)
    (hl : ∀ x, 0 < x → x < 1/2 → g x ≤ 0)
    (hr : ∀ x, 1/2 < x → x < 1 → 0 ≤ g x)
    {x : ℝ} (hx : 0 < x) (hu : x ≤ 1) : f (1/2) ≤ f x := by
  rcases le_total x (1/2) with h|h
  · have hh : AntitoneOn f (Set.Ioc 0 (1/2)) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := g) (convex_Ioc ..)
        (hf.mono (Set.Ioc_subset_Ioc_right (by norm_num)))
      · rw [interior_Ioc]
        exact fun y hy ↦ (hd y hy.1 (lt_trans hy.2 (by norm_num))).hasDerivWithinAt
      rw [interior_Ioc]
      exact fun y hy ↦ hl y hy.1 hy.2
    exact hh ⟨hx,h⟩ ⟨by norm_num,le_rfl⟩ h
  have hh : MonotoneOn f (Set.Icc (1/2) 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := g) (convex_Icc ..)
      (hf.mono (fun _ hy ↦ ⟨lt_of_lt_of_le (by norm_num) hy.1,hy.2⟩))
    · rw [interior_Icc]
      exact fun y hy ↦ (hd y (lt_trans (by norm_num) hy.1) hy.2).hasDerivWithinAt
    rw [interior_Icc]
    exact fun y hy ↦ hr y hy.1 hy.2
  exact hh ⟨le_rfl,by norm_num⟩ ⟨h,hu⟩ h


end TruthMines.Cancellative.Stability
