module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.LinearCombination

/-!
# A symmetric exponential estimate with a quadratic prefactor
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.AdderRate

open Finset Function Real
open scoped Classical

private def defect (x : ℝ) := (x^3+9*x)*cosh x - (3*x^2+9)*sinh x

private theorem diff_defect (x : ℝ) :
    HasDerivAt defect ((x^3+3*x)*sinh x) x := by
  have d := hasDerivAt_id' x
  convert (((d.pow 3).add (d.const_mul 9)).mul (hasDerivAt_cosh x)).sub
    ((((d.pow 2).const_mul 3).add_const 9).mul (hasDerivAt_sinh x)) using 1
  · rfl
  norm_num
  ring

private theorem defect_nonneg {z : ℝ} (hz : 0 ≤ z) : 0 ≤ defect z := by
  have hh : MonotoneOn defect (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (fun x _ ↦ (diff_defect x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (diff_defect x).hasDerivWithinAt) ?_
    intro x hx
    have hu : 0 ≤ x := interior_subset hx
    exact mul_nonneg (by positivity) (sinh_nonneg_iff.mpr hu)
  exact (show 0 = defect 0 by simp [defect]).trans_le (hh (Set.mem_Ici.mpr le_rfl) hz hz)

private def loss (x : ℝ) := log (cosh x) - x^2/6 - log (1+x^2/3)

private theorem diff_loss (x : ℝ) :
    HasDerivAt loss (-defect x/((9+3*x^2)*cosh x)) x := by
  have hp := cosh_pos x
  have d := hasDerivAt_id' x
  convert (((hasDerivAt_cosh x).log hp.ne').sub ((d.pow 2).div_const 6)).sub
    ((((d.pow 2).div_const 3).const_add 1).log
      (show 1+x^2/3 ≠ 0 by positivity)) using 1
  · rfl
  unfold defect
  norm_num only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp
  ring

private theorem cosh_base (x : ℝ) : cosh x ≤ exp (x^2/6)*(1+x^2/3) := by
  have hh : AntitoneOn loss (Set.Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
      (fun z _ ↦ (diff_loss z).continuousAt.continuousWithinAt)
      (fun z _ ↦ (diff_loss z).hasDerivWithinAt) ?_
    intro z hz
    exact div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (defect_nonneg (interior_subset hz)))
      (mul_nonneg (by positivity) (cosh_pos _).le)
  have he := hh (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (abs_nonneg x)) (abs_nonneg x)
  rw [loss, cosh_abs, sq_abs, show loss 0 = 0 by norm_num [loss]] at he
  rw [← log_le_log_iff (cosh_pos _) (by positivity),
    log_mul (by positivity) (by positivity), log_exp]
  linarith

theorem cosh_prefactor (x z : ℝ) (hz : x^2/6 ≤ z) (hu : z ≤ x^2/2) :
    cosh x ≤ exp z*(1+(x^2/2-z)) := by
  have h := add_one_le_exp (z-x^2/6)
  have he : 1+x^2/3 ≤ exp (z-x^2/6)*(1+(x^2/2-z)) := by
    linarith only [mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ 1+(x^2/2-z)),
      mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr hu)]
  refine (cosh_base x).trans ((mul_le_mul_of_nonneg_left he (exp_pos _).le).trans_eq ?_)
  rw [← mul_assoc, ← exp_add, add_sub_cancel]

end TruthMines.Results.AdderRate
