module

public import TruthMines.Results.VacuumCurvatureContinuation.ScaleIntegral
public import TruthMines.Results.VacuumCumulativeContinuation.FourthNorm
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Triangle inequality and homogeneity for the scale integral -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCurvatureContinuation

open TruthMines.Results.VacuumCumulativeContinuation

open TruthMines.VacuumShrinkingEndContinuation
namespace Average

variable {f g : Space → ℝ} {a : ℝ}

theorem two_scale (f : Space → ℝ) (ha : 0 ≤ a) :
    two (fun x => a*f x) = a*two f := by
  have he : two (fun x => a*f x)^2 = (a*two f)^2 := by
    rw [two_sq,mul_pow,two_sq]
    simp_rw [mul_pow]
    rw [integral_const_mul]
  exact le_antisymm (le_of_sq_le_sq he.le (mul_nonneg ha (two_nn f)))
    (le_of_sq_le_sq he.ge (two_nn _))

theorem two_add (hf : ContinuousOn f ball) (hg : ContinuousOn g ball) :
    two (fun x => f x + g x) ≤ two f + two g := by
  simpa only [one_mul] using CompactIntegral.ltwo_linear (D := D) hf hg le_rfl le_rfl
    zero_le_one zero_le_one

theorem peak_add (hf : ContinuousOn f ball) (hg : ContinuousOn g ball) (s : ℝ) :
    peakRms (fun x => f x + g x) s ≤ peakRms f s + peakRms g s := by
  obtain ⟨z,hz,he,_⟩ := rms_peak (f := fun x => f x + g x) (hf.add hg) s
  rw [he]
  refine le_trans ?_ (add_le_add (rms_le hf s hz) (rms_le hg s hz))
  rw [rms_eq,rms_eq,rms_eq,← add_div]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  rw [show masked s z (fun x => f x + g x) =
    (fun x => masked s z f x + masked s z g x) from funext fun x => mul_add _ _ _]
  exact two_add (masked_cont hf s z) (masked_cont hg s z)

theorem scales_add (hf : ContinuousOn f ball) (hg : ContinuousOn g ball) :
    scales (fun x => f x + g x) ≤ scales f + scales g := by
  have hp : (0:ℝ) ≤ 2 := by norm_num
  have hi := peak_integrable hf le_rfl hp
  have hj := peak_integrable hg le_rfl hp
  unfold scales
  rw [← intervalIntegral.integral_add hi hj]
  exact intervalIntegral.integral_mono_on hp (peak_integrable (hf.add hg) le_rfl hp)
    (hi.add hj) fun s _ => peak_add hf hg s

theorem peak_scale (hf : ContinuousOn f ball) (ha : 0 ≤ a) (s : ℝ) :
    peakRms (fun x => a*f x) s = a*peakRms f s := by
  have he (z : Space) : rms (fun x => a*f x) s z = a*rms f s z := by
    have hx : masked s z (fun x => a*f x) = fun x => a*masked s z f x :=
      funext fun x => mul_left_comm _ _ _
    rw [rms_eq,rms_eq,hx,two_scale _ ha,mul_div_assoc]
  obtain ⟨z,hz,hm,_⟩ := rms_peak (hf.const_mul a) s
  obtain ⟨y,hy,hn,_⟩ := rms_peak hf s
  apply le_antisymm
  · rw [hm,he]
    exact mul_le_mul_of_nonneg_left (rms_le hf s hz) ha
  rw [hn,← he]
  exact rms_le (hf.const_mul a) s hy

theorem scales_scale (hf : ContinuousOn f ball) (ha : 0 ≤ a) :
    scales (fun x => a*f x) = a*scales f := by
  unfold scales
  simp_rw [peak_scale hf ha,intervalIntegral.integral_const_mul]

end Average

end TruthMines.Results.VacuumCurvatureContinuation
