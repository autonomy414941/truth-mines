module

public import TruthMines.Results.VacuumHarmonicContinuation.Increment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Past means on nested intervals -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumHarmonicContinuation

open TruthMines.VacuumShrinkingEndContinuation
namespace Past

variable {a t l m : ℝ} {f g : ℝ → ℝ}

theorem avg_const (m t l : ℝ) : avg (fun _ => m) t l = m := by simp [avg]

theorem avg_scale (m : ℝ) (f : ℝ → ℝ) (t l : ℝ) :
    avg (fun s => m*f s) t l = m*avg f t l := intervalIntegral.integral_const_mul _ _

theorem avg_expand (f : ℝ → ℝ) (t : ℝ) (hl : 0 < l) :
    (∫ s in t-l..t, f s) = l * avg f t l := by
  rw [avg_eq _ _ hl.ne',mul_inv_cancel_left₀ hl.ne']

theorem avg_add (hl : 0 < l) (hf : ContinuousOn f (Icc (t-l) t))
    (hg : ContinuousOn g (Icc (t-l) t)) :
    avg (fun s => f s + g s) t l = avg f t l + avg g t l := by
  have he : t-l ≤ t := sub_le_self _ hl.le
  simp only [avg_eq _ _ hl.ne',intervalIntegral.integral_add
    (hf.intervalIntegrable_of_Icc he) (hg.intervalIntegrable_of_Icc he),mul_add]

theorem avg_sub (hl : 0 < l) (hf : ContinuousOn f (Icc (t-l) t))
    (hg : ContinuousOn g (Icc (t-l) t)) :
    avg (fun s => f s - g s) t l = avg f t l - avg g t l := by
  have he : t-l ≤ t := sub_le_self _ hl.le
  simp only [avg_eq _ _ hl.ne',intervalIntegral.integral_sub
    (hf.intervalIntegrable_of_Icc he) (hg.intervalIntegrable_of_Icc he),mul_sub]

theorem avg_mono (hl : 0 < l) (hf : ContinuousOn f (Icc (t-l) t))
    (hg : ContinuousOn g (Icc (t-l) t)) (he : ∀ s ∈ Icc (t-l) t, f s ≤ g s) :
    avg f t l ≤ avg g t l := by
  have ht : t-l ≤ t := sub_le_self _ hl.le
  rw [avg_eq _ _ hl.ne',avg_eq _ _ hl.ne']
  exact mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on ht
    (hf.intervalIntegrable_of_Icc ht) (hg.intervalIntegrable_of_Icc ht) he) (by positivity)

theorem avg_min (hl : 0 < l) (hf : ContinuousOn f (Icc (t-l) t))
    (he : ∀ s ∈ Icc (t-l) t, m ≤ f s) : m ≤ avg f t l := by
  rw [← avg_const m t l]
  exact avg_mono hl continuousOn_const hf he

theorem avg_max (hl : 0 < l) (hf : ContinuousOn f (Icc (t-l) t))
    (he : ∀ s ∈ Icc (t-l) t, f s ≤ m) : avg f t l ≤ m := by
  rw [← avg_const m t l]
  exact avg_mono hl hf continuousOn_const he

theorem avg_length (t l : ℝ) : avg (fun s => t-s) t l = l/2 := by
  simp only [avg,sub_sub_cancel]
  rw [intervalIntegral.integral_const_mul l (fun x => x),integral_id]
  ring

end Past

end TruthMines.Results.VacuumHarmonicContinuation
