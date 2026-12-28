module

public import TruthMines.Results.NullFaceAttachment.Statement.Weak
public import TruthMines.Results.WeakNullPatchEnergy.Flux
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Distributional integration by parts on the smooth side -/

@[expose] public noncomputable section

open Set Metric Filter MeasureTheory Function
open scoped ContDiff Topology
open TruthMines.Results.WeakNullPatchEnergy

namespace TruthMines.Results.NullFaceAttachment

open Chart Optical
attribute [local instance] Chart.formSpace Chart.formGroup

namespace Weak

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {m : E → F} {A : Set E} {φ : E → ℝ}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [(volume : Measure E).IsAddHaarMeasure] in
lemma integrable_test (hm : LocallyIntegrableOn m A) (hφ : Continuous φ)
    (hs : HasCompactSupport φ) (ht : tsupport φ ⊆ A) :
    Integrable (fun x => φ x • m x) := by
  have hi := (hm.mono_set ht).integrableOn_isCompact hs
  have hj := (hi.integrable_indicator (isClosed_tsupport _).measurableSet).locallyIntegrable
  refine (hj.integrable_smul_left_of_hasCompactSupport hφ hs).congr ?_
  filter_upwards with x
  by_cases hx : x ∈ tsupport φ
  · rw [indicator_of_mem hx]
  have hz : φ x = 0 := by
    by_contra hn
    exact hx (subset_closure (s := Function.support φ) hn)
  rw [hz,zero_smul,zero_smul]

lemma local_differential (ha : IsOpen A) (h : ∀ p ∈ A, ContDiffAt ℝ ∞ m p)
    (V : E) : LocallyIntegrableOn (fun y => fderiv ℝ m y V) A := by
  have hh : ContinuousOn (fun y => fderiv ℝ m y V) A :=
    fun _ hy => (((h _ hy).fderiv_right (m := 0) (by simp)).continuousAt.clm_apply
      continuousAt_const).continuousWithinAt
  exact hh.locallyIntegrableOn ha.measurableSet

lemma identity (ha : IsOpen A) (h : ∀ p ∈ A, ContDiffAt ℝ ∞ m p)
    (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (ht : tsupport φ ⊆ A) (V : E) :
    (∫ y, φ y • fderiv ℝ m y V) = -(∫ y, fderiv ℝ φ y V • m y) := by
  have hm : LocallyIntegrableOn m A :=
    (show ContinuousOn m A from fun _ hx =>
      (h _ hx).continuousAt.continuousWithinAt).locallyIntegrableOn ha.measurableSet
  have hd : Continuous (fun x => fderiv ℝ φ x V) :=
    (hφ.fderiv_right (m := 0) (by simp)).continuous.clm_apply continuous_const
  exact integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    (integrable_test hm hd ((hs.fderiv ℝ).comp_left (g := fun B : E →L[ℝ] ℝ => B V) rfl)
      ((tsupport_fderiv_apply_subset ℝ V).trans ht))
    (integrable_test (local_differential ha h V) hφ.continuous hs ht)
    (integrable_test hm hφ.continuous hs ht)
    (fun x _ => hφ.differentiable (by simp) x) (fun x hx => (h x (ht hx)).differentiableAt (by simp))

end Weak

end TruthMines.Results.NullFaceAttachment
