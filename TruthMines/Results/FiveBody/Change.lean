module

public import TruthMines.Results.FiveBody.Frame
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Comparing trajectory changes with integrated costs
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {f : ℝ → E} {g : ℝ → ℝ}

lemma change_le_integral (hab : a ≤ b) (hg : ContinuousOn g (Icc a b))
    (hf : ∀ t ∈ Icc a b, ∃ d, HasDerivAt f d t ∧ ‖d‖ ≤ g t) :
    ‖f b - f a‖ ≤ ∫ t in a..b, g t := by
  refine norm_sub_le_integral_of_norm_deriv_le_of_le hab ?_ ?_ (Eventually.of_forall ?_) ?_
  · intro t ht
    obtain ⟨d,h,_⟩ := hf t ht
    exact h.continuousAt.continuousWithinAt
  · intro t ht
    obtain ⟨d,h,_⟩ := hf t (Ioo_subset_Icc_self ht)
    exact h.differentiableAt.differentiableWithinAt
  · intro t ht
    obtain ⟨d,h,he⟩ := hf t (Ioo_subset_Icc_self ht)
    rwa [h.deriv]
  · exact ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hab])

lemma change_le_const (hab : a ≤ b) {C : ℝ}
    (hf : ∀ t ∈ Icc a b, ∃ d, HasDerivAt f d t ∧ ‖d‖ ≤ C) :
    ‖f b - f a‖ ≤ (b-a)*C := by
  simpa only [intervalIntegral.integral_const,smul_eq_mul] using
    change_le_integral hab (g := fun _ => C) continuousOn_const hf

lemma change_from_below {p : ℝ → ℝ} (hab : a ≤ b) (hg : ContinuousOn g (Icc a b))
    (hp : ∀ t ∈ Icc a b, ∃ d, HasDerivAt p d t ∧ g t ≤ d) :
    (∫ t in a..b, g t) ≤ p b - p a := by
  apply intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le (g' := deriv p) hab _ _
    hg.integrableOn_Icc
  · intro t ht
    obtain ⟨d,h,he⟩ := hp t (Ioo_subset_Icc_self ht)
    rwa [h.deriv]
  · intro t ht
    obtain ⟨d,h,_⟩ := hp t ht
    exact h.continuousAt.continuousWithinAt
  · intro t ht
    obtain ⟨d,h,_⟩ := hp t (Ioo_subset_Icc_self ht)
    rw [h.deriv]
    exact h.hasDerivWithinAt

lemma increase_le_change {p : ℝ → ℝ} (hab : a ≤ b) {C : ℝ}
    (hp : ∀ t ∈ Icc a b, ∃ d, HasDerivAt p d t ∧ C ≤ d) :
    (b-a)*C ≤ p b - p a := by
  simpa only [intervalIntegral.integral_const,smul_eq_mul] using
    change_from_below hab (g := fun _ => C) continuousOn_const hp

end TruthMines.FiveBody
