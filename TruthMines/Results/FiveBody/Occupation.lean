module

public import TruthMines.Results.FiveBody.LimitVolume
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Occupation bound for arbitrary stopped pieces

An initial point in s may be witnessed by a different stopping time and
a different path segment from every other point. The proof uses Tonelli
on a measurable majorant constructed from the approximants. There is no
measurability hypothesis on s or on the selection of a stopping time.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped Topology

namespace LimitVolume

variable {β : Type*} [TopologicalSpace β] [T2Space β] [Zero β]
    [TopologicalSpace.IsCompletelyPseudoMetrizableSpace β] [SecondCountableTopology β]
    [MeasureSpace β] [BorelSpace β] [SFinite (volume : Measure β)]
    [Measure.OuterRegular (volume : Measure β)]

theorem occupation {f : ℕ → β × ℝ → β}
    (hm : ∀ n, Measurable (f n))
    (hf : ∀ n t, MeasurePreserving (fun x => f n (x,t)))
    {G : β → ENNReal} (hG : Measurable G) {T : ℝ} {c : ENNReal} {s : Set β}
    (hs : ∀ x ∈ s, ∃ (τ : ℝ) (Y : ℝ → β), τ ≤ T ∧
      (∀ t ∈ Icc 0 τ, Tendsto (fun n => f n (x,t)) atTop (𝓝 (Y t))) ∧
      c ≤ ∫⁻ t in Icc 0 τ, G (Y t)) :
    c * volume s ≤ (∫⁻ y, G y) * ENNReal.ofReal T := by
  let F := cost f G
  let W (x : β) := ∫⁻ t in Icc 0 T, F (x,t)
  have hF : Measurable F := measurable_cost hm hG
  have hW : Measurable W := hF.lintegral_prod_right'
  have hsub : s ⊆ {x | c ≤ W x} := by
    intro x hx
    obtain ⟨τ,Y,ht,hlim,hc⟩ := hs x hx
    refine hc.trans (le_trans ?_ (lintegral_mono_set (Icc_subset_Icc_right ht)))
    exact le_of_eq (setLIntegral_congr_fun measurableSet_Icc
      (fun t h => (cost_eq G (hlim t h)).symm))
  refine (mul_le_mul_right (measure_mono hsub) c).trans ((mul_meas_ge_le_lintegral hW c).trans ?_)
  unfold W
  rw [lintegral_lintegral_swap (f := fun x t => F (x,t)) hF.aemeasurable]
  have hb (t : ℝ) : (∫⁻ x, F (x,t)) ≤ ∫⁻ y, G y :=
    cost_bound (f := fun n x => f n (x,t)) (fun n => hf n t) hG
  refine (lintegral_mono hb).trans_eq ?_
  rw [setLIntegral_const,Real.volume_Icc,sub_zero]

end LimitVolume
end TruthMines.FiveBody
