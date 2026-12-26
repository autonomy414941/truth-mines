module

public import TruthMines.Results.WeakNullPatchEnergy.Basic
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Exhaustion of a half-open optical strip -/

@[expose] public noncomputable section

open MeasureTheory Set Function Metric Filter
open scoped ContDiff Topology

namespace TruthMines.Results.WeakNullPatchEnergy

/-- Pass a uniform bound on the ordinary integrals of a nonnegative function
on truncated strips to integrability on the whole half-open strip. -/
lemma finite_strip {E : Type*} [TopologicalSpace E] [T2Space E] [MeasureSpace E]
    [BorelSpace E] [SecondCountableTopology E] [IsLocallyFiniteMeasure (volume : Measure E)]
    {a : ℝ} {K : Set E} {f : ℝ × E → ℝ} {C : ℝ}
    (ha : a < 0) (hk : IsCompact K)
    (hf : ContinuousOn f (Ico a 0 ×ˢ K)) (hn : ∀ x, 0 ≤ f x)
    (hb : ∀ q ∈ Ioo a 0, (∫ x in Icc a q ×ˢ K, f x) ≤ C) :
    IntegrableOn f (Ico a 0 ×ˢ K) := by
  classical
  let S := Ico a 0 ×ˢ K
  let T (q : ℝ) : Set (ℝ × E) := if q < 0 then Icc a q ×ˢ K else ∅
  have hT (q : ℝ) : T q ⊆ S := by
    unfold T
    split_ifs with hq
    · exact fun _ h => ⟨⟨h.1.1, h.1.2.trans_lt hq⟩, h.2⟩
    exact empty_subset _
  have hcomp (q : ℝ) : IsCompact (T q) := by
    unfold T
    split_ifs
    · exact isCompact_Icc.prod hk
    exact isCompact_empty
  have hcov : AECover (volume.restrict S) (𝓝[<] (0 : ℝ)) T := by
    refine ⟨?_, fun q => (hcomp q).measurableSet⟩
    filter_upwards [ae_restrict_mem (μ := volume) (s := S)
      (measurableSet_Ico.prod hk.measurableSet)] with x hx
    filter_upwards [Ioo_mem_nhdsLT hx.1.2] with q hq
    unfold T
    simp only [hq.2, ↓reduceIte]
    exact ⟨⟨hx.1.1, hq.1.le⟩, hx.2⟩
  refine hcov.integrable_of_integral_bounded_of_nonneg_ae C ?_ (ae_of_all _ hn) ?_
  · intro q
    unfold IntegrableOn
    rw [Measure.restrict_restrict_of_subset (hT q)]
    exact (hf.mono (hT q)).integrableOn_compact (hcomp q)
  filter_upwards [Ioo_mem_nhdsLT ha] with q hq
  rw [Measure.restrict_restrict_of_subset (hT q)]
  unfold T
  simp only [hq.2, ↓reduceIte]
  exact hb _ hq

lemma restrict_nonnegative {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {s t : Set E} {f : E → ℝ} (ht : MeasurableSet t) (hst : s ⊆ t)
    (hf : IntegrableOn f t μ) (hn : ∀ x ∈ t, 0 ≤ f x) :
    (∫ x in s, f x ∂μ) ≤ ∫ x in t, f x ∂μ := by
  apply setIntegral_mono_set hf _ (Eventually.of_forall (fun _ h => hst h))
  filter_upwards [ae_restrict_mem ht] with x hx using hn x hx

end TruthMines.Results.WeakNullPatchEnergy
