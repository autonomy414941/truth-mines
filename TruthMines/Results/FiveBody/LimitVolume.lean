module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-!
# Occupation by a partial limit of volume-preserving maps

A measurable sequence need not converge everywhere. Its limit on the
convergence set sends the restricted volume to a measure dominated by
the target volume. This permits estimates on arbitrary regular pieces of
trajectories without needing a measurable selection of those pieces.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped Topology

namespace LimitVolume

variable {α β : Type*} [TopologicalSpace β] [Zero β]

def domain (f : ℕ → α → β) : Set α :=
  {x | ∃ y, Tendsto (fun n => f n x) atTop (𝓝 y)}

open Classical in
def value (f : ℕ → α → β) (x : α) : β :=
  if x ∈ domain f then atTop.limUnder (fun n => f n x) else 0

def cost (f : ℕ → α → β) (G : β → ENNReal) :=
  (domain f).indicator (fun x => G (value f x))

variable {f : ℕ → α → β} {x : α} {y : β} {G : β → ENNReal}

lemma limit (hx : x ∈ domain f) : Tendsto (fun n => f n x) atTop (𝓝 (value f x)) := by
  simp only [value, hx, ↓reduceIte]
  exact tendsto_nhds_limUnder hx

lemma cost_eq [T2Space β] (G : β → ENNReal) (h : Tendsto (fun n => f n x) atTop (𝓝 y)) :
    cost f G x = G y := by
  have hx : x ∈ domain f := ⟨y,h⟩
  rw [cost,indicator_of_mem hx, tendsto_nhds_unique (limit hx) h]

variable [MeasurableSpace α] [TopologicalSpace.IsCompletelyPseudoMetrizableSpace β]
  [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]

omit [Zero β] in
lemma measurable_domain (hf : ∀ n, Measurable (f n)) : MeasurableSet (domain f) :=
  measurableSet_exists_tendsto hf

lemma measurable_value (hf : ∀ n, Measurable (f n)) : Measurable (value f) := by
  apply measurable_of_restrict_of_restrict_compl (measurable_domain hf)
  · apply measurable_of_tendsto_metrizable' atTop
      (f := fun n => fun z : domain f => f n z)
    · exact fun n => (hf n).comp measurable_subtype_coe
    · exact tendsto_pi_nhds.mpr fun z => limit z.2
  · have he : (domain f)ᶜ.domRestrict (value f) = fun _ => 0 := by
      ext z
      simp only [domRestrict_apply,value,show z.val ∉ domain f from z.2, ↓reduceIte]
    rw [he]
    exact measurable_const

lemma measurable_cost (hf : ∀ n, Measurable (f n)) (hG : Measurable G) :
    Measurable (cost f G) :=
  (hG.comp (measurable_value hf)).indicator (measurable_domain hf)

variable {μ : Measure α} {ν : Measure β}

omit [TopologicalSpace.IsCompletelyPseudoMetrizableSpace β] [SecondCountableTopology β] in
lemma open_bound (hf : ∀ n, MeasurePreserving (f n) μ ν) {U : Set β} (hu : IsOpen U) :
    μ (value f ⁻¹' U ∩ domain f) ≤ ν U := by
  let S (N : ℕ) := {x | ∀ n ≥ N, f n x ∈ U}
  have hs : Monotone S := fun _ _ h _ hx n hn => hx n (h.trans hn)
  have he : value f ⁻¹' U ∩ domain f ⊆ ⋃ n, S n := by
    intro x h
    obtain ⟨N,hN⟩ := eventually_atTop.1 ((limit h.2).eventually (hu.mem_nhds h.1))
    exact mem_iUnion.mpr ⟨N,hN⟩
  refine (measure_mono he).trans ?_
  rw [hs.measure_iUnion]
  exact iSup_le fun n => (measure_mono (show S n ⊆ f n ⁻¹' U from fun _ h => h n le_rfl)).trans_eq
    ((hf n).measure_preimage hu.measurableSet.nullMeasurableSet)

lemma limit_measure_le [ν.OuterRegular] (hf : ∀ n, MeasurePreserving (f n) μ ν) :
    (μ.restrict (domain f)).map (value f) ≤ ν := by
  have hm := measurable_value fun n => (hf n).measurable
  refine Measure.le_iff.mpr fun s hs => ?_
  rw [Measure.map_apply hm hs, Measure.restrict_apply (hm hs)]
  refine le_of_forall_gt_imp_ge_of_dense fun r hr => ?_
  obtain ⟨U,hu,hU,hb⟩ := Measure.OuterRegular.outerRegular hs r hr
  exact (measure_mono (inter_subset_inter (preimage_mono hu) (Subset.refl _))).trans ((open_bound hf hU).trans hb.le)

lemma cost_bound [ν.OuterRegular] (hf : ∀ n, MeasurePreserving (f n) μ ν) (hG : Measurable G) :
    (∫⁻ x, cost f G x ∂μ) ≤ ∫⁻ y, G y ∂ν := by
  have hm := measurable_value fun n => (hf n).measurable
  rw [cost, lintegral_indicator (measurable_domain fun n => (hf n).measurable),
    ← lintegral_map hG hm]
  exact lintegral_mono' (limit_measure_le hf) le_rfl

end LimitVolume
end TruthMines.FiveBody
