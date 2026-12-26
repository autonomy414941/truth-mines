module
public import TruthMines.Results.WilsonThinSlope.Statement
public import TruthMines.Results.WilsonThinSlope.TwoScales


@[expose] public section

open Filter MeasureTheory Set
open scoped Topology BigOperators Real ComplexConjugate

namespace TruthMines.Results.WilsonThinSlope

noncomputable section

lemma cut_tends {s : ℝ → Set X} (hs : ∀ ε, MeasurableSet (s ε))
    {f g : X → ℝ} (hf : Integrable f)
    (h : ∀ k : X, k ≠ 0 → ∀ᶠ ε in 𝓝[>] (0 : ℝ), (s ε).indicator f k = g k) :
    Tendsto (fun ε => ∫ k in s ε, f k) (𝓝[>] 0) (𝓝 (∫ k, g k)) := by
  simp_rw [← integral_indicator (hs _)]
  refine tendsto_integral_filter_of_dominated_convergence (fun k => ‖f k‖)
    (Eventually.of_forall fun ε => (hf.indicator (hs ε)).aestronglyMeasurable)
    (Eventually.of_forall fun ε => Eventually.of_forall fun k => ?_) hf.norm ?_
  · by_cases hk : k ∈ s ε <;> simp [hk]
  · filter_upwards [ne_zero_ae] with k hk
    exact tendsto_const_nhds.congr' ((h k hk).mono fun _ hε => hε.symm)

lemma remainder_tends {n : ℕ} (hr : Integrable (remainder n)) :
    Tendsto (fun ε => ∫ k in shell ε, remainder n k) (𝓝[>] 0)
      (𝓝 (∫ k, remainder n k)) := by
  refine cut_tends shell_meas hr fun k hk => ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (norm_pos_iff.mpr hk))] with ε hε
  by_cases h : k ∈ zone
  · exact indicator_of_mem (show k ∈ shell ε from ⟨h,hε⟩) _
  · simp [shell, h, remainder]

def bulkError (k : X) := bulk k - ultraviolet k

lemma error_tends (n : ℕ) (h : IntegrableOn bulkError zone) :
    Tendsto (fun ε => ∫ k in ann (ε/n) ε, bulk k - ultraviolet k) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun ε => ∫ k in ann (ε/n) ε, zone.indicator bulkError k)
      (𝓝[>] 0) (𝓝 (∫ _ : X, (0 : ℝ))) := by
    refine cut_tends (fun ε => ann_meas _ _) (h.integrable_indicator zone_meas)
      (g := fun _ => 0) fun k hk => ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (norm_pos_iff.mpr hk))]
      with ε hε
    exact indicator_of_notMem (fun hk' => not_le.mpr hε hk'.2) _
  rw [integral_zero] at ht
  apply ht.congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)] with ε hε
  apply setIntegral_congr_fun (ann_meas _ _)
  intro k hk
  exact indicator_of_mem (zone_of_norm (hk.2.trans (le_of_lt hε))) _

def finitePart (n : ℕ) :=
  -(1 - ((n : ℝ)^4)⁻¹) / 4 + (∫ k, remainder n k) / (2 * π)^4

def shift (n : ℕ) := finitePart n - 65 / (12 * π^2) * Real.log n

lemma regulated_limit {n : ℕ} (hn : 2 ≤ n)
    (hb : ∀ a : ℝ, 0 < a → IntegrableOn bulk (shell a))
    (hz : ∀ a : ℝ, 0 < a → IntegrableOn (constraint n) (shell a))
    (he : IntegrableOn bulkError zone)
    (hr : Integrable (remainder n)) :
    Tendsto (regulated n) (𝓝[>] 0) (𝓝 (shift n)) := by
  have hl := (remainder_tends hr).add (error_tends n he)
  rw [add_zero] at hl
  unfold shift finitePart
  apply Tendsto.congr' _ (((hl.div_const _).const_add _).sub_const _)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (inv_pos.mpr (width_pos hn)))] with ε hε hu
  exact (cut_regroup hn hε hu hb (hz ε hε)).symm

lemma finitePart_limit (hr : TwoScales remainder) : Converges finitePart := by
  obtain ⟨c,hc⟩ := hr.converges
  have ht : Tendsto (fun n : ℕ => ((n : ℝ)^4)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      ((tendsto_pow_atTop (by decide : 4 ≠ 0)).comp tendsto_natCast_atTop_atTop)
  exact ⟨_, (((ht.const_sub 1).neg).div_const 4).add (hc.div_const ((2 * π)^4))⟩

lemma slope_of_estimates
    (hb : ∀ a : ℝ, 0 < a → IntegrableOn bulk (shell a))
    (hz : ∀ n : ℕ, 2 ≤ n → ∀ a : ℝ, 0 < a → IntegrableOn (constraint n) (shell a))
    (he : IntegrableOn bulkError zone)
    (hr : TwoScales remainder) : Claim.straightSlope := by
  obtain ⟨c,hc⟩ := finitePart_limit hr
  refine ⟨shift,c,?_,?_⟩
  · intro n hn
    exact ⟨fun ε hε => ⟨hb _ (div_pos hε (by positivity)), hz n hn ε hε⟩,
      regulated_limit hn hb (hz n hn) he (hr.integrable hn)⟩
  · simpa [shift] using hc

end

end TruthMines.Results.WilsonThinSlope
