module

public import TruthMines.Results.PhaseOverlap.Linear

/-!
# Separated compact pieces

Labels equal to one outside two chosen sets allow us to ignore all
cross-pairs except those in their product. In particular there is no
energy restriction on the mass we discard.
-/

@[expose] public section

open Set Metric MeasureTheory Real ProbabilityTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.PhaseOverlap

variable {E : Type*} [MeasurableSpace E]

def outside {A : Set E} (ha : MeasurableSet A) : Label E :=
  ⟨Aᶜ.indicator (fun _ => 1), measurable_const.indicator ha.compl, by
    intro x; by_cases h : x ∈ A <;> simp [h]⟩

private lemma total_outside (μ : Measure E) {A : Set E} (ha : MeasurableSet A)
    {f : E → ℝ} (hf : Measurable f) :
    ((μ.withDensity (outside ha)).map f) univ = μ Aᶜ := by
  rw [Measure.map_apply hf MeasurableSet.univ, preimage_univ, withDensity_apply _ .univ,
    setLIntegral_univ]
  exact (lintegral_indicator_const ha.compl 1).trans (one_mul _)

variable [NormedAddCommGroup E]

variable {μ ν : Measure E} [SFinite ν]

lemma separated_cost {A B : Set E} (ha : MeasurableSet A) (hb : MeasurableSet B)
    {δ : ℝ} (hd : ∀ a ∈ A, ∀ b ∈ B, δ ≤ dist a b) :
    energy μ ν (outside ha) (outside hb) kernel ≤
      normalHeight / ENNReal.ofReal δ * (μ A * ν B) := by
  rw [← Measure.prod_prod, ← lintegral_indicator_const (ha.prod hb)]
  apply lintegral_mono
  rintro ⟨x,y⟩
  by_cases h : (x,y) ∈ A ×ˢ B
  · have hx : x ∈ A := h.1
    have hy : y ∈ B := h.2
    rw [indicator_of_mem h]
    simp [shortfall, outside, hx, hy, kernel]
    exact ENNReal.div_le_div_left (ENNReal.ofReal_le_ofReal (hd x hx y hy)) _
  simp only [mem_prod] at h
  by_cases hx : x ∈ A
  · have hy : y ∉ B := fun hy => h ⟨hx,hy⟩
    simp [shortfall, outside, hx, hy]
  simp [shortfall, outside, hx, tsub_eq_zero_of_le (le_self_add : (1 : ℝ≥0∞) ≤ 1 + _)]

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
local notation "γ" => stdGaussian E

/-- A separated pair of sets gives an explicit mass and energy tradeoff. -/
theorem cut_bound (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {A B : Set E} (ha : MeasurableSet A) (hb : MeasurableSet B)
    {δ : ℝ} (hp : 0 < δ) (hd : ∀ a ∈ A, ∀ b ∈ B, δ ≤ dist a b) :
    ∃ H : E × ℝ → ℝ≥0∞, Measurable H ∧
      (∫⁻ g, ∫⁻ t, H (g, t) ^ 2 ∂volume ∂γ) ≤
        normalHeight / ENNReal.ofReal δ * (μ A * ν B) ∧
      ∀ᵐ g ∂γ, ∀ S : Set ℝ, MeasurableSet S →
        (μ.map (slice linear g) ⊓ ν.map (slice linear g)) S ≤
          μ Aᶜ + ν Bᶜ + ∫⁻ t in S, H (g, t) := by
  have he := separated_cost (μ := μ) (ν := ν) ha hb hd
  have hf : energy μ ν (outside ha) (outside hb) kernel < ∞ :=
    he.trans_lt (ENNReal.mul_lt_top
      (ENNReal.div_lt_top height_ne_top (ENNReal.ofReal_pos.mpr hp).ne')
      (ENNReal.mul_lt_top (measure_lt_top _ _) (measure_lt_top _ _)))
  obtain ⟨H, hm, hu, h⟩ := linear_overlap _ _ hf
  refine ⟨H, hm, hu.trans he, ?_⟩
  filter_upwards [h] with g hg
  intro S hs
  have hc := measurable_slice linear_measurable g
  refine (hg S).trans ?_
  rw [Measure.add_apply, withDensity_apply _ hs]
  apply add_le_add_left
  refine (measure_mono (subset_univ S)).trans ?_
  rw [charge, Measure.add_apply, total_outside _ ha hc, total_outside _ hb hc]

end TruthMines.PhaseOverlap
