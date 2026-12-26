module

public import TruthMines.Results.PhaseOverlap.FrameLower

/-!
# Sharp lower bound in projective angle

Apply the Gaussian converse in both slope coordinates. In angle, each
copy of the estimate captures half of the same interaction integral.
-/

@[expose] public section

open Set Metric MeasureTheory Real ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.PhaseOverlap

local notation "P" => ENNReal.ofReal π

private lemma inversion {M : ℝ → ℝ≥0∞} (hm : Measurable M) :
    (∫⁻ y, weight y * M y) = ∫⁻ t, weight t * M t⁻¹ := by
  rw [← weight_merge hm, ← weight_merge (F := fun t => M t⁻¹) (hm.comp measurable_inv)]
  simp only [inv_inv, add_comm]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure (sphere (0 : E) 1)} [IsFiniteMeasure μ]

namespace Frame

private lemma swap_law {n : ℕ} (hd : Module.finrank ℝ E = n+3) :
    (law E).map Prod.swap = law E := by
  apply Measure.ext_of_lintegral
  intro F hF
  rw [lintegral_map hF measurable_swap, swap (n := n+1) hd hF]

variable {F : (E × E) × ℝ → ℝ≥0∞}

omit [IsFiniteMeasure μ] in
private lemma reverse_chart {n : ℕ} (hd : Module.finrank ℝ E = n+3) (hf : Measurable F)
    (ht : ∀ᵐ p ∂law E, μ.map (phase p.1 p.2) ≤ volume.withDensity (fun t => first F (p,t))) :
    ∀ᵐ p ∂law E, μ.map (phase p.1 p.2) ≤ volume.withDensity (fun t => second F (p,t)) := by
  have ht' := ht
  rw [← swap_law hd] at ht'
  filter_upwards [ae_of_ae_map measurable_swap.aemeasurable ht'] with p hp
  have he := (transport_swap (μ := μ) (ν := μ) 0 0 p).1
  rw [common_self, common_self] at he
  refine pull_bound (f := Inv.inv) (g := Inv.inv) (M := fun t => first F (p.swap,t))
    measurable_inv measurable_inv inv_inv (he.trans_le hp) ?_
  intro W hw
  have hm : Measurable (fun t => F (p.swap,t)) := hf.comp measurable_prodMk_left
  simpa only [first, second, mul_assoc] using!
    inversion (M := fun t => F (p.swap,t) * W t) (hm.mul hw)

end Frame

/-- Every positive majorant has at least this much mean square, even if
the angular energy is infinite. -/
theorem phase_lower (hd : 3 ≤ Module.finrank ℝ E)
    {H : (E × E) × ℝ → ℝ≥0∞} (hm : Measurable H)
    (ht : ∀ᵐ p ∂Frame.law E,
      μ.map (phase p.1 p.2) ≤ (cauchyMeasure 0 1).withDensity (fun t => H (p,t))) :
    dimensionalFactor (Module.finrank ℝ E) * (∫⁻ z, angularKernel z ∂μ.prod μ) ≤
      ∫⁻ p, ∫⁻ t, H (p,t)^2 ∂cauchyMeasure 0 1 ∂Frame.law E := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, Module.finrank ℝ E = n+3 := ⟨Module.finrank ℝ E-3, by omega⟩
  let F z := P⁻¹ * H z
  have hf : Measurable F := measurable_const.mul hm
  have ha : ∀ᵐ p ∂Frame.law E, μ.map (phase p.1 p.2) ≤
      volume.withDensity (fun t => Frame.first F (p,t)) := by
    filter_upwards [ht] with p hp
    have hh : Measurable (fun t => H (p,t)) := hm.comp measurable_prodMk_left
    have hw : Measurable (fun t => P⁻¹ * weight t) := measurable_const.mul weight_measurable
    rw [law_cauchy, ← withDensity_mul _ hw hh] at hp
    refine hp.trans_eq (congrArg (Measure.withDensity volume) ?_)
    funext t
    rw [Pi.mul_apply, Frame.first, mul_assoc, mul_left_comm]
  have hb := Frame.reverse_chart hn hf ha
  have h := add_le_add (Frame.frame_lower hn (Frame.measurable_first hf) ha)
    (Frame.frame_lower hn (Frame.measurable_second hf) hb)
  rw [← two_mul, Frame.cost_both hn hf] at h
  have h' := mul_le_mul_right h P
  rw [angular_scaling hn, energy_zero, cauchy_scaling hm] at h'
  exact h'

end TruthMines.PhaseOverlap
