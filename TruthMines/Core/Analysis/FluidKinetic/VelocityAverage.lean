module

public import TruthMines.Core.Analysis.FluidKinetic.TransportEquation
public import TruthMines.Core.Analysis.FluidKinetic.VelocityNondegeneracy

/-!
# Velocity averages of weak solutions of the transport equation

* `velocityAverage`: the average `∫ f(x, v) ψ(v) dμ(v)`;
* `eLpNorm_velocityAverage_le`: averages with a weight in `L²(μ)` map `L²(X × V)` to `L²(X)`;
* `enorm_integral_velocityAverage_mul_fourier_le`: if `a(v) · ∇ₓ f = g`, then the average tested
  against the Fourier transform of a Schwartz function `φ` is at most `‖δ f + g‖` times the norm of `φ`
  in `L²` with the weight `∫ |ψ(v)|² |δ + 2πi ξ · a(v)|⁻² dμ(v)`.

The last estimate applies the resolvent identity at almost every velocity and Cauchy–Schwarz in `v`. It
does not use a partial Fourier transform of functions on `X × V`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Module Set Filter Topology
open scoped RealInnerProductSpace SchwartzMap FourierTransform ENNReal NNReal

namespace TruthMines.Core.Analysis.FluidKinetic

variable {X V : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- The velocity average `∫ f(x, v) ψ(v) dμ(v)`. -/
def velocityAverage (μ : Measure V) (f : X × V → ℂ) (ψ : V → ℂ) (x : X) : ℂ :=
  ∫ v, f (x, v) * ψ v ∂μ

section Average

variable {μ : Measure V} [IsLocallyFiniteMeasure μ] {f g : X × V → ℂ} {ψ : V → ℂ}

omit [BorelSpace V] in
lemma aestronglyMeasurable_velocityAverage (hf : AEStronglyMeasurable f (volume.prod μ))
    (hψ : AEStronglyMeasurable ψ μ) : AEStronglyMeasurable (velocityAverage μ f ψ) volume :=
  (hf.mul hψ.comp_snd).integral_prod_right'

omit [BorelSpace V] in
/-- Velocity averages of square integrable densities are square integrable. -/
theorem eLpNorm_velocityAverage_le (hf : AEStronglyMeasurable f (volume.prod μ))
    (hψ : AEStronglyMeasurable ψ μ) :
    eLpNorm (velocityAverage μ f ψ) 2 volume ≤ eLpNorm f 2 (volume.prod μ) * eLpNorm ψ 2 μ := by
  rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, mul_pow,
    eLpNorm_two_sq (aestronglyMeasurable_velocityAverage hf hψ), eLpNorm_two_sq hf,
    lintegral_prod _ (hf.enorm.pow_const 2),
    ← lintegral_mul_const'' _ (hf.enorm.pow_const 2).lintegral_prod_right']
  refine lintegral_mono_ae ?_
  filter_upwards [hf.prodMk_left] with x hx
  calc ‖velocityAverage μ f ψ x‖ₑ ^ 2 ≤ (eLpNorm (fun v => f (x, v)) 2 μ * eLpNorm ψ 2 μ) ^ 2 :=
        pow_le_pow_left' (enorm_integral_mul_le hx hψ) 2
    _ = _ := by rw [mul_pow, eLpNorm_two_sq hx]

omit [BorelSpace V] in
theorem memLp_velocityAverage (hf : MemLp f 2 (volume.prod μ)) (hψ : MemLp ψ 2 μ) :
    MemLp (velocityAverage μ f ψ) 2 volume :=
  (eLpNorm_velocityAverage_le hf.aestronglyMeasurable hψ.aestronglyMeasurable).trans_lt
    (ENNReal.mul_lt_top hf hψ)

/-- The squared weight `∫ |ψ(v)|² |δ + 2πi a(v) · ξ|⁻² dμ(v)` in the dual estimate. -/
def resolventWeight (μ : Measure V) (a : V → X) (ψ : V → ℂ) (δ : ℝ) (ξ : X) : ℝ≥0∞ :=
  ∫⁻ v, ‖ψ v‖ₑ ^ 2 * ‖resolventSymbol δ (a v) ξ‖ₑ ^ 2 ∂μ

variable {a : V → X}

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma continuous_resolventSymbol (ha : Continuous a) {δ : ℝ} (hδ : 0 < δ) :
    Continuous fun p : V × X => resolventSymbol δ (a p.1) p.2 := by
  unfold resolventSymbol
  exact Continuous.inv₀ (by fun_prop) fun p => resolvent_ne_zero hδ _ _

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
lemma enorm_resolventSymbol_sq_le {δ : ℝ} (hδ : 0 < δ) (b ξ : X) :
    ‖resolventSymbol δ b ξ‖ₑ ^ 2 ≤ ENNReal.ofReal ((δ ^ 2)⁻¹) := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), norm_resolventSymbol_sq]
  refine ENNReal.ofReal_le_ofReal (inv_anti₀ (by positivity) ?_)
  linarith [sq_nonneg (2 * Real.pi * ⟪ξ, b⟫)]

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [FiniteDimensional ℝ V] [BorelSpace V] [IsLocallyFiniteMeasure μ] in
lemma resolventWeight_le {δ : ℝ} (hδ : 0 < δ) (hψ : AEStronglyMeasurable ψ μ) (ξ : X) :
    resolventWeight μ a ψ δ ξ ≤ ENNReal.ofReal ((δ ^ 2)⁻¹) * eLpNorm ψ 2 μ ^ 2 := by
  rw [eLpNorm_two_sq hψ, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun v => ?_
  rw [mul_comm]
  exact mul_le_mul_left (enorm_resolventSymbol_sq_le hδ _ _) _

omit [IsLocallyFiniteMeasure μ] in
lemma aemeasurable_resolvent_integrand (ha : Continuous a) {δ : ℝ} (hδ : 0 < δ)
    (hψ : AEStronglyMeasurable ψ μ) :
    AEMeasurable (fun p : X × V => ‖ψ p.2‖ₑ ^ 2 * ‖resolventSymbol δ (a p.2) p.1‖ₑ ^ 2)
      ((volume : Measure X).prod μ) :=
  (hψ.comp_snd.enorm.pow_const 2).mul
    ((((continuous_resolventSymbol ha hδ).comp continuous_swap).measurable.enorm.pow_const
      2).aemeasurable)

/-- **The dual estimate.** The average of a weak solution, tested against the Fourier transform of a
Schwartz function `φ`, is bounded by `‖δ f + g‖` times a weighted norm of `φ`. -/
theorem enorm_integral_velocityAverage_mul_fourier_le (ha : Continuous a)
    (hf : MemLp f 2 (volume.prod μ)) (hg : MemLp g 2 (volume.prod μ)) (h : IsWeakTransport μ a f g)
    (hψ : MemLp ψ 2 μ) {δ : ℝ} (hδ : 0 < δ) (φ : 𝓢(X, ℂ)) :
    ‖∫ x, velocityAverage μ f ψ x * (𝓕 φ : 𝓢(X, ℂ)) x‖ₑ ≤
      eLpNorm (fun p => δ * f p + g p) 2 (volume.prod μ) *
        (∫⁻ ξ, resolventWeight μ a ψ δ ξ * ‖φ ξ‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
  set F : 𝓢(X, ℂ) := 𝓕 φ
  have hF : MemLp F 2 volume := F.memLp 2 volume
  have hk : MemLp (fun p => δ * f p + g p) 2 (volume.prod μ) := (hf.const_mul (δ : ℂ)).add hg
  -- exchange the integrals
  have hψF : MemLp (fun p : X × V => ψ p.2 * F p.1) 2 (volume.prod μ) := by
    have hm : AEStronglyMeasurable (fun p : X × V => ψ p.2 * F p.1) (volume.prod μ) :=
      hψ.aestronglyMeasurable.comp_snd.mul hF.aestronglyMeasurable.comp_fst
    rw [memLp_two_iff_integrable_sq_norm hm]
    have := ((memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mp hF).mul_prod
      ((memLp_two_iff_integrable_sq_norm hψ.aestronglyMeasurable).mp hψ)
    refine this.congr (.of_forall fun p => ?_)
    simp only [norm_mul, mul_pow]
    ring
  have hint : Integrable (fun p : X × V => f p * (ψ p.2 * F p.1)) (volume.prod μ) :=
    hf.integrable_mul hψF
  have e1 : ∫ x, velocityAverage μ f ψ x * F x =
      ∫ v, ψ v * (∫ x, f (x, v) * F x) ∂μ := by
    calc ∫ x, velocityAverage μ f ψ x * F x
        = ∫ x, (∫ v, f (x, v) * (ψ v * F x) ∂μ) := by
          refine integral_congr_ae (.of_forall fun x => ?_)
          simp only [velocityAverage]
          rw [← integral_mul_const]
          exact integral_congr_ae (.of_forall fun v => by ring)
      _ = ∫ v, (∫ x, f (x, v) * (ψ v * F x)) ∂μ := integral_integral_swap hint
      _ = _ := by
          refine integral_congr_ae (.of_forall fun v => ?_)
          simp only
          rw [← integral_const_mul]
          exact integral_congr_ae (.of_forall fun x => by ring)
  -- the resolvent estimate on slices
  let N : V → ℝ≥0∞ := fun v => (∫⁻ x, ‖δ * f (x, v) + g (x, v)‖ₑ ^ 2) ^ (1 / 2 : ℝ)
  let P : V → ℝ≥0∞ := fun v =>
    ‖ψ v‖ₑ * (∫⁻ ξ, ‖resolventSymbol δ (a v) ξ * φ ξ‖ₑ ^ 2) ^ (1 / 2 : ℝ)
  have hres : ∀ v, Continuous (resolventSymbol δ (a v)) := fun v =>
    (continuous_resolventSymbol ha hδ).comp (by fun_prop : Continuous fun ξ : X => (v, ξ))
  have hslice : ∀ᵐ v ∂μ, ‖ψ v * (∫ x, f (x, v) * F x)‖ₑ ≤ N v * P v := by
    filter_upwards [h.ae_slice ha hf hg] with v hv
    obtain ⟨h1, h2, h3⟩ := hv
    have := enorm_integral_mul_fourier_le h1 h2 h3 hδ φ
    have h4 : MemLp (fun x => δ * f (x, v) + g (x, v)) 2 := (h1.const_mul (δ : ℂ)).add h2
    have h5 : AEStronglyMeasurable (fun ξ => resolventSymbol δ (a v) ξ * φ ξ) volume :=
      ((hres v).mul φ.continuous).aestronglyMeasurable
    rw [eLpNorm_two_eq h4.aestronglyMeasurable, eLpNorm_two_eq h5] at this
    rw [enorm_mul]
    calc ‖ψ v‖ₑ * ‖∫ x, f (x, v) * F x‖ₑ ≤ ‖ψ v‖ₑ * _ := mul_le_mul_right this _
      _ = N v * P v := by simp only [N, P]; ring
  have hNm : AEMeasurable (fun v => ∫⁻ x, ‖δ * f (x, v) + g (x, v)‖ₑ ^ 2) μ :=
    (hk.aestronglyMeasurable.enorm.pow_const 2).lintegral_prod_left'
  have hRm : AEMeasurable (fun p : X × V => ‖resolventSymbol δ (a p.2) p.1 * φ p.1‖ₑ ^ 2)
      ((volume : Measure X).prod μ) := by
    have hc : Continuous fun p : X × V => resolventSymbol δ (a p.2) p.1 * φ p.1 :=
      ((continuous_resolventSymbol ha hδ).comp continuous_swap).mul
        (φ.continuous.comp continuous_fst)
    exact (hc.measurable.enorm.pow_const 2).aemeasurable
  have hPm : AEMeasurable P μ :=
    hψ.aestronglyMeasurable.enorm.mul (hRm.lintegral_prod_left'.pow_const _)
  have hN2 : ∀ v, N v ^ 2 = ∫⁻ x, ‖δ * f (x, v) + g (x, v)‖ₑ ^ 2 := fun v => by
    simp only [N]
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hP2 : ∀ v, P v ^ 2 = ∫⁻ ξ, ‖ψ v‖ₑ ^ 2 * ‖resolventSymbol δ (a v) ξ‖ₑ ^ 2 * ‖φ ξ‖ₑ ^ 2 := by
    intro v
    simp only [P]
    rw [mul_pow, ← ENNReal.rpow_natCast (_ ^ (1 / 2 : ℝ)), ← ENNReal.rpow_mul]
    norm_num
    rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top enorm_ne_top)]
    refine lintegral_congr fun ξ => ?_
    rw [mul_pow, mul_assoc]
  have hsum : ∫⁻ v, P v ^ 2 ∂μ = ∫⁻ ξ, resolventWeight μ a ψ δ ξ * ‖φ ξ‖ₑ ^ 2 := by
    simp only [hP2]
    rw [← lintegral_lintegral_swap]
    · refine lintegral_congr fun ξ => ?_
      rw [resolventWeight, ← lintegral_mul_const' _ _ (ENNReal.pow_ne_top enorm_ne_top)]
    · exact (aemeasurable_resolvent_integrand ha hδ hψ.aestronglyMeasurable).mul
        ((φ.continuous.comp continuous_fst).measurable.enorm.pow_const 2).aemeasurable
  rw [e1]
  calc ‖∫ v, ψ v * (∫ x, f (x, v) * F x) ∂μ‖ₑ
      ≤ ∫⁻ v, ‖ψ v * (∫ x, f (x, v) * F x)‖ₑ ∂μ := enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ v, N v * P v ∂μ := lintegral_mono_ae hslice
    _ ≤ (∫⁻ v, N v ^ 2 ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ v, P v ^ 2 ∂μ) ^ (1 / 2 : ℝ) :=
        lintegral_mul_le_sqrt (hNm.pow_const _) hPm
    _ = _ := by
        rw [hsum, eLpNorm_two_eq hk.aestronglyMeasurable,
          lintegral_prod_symm _ (hk.aestronglyMeasurable.enorm.pow_const 2)]
        simp only [hN2]

end Average

end TruthMines.Core.Analysis.FluidKinetic
