module

public import TruthMines.Core.Analysis.FluidKinetic.KineticAveraging
public import TruthMines.Core.Analysis.FluidKinetic.LocalCompactness

/-!
# Strong compactness of velocity averages

Let `ψ ∈ L²(μ)` be a weight that is nondegenerate for `a` with an exponent `0 < α < 2`
(`IsNondegenerate`). If `a(v) · ∇ₓ fₙ = gₙ` with `fₙ` and `gₙ` bounded in `L²(X × V)`, then the averages
`∫ fₙ(x, v) ψ(v) dμ(v)` have a subsequence that converges strongly in `L²(K)` for every set `K` of finite
measure (`exists_subseq_tendsto_velocityAverage`). Nondegeneracy cannot be dropped: for `a = 0`, `gₙ = 0`
and `fₙ(x, v) = uₙ(x) φ(v)` the averages are multiples of the arbitrary bounded sequence `uₙ`.

The densities `fₙ` themselves need only converge weakly. Existence proofs for nonlinear kinetic equations
use this strong convergence to pass to the limit in the collision terms.
`exists_subseq_tendsto_velocityAverage_spacetime` states the result for `∂ₜ + v · ∇ₓ` and bounded
measurable weights that vanish outside a ball, which are nondegenerate.

## References

* F. Golse, B. Perthame, R. Sentis, *Un résultat de compacité pour les équations de transport et
  application au calcul de la limite de la valeur propre principale d'un opérateur de transport*,
  C. R. Acad. Sci. Paris 301 (1985), 341–344.
* F. Golse, P.-L. Lions, B. Perthame, R. Sentis, *Regularity of the moments of the solution of a
  transport equation*, J. Funct. Anal. 76 (1988), 110–125.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Module Set Filter Topology
open scoped RealInnerProductSpace FourierTransform ENNReal NNReal

namespace TruthMines.Core.Analysis.FluidKinetic

variable {X V : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- **Compactness of velocity averages.** If `a(v) · ∇ₓ fₙ = gₙ` with `fₙ` and `gₙ` bounded in
`L²(X × V)` and the weight `ψ ∈ L²(μ)` is nondegenerate with exponent `0 < α < 2`, then a subsequence
of the averages `∫ fₙ ψ dμ` converges in `L²(K)` for every set `K` of finite measure. -/
theorem exists_subseq_tendsto_velocityAverage {μ : Measure V} [IsLocallyFiniteMeasure μ]
    {a : V → X} (ha : Continuous a) {f g : ℕ → X × V → ℂ} {M : ℝ≥0}
    (hf : ∀ n, MemLp (f n) 2 (volume.prod μ)) (hg : ∀ n, MemLp (g n) 2 (volume.prod μ))
    (hfM : ∀ n, eLpNorm (f n) 2 (volume.prod μ) ≤ M)
    (hgM : ∀ n, eLpNorm (g n) 2 (volume.prod μ) ≤ M)
    (h : ∀ n, IsWeakTransport μ a (f n) (g n)) {ψ : V → ℂ} (hψ : MemLp ψ 2 μ) {α : ℝ} {C : ℝ≥0}
    (hC : IsNondegenerate μ a ψ α C) (hα0 : 0 < α) (hα2 : α < 2) :
    ∃ (k : ℕ → ℕ) (ρ : X → ℂ), StrictMono k ∧ MemLp ρ 2 volume ∧
      ∀ K : Set X, volume K ≠ ⊤ →
        Tendsto (fun n => eLpNorm (fun x => velocityAverage μ (f (k n)) ψ x - ρ x) 2
          (volume.restrict K)) atTop (𝓝 0) := by
  let u : ℕ → Lp ℂ 2 (volume : Measure X) := fun n => (memLp_velocityAverage (hf n) hψ).toLp _
  have hu : ∀ n, ‖u n‖ ≤ M * lpNorm ψ 2 μ := by
    intro n
    have h1 := (eLpNorm_velocityAverage_le (hf n).aestronglyMeasurable
      hψ.aestronglyMeasurable).trans (mul_le_mul_left (hfM n) _)
    rw [Lp.norm_toLp]
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hψ.ne) h1
    rwa [ENNReal.toReal_mul, ENNReal.coe_toReal] at h2
  have hc := averagingConst_pos hα2
  have hbound : ∀ n, ∫⁻ ξ, ENNReal.ofReal (‖ξ‖ ^ α) * ‖𝓕 (u n) ξ‖ₑ ^ 2 ≤
      ENNReal.ofReal (4 * (C * averagingConst α * (2 * Real.pi) ^ (-α)) *
        (M : ℝ) ^ (2 - α) * (M : ℝ) ^ α) := by
    intro n
    refine (lintegral_rpow_mul_fourier_velocityAverage_le ha (hf n) (hg n) (h n) hψ hC hα0
      hα2).trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : lpNorm (f n) 2 (volume.prod μ) ≤ M :=
      (ENNReal.toReal_mono ENNReal.coe_ne_top (hfM n)).trans_eq (ENNReal.coe_toReal M)
    have h2 : lpNorm (g n) 2 (volume.prod μ) ≤ M :=
      (ENNReal.toReal_mono ENNReal.coe_ne_top (hgM n)).trans_eq (ENNReal.coe_toReal M)
    have h3 : 0 ≤ lpNorm (f n) 2 (volume.prod μ) := ENNReal.toReal_nonneg
    have h4 : 0 ≤ lpNorm (g n) 2 (volume.prod μ) := ENNReal.toReal_nonneg
    have h5 : 0 ≤ 2 - α := by linarith
    gcongr
  obtain ⟨k, u', hk, hlim⟩ :=
    exists_subseq_tendsto_of_lintegral_fourier_le hu hα0 ENNReal.ofReal_ne_top hbound
  refine ⟨k, u', hk, Lp.memLp u', fun K hK => (hlim K hK).congr fun n => ?_⟩
  refine eLpNorm_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [(memLp_velocityAverage (hf (k n)) hψ).coeFn_toLp] with x hx
  rw [← hx]

/-- **Compactness of velocity averages for `∂ₜ f + v · ∇ₓ f = g`**, for every bounded measurable
weight that vanishes outside a ball. -/
theorem exists_subseq_tendsto_velocityAverage_spacetime {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f g : ℕ → WithLp 2 (ℝ × E) × E → ℂ} {M : ℝ≥0} (hf : ∀ n, MemLp (f n) 2)
    (hg : ∀ n, MemLp (g n) 2) (hfM : ∀ n, eLpNorm (f n) 2 volume ≤ M)
    (hgM : ∀ n, eLpNorm (g n) 2 volume ≤ M)
    (h : ∀ n, IsWeakTransport volume spacetimeVelocity (f n) (g n)) {ψ : E → ℂ}
    (hψ : AEStronglyMeasurable ψ volume) {L R : ℝ≥0} (hL : ∀ v, ‖ψ v‖ ≤ L)
    (hR : ∀ v, (R : ℝ) < ‖v‖ → ψ v = 0) :
    ∃ (k : ℕ → ℕ) (ρ : WithLp 2 (ℝ × E) → ℂ), StrictMono k ∧ MemLp ρ 2 volume ∧
      ∀ K : Set (WithLp 2 (ℝ × E)), volume K ≠ ⊤ →
        Tendsto (fun n => eLpNorm (fun z => velocityAverage volume (f (k n)) ψ z - ρ z) 2
          (volume.restrict K)) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := exists_isNondegenerate_spacetimeVelocity hL hR
  exact exists_subseq_tendsto_velocityAverage continuous_spacetimeVelocity hf hg hfM hgM h
    (memLp_two_of_bounded_of_support hψ hL hR) hC one_pos one_lt_two

end TruthMines.Core.Analysis.FluidKinetic
