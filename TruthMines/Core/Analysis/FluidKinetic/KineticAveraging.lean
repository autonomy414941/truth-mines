module

public import TruthMines.Core.Analysis.FluidKinetic.HTheorem
public import TruthMines.Core.Analysis.FluidKinetic.LocalAveraging

/-!
# Velocity averaging for kinetic equations

For a bounded measurable weight `ψ` that vanishes outside a ball, the averages `∫ f(·, v) ψ(v) dv` gain
half a derivative:

* `memSobolev_half_velocityAverage_stationary`: for `v · ∇ₓ f = g`;
* `memSobolev_half_velocityAverage`: for `∂ₜ f + v · ∇ₓ f = g`, in time and position jointly;
* `IsWeakBoltzmannSolutionOn.memSobolev_half`: for weak solutions of the Boltzmann equation
  `∂ₜ F + v · ∇ₓ F = Q(F)` on a set of times and positions, locally, with the collision operator of
  `TruthMines.Core.Analysis.FluidKinetic.CollisionOperator`.

The Boltzmann statement assumes that `F` and `Q(F)` are locally square integrable. It is a regularity
statement for solutions with these bounds and says nothing about their existence. Constant Maxwellians
are examples (`isWeakBoltzmannSolutionOn_maxwellian`). The bound on `Q(F)` is not available for the
renormalized solutions of DiPerna and Lions, where averaging is applied to functions such as
`log (1 + F)` instead.

## References

* F. Golse, P.-L. Lions, B. Perthame, R. Sentis, *Regularity of the moments of the solution of a
  transport equation*, J. Funct. Anal. 76 (1988), 110–125.
* C. Cercignani, R. Illner, M. Pulvirenti, *The Mathematical Theory of Dilute Gases*.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Module Set Filter TemperedDistribution
open scoped RealInnerProductSpace SchwartzMap ContDiff ENNReal NNReal

namespace TruthMines.Core.Analysis.FluidKinetic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Bounded measurable weights that vanish outside a ball are square integrable. -/
lemma memLp_two_of_bounded_of_support {ψ : E → ℂ} (hψ : AEStronglyMeasurable ψ volume) {M R : ℝ≥0}
    (hM : ∀ v, ‖ψ v‖ ≤ M) (hR : ∀ v, (R : ℝ) < ‖v‖ → ψ v = 0) : MemLp ψ 2 volume := by
  have hs : MeasurableSet (closedBall (0 : E) R) := measurableSet_closedBall
  have h1 : MemLp ((closedBall (0 : E) R).indicator fun _ => (M : ℝ)) 2 volume :=
    memLp_indicator_const 2 hs.nullMeasurableSet _ (Or.inr measure_closedBall_lt_top.ne)
  refine h1.mono hψ (.of_forall fun v => ?_)
  by_cases hv : ‖v‖ ≤ R
  · rw [indicator_of_mem (by simpa using hv)]
    exact (hM v).trans (le_abs_self _)
  · rw [hR v (not_le.mp hv), norm_zero]
    exact norm_nonneg _

/-- **Averaging lemma for `v · ∇ₓ f = g`.** For `f, g ∈ L²(E × E)` and a bounded measurable weight that
vanishes outside a ball, the velocity average lies in `H^{1/2}(E)`. -/
theorem memSobolev_half_velocityAverage_stationary {f g : E × E → ℂ} (hf : MemLp f 2)
    (hg : MemLp g 2) (h : IsWeakTransport volume id f g) {ψ : E → ℂ}
    (hψ : AEStronglyMeasurable ψ volume) {M R : ℝ≥0} (hM : ∀ v, ‖ψ v‖ ≤ M)
    (hR : ∀ v, (R : ℝ) < ‖v‖ → ψ v = 0) :
    ∃ hρ : MemLp (velocityAverage volume f ψ) 2 volume,
      MemSobolev (1 / 2) 2 (hρ.toLp _ : 𝓢'(E, ℂ)) :=
  ⟨_, memSobolev_velocityAverage continuous_id hf hg h (memLp_two_of_bounded_of_support hψ hM hR)
    (isNondegenerate_id hM hR) one_pos one_lt_two⟩

/-- **Averaging lemma for `∂ₜ f + v · ∇ₓ f = g`.** For `f, g ∈ L²` on time, position and velocity, and a
bounded measurable weight that vanishes outside a ball, the velocity average lies in `H^{1/2}` in time
and position jointly. -/
theorem memSobolev_half_velocityAverage {f g : WithLp 2 (ℝ × E) × E → ℂ} (hf : MemLp f 2)
    (hg : MemLp g 2) (h : IsWeakTransport volume spacetimeVelocity f g) {ψ : E → ℂ}
    (hψ : AEStronglyMeasurable ψ volume) {M R : ℝ≥0} (hM : ∀ v, ‖ψ v‖ ≤ M)
    (hR : ∀ v, (R : ℝ) < ‖v‖ → ψ v = 0) :
    ∃ hρ : MemLp (velocityAverage volume f ψ) 2 volume,
      MemSobolev (1 / 2) 2 (hρ.toLp _ : 𝓢'(WithLp 2 (ℝ × E), ℂ)) := by
  obtain ⟨C, hC⟩ := exists_isNondegenerate_spacetimeVelocity hM hR
  exact ⟨_, memSobolev_velocityAverage continuous_spacetimeVelocity hf hg h
    (memLp_two_of_bounded_of_support hψ hM hR) hC one_pos one_lt_two⟩

/-- `F(t, x, v)` is a weak solution of the Boltzmann equation `∂ₜ F + v · ∇ₓ F = Q(F)` with collision
kernel `K` on the set `Ω` of times and positions: the collision integral converges absolutely at almost
every point of `Ω × E`, and the equation holds in the sense of distributions on `Ω × E`. In particular
`F` and `Q(F)` are integrable on compact subsets of `Ω × E` (`IsWeakTransportOn`). The definition does
not require `F ≥ 0`. -/
structure IsWeakBoltzmannSolutionOn (K : CollisionKernel) (Ω : Set (WithLp 2 (ℝ × E)))
    (F : WithLp 2 (ℝ × E) × E → ℝ) : Prop where
  integrable_netFlux : ∀ᵐ p ∂(volume.restrict Ω).prod (volume : Measure E),
    Integrable (fun y : E × sphere (0 : E) 1 => K.netFlux (fun w => F (p.1, w)) ((p.2, y.1), y.2))
      ((volume : Measure E).prod (volume : Measure E).toSphere)
  isWeakTransportOn : IsWeakTransportOn volume spacetimeVelocity Ω (fun p => (F p : ℂ))
    fun p => (K.collisionOperator (fun w => F (p.1, w)) p.2 : ℂ)

/-- Maxwellians that do not depend on time and position solve the Boltzmann equation. -/
theorem isWeakBoltzmannSolutionOn_maxwellian (K : CollisionKernel) (ρ : ℝ) (u : E) (T : ℝ) :
    IsWeakBoltzmannSolutionOn K univ fun p : WithLp 2 (ℝ × E) × E => maxwellian ρ u T p.2 where
  integrable_netFlux := .of_forall fun p => by simp [K.netFlux_maxwellian]
  isWeakTransportOn := by
    have hM : ContDiff ℝ 1 (maxwellian ρ u T) := contDiff_const.mul
      ((((contDiff_id.sub contDiff_const).norm_sq ℝ).neg.div_const _).exp)
    have hs : ContDiff ℝ 1 fun v : E => (maxwellian ρ u T v : ℂ) :=
      Complex.ofRealCLM.contDiff.comp hM
    have hc : ContDiff ℝ 1 fun p : WithLp 2 (ℝ × E) × E => (maxwellian ρ u T p.2 : ℂ) :=
      hs.comp contDiff_snd
    have h := isWeakTransport_of_contDiff (μ := (volume : Measure E))
      (continuous_spacetimeVelocity (E := E)) hc
    have e : ∀ p : WithLp 2 (ℝ × E) × E,
        fderiv ℝ (fun p : WithLp 2 (ℝ × E) × E => (maxwellian ρ u T p.2 : ℂ)) p
          (spacetimeVelocity p.2, 0) = 0 := fun p => by
      have h1 : HasFDerivAt (fun p : WithLp 2 (ℝ × E) × E => (maxwellian ρ u T p.2 : ℂ)) _ p :=
        ((hs.differentiable one_ne_zero) p.2).hasFDerivAt.comp p hasFDerivAt_snd
      rw [h1.fderiv]
      simp
    simp only [e] at h
    simpa [IsWeakTransport, K.collisionOperator_maxwellian] using h

/-- **Averaging for the Boltzmann equation.** Let `F` be a weak solution on `Ω` such that `F` and `Q(F)`
are square integrable on compact subsets of `Ω × E`. Then for every bounded measurable weight `ψ` that
vanishes outside a ball, the local mass of `F ψ` is locally in `H^{1/2}` in time and position: its product
with any smooth `χ` with compact support in `Ω` lies in `H^{1/2}`. -/
theorem IsWeakBoltzmannSolutionOn.memSobolev_half {K : CollisionKernel} {Ω : Set (WithLp 2 (ℝ × E))}
    {F : WithLp 2 (ℝ × E) × E → ℝ} (h : IsWeakBoltzmannSolutionOn K Ω F)
    (hF : ∀ S, IsCompact S → S ⊆ Ω ×ˢ univ → MemLp F 2 (volume.restrict S))
    (hQ : ∀ S, IsCompact S → S ⊆ Ω ×ˢ univ →
      MemLp (fun p => K.collisionOperator (fun w => F (p.1, w)) p.2) 2 (volume.restrict S))
    {ψ : E → ℝ} (hψ : AEStronglyMeasurable ψ volume) {M R : ℝ≥0} (hM : ∀ v, |ψ v| ≤ M)
    (hR : ∀ v, (R : ℝ) < ‖v‖ → ψ v = 0) {χ : WithLp 2 (ℝ × E) → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχΩ : tsupport χ ⊆ Ω) :
    ∃ hρ : MemLp (fun z => ((χ z * mass (fun v => F (z, v) * ψ v) : ℝ) : ℂ)) 2 volume,
      MemSobolev (1 / 2) 2 (hρ.toLp _ : 𝓢'(WithLp 2 (ℝ × E), ℂ)) := by
  have hM' : ∀ v, ‖(ψ v : ℂ)‖ ≤ M := fun v => by simpa using hM v
  have hR' : ∀ v, (R : ℝ) < ‖v‖ → (ψ v : ℂ) = 0 := fun v hv => by simp [hR v hv]
  obtain ⟨C, hC⟩ := exists_isNondegenerate_spacetimeVelocity hM' hR'
  have key := h.isWeakTransportOn.memSobolev_velocityAverage continuous_spacetimeVelocity
    (fun S hS hSΩ => (hF S hS hSΩ).ofReal) (fun S hS hSΩ => (hQ S hS hSΩ).ofReal)
    (memLp_two_of_bounded_of_support (Complex.continuous_ofReal.comp_aestronglyMeasurable hψ) hM' hR')
    hR' hC one_pos one_lt_two hχ hχc hχΩ
  have e : (fun z => (χ z : ℂ) * velocityAverage volume
      (fun p : WithLp 2 (ℝ × E) × E => (F p : ℂ)) (fun v => (ψ v : ℂ)) z) =
      fun z => ((χ z * mass (fun v => F (z, v) * ψ v) : ℝ) : ℂ) := by
    funext z
    rw [mass, velocityAverage, Complex.ofReal_mul, ← integral_complex_ofReal]
    simp only [Complex.ofReal_mul]
  rwa [e] at key

end TruthMines.Core.Analysis.FluidKinetic
