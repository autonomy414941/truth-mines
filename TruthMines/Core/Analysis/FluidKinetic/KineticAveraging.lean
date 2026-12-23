module

public import TruthMines.Core.Analysis.FluidKinetic.CollisionOperator
public import TruthMines.Core.Analysis.FluidKinetic.VelocityAveraging

/-!
# Velocity averaging for kinetic equations

For a bounded measurable weight `ψ` that vanishes outside a ball, the averages `∫ f(·, v) ψ(v) dv` gain
half a derivative:

* `memSobolev_half_velocityAverage_stationary`: for `v · ∇ₓ f = g`;
* `memSobolev_half_velocityAverage`: for `∂ₜ f + v · ∇ₓ f = g`, in time and position jointly;
* `IsWeakBoltzmannSolution.memSobolev_half`: for the Boltzmann equation
  `∂ₜ F + v · ∇ₓ F = Q(F)` with the collision operator of
  `TruthMines.Core.Analysis.FluidKinetic.CollisionOperator`.

The Boltzmann statement assumes `F ∈ L²` and `Q(F) ∈ L²`. It is a regularity statement for solutions
with these bounds. It says nothing about their existence, and the bound on `Q(F)` is not available for
the renormalized solutions of DiPerna and Lions, where averaging is applied to `log (1 + F)` instead.

## References

* F. Golse, P.-L. Lions, B. Perthame, R. Sentis, *Regularity of the moments of the solution of a
  transport equation*, J. Funct. Anal. 76 (1988), 110–125.
* C. Cercignani, R. Illner, M. Pulvirenti, *The Mathematical Theory of Dilute Gases*, Section 5.3.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Module Set Filter TemperedDistribution
open scoped RealInnerProductSpace SchwartzMap ENNReal NNReal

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

/-- `F(t, x, v)` is a weak solution of the Boltzmann equation `∂ₜ F + v · ∇ₓ F = Q(F)` with
collision kernel `K`. -/
def IsWeakBoltzmannSolution (K : CollisionKernel) (F : WithLp 2 (ℝ × E) × E → ℝ) : Prop :=
  IsWeakTransport volume spacetimeVelocity (fun p => (F p : ℂ))
    fun p => (K.collisionOperator (fun w => F (p.1, w)) p.2 : ℂ)

/-- **Averaging for the Boltzmann equation.** If `F` is a weak solution with `F ∈ L²` and `Q(F) ∈ L²`, then
for every bounded measurable weight `ψ` that vanishes outside a ball the local mass of `F ψ` lies in
`H^{1/2}` in time and position. -/
theorem IsWeakBoltzmannSolution.memSobolev_half {K : CollisionKernel}
    {F : WithLp 2 (ℝ × E) × E → ℝ} (h : IsWeakBoltzmannSolution K F) (hF : MemLp F 2)
    (hQ : MemLp (fun p : WithLp 2 (ℝ × E) × E => K.collisionOperator (fun w => F (p.1, w)) p.2) 2)
    {ψ : E → ℝ} (hψ : AEStronglyMeasurable ψ volume) {M R : ℝ≥0} (hM : ∀ v, |ψ v| ≤ M)
    (hR : ∀ v, (R : ℝ) < ‖v‖ → ψ v = 0) :
    ∃ hρ : MemLp (fun z => (mass (fun v => F (z, v) * ψ v) : ℂ)) 2 volume,
      MemSobolev (1 / 2) 2 (hρ.toLp _ : 𝓢'(WithLp 2 (ℝ × E), ℂ)) := by
  have hF' : MemLp (fun p => (F p : ℂ)) 2 := hF.ofReal
  have hQ' : MemLp (fun p : WithLp 2 (ℝ × E) × E =>
      (K.collisionOperator (fun w => F (p.1, w)) p.2 : ℂ)) 2 := hQ.ofReal
  have key := memSobolev_half_velocityAverage (ψ := fun v => (ψ v : ℂ)) hF' hQ' h
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hψ) (M := M) (R := R)
    (fun v => by simpa using hM v) (fun v hv => by simp [hR v hv])
  have e : velocityAverage volume (fun p : WithLp 2 (ℝ × E) × E => (F p : ℂ)) (fun v => (ψ v : ℂ)) =
      fun z => (mass (fun v => F (z, v) * ψ v) : ℂ) := by
    funext z
    rw [mass, velocityAverage, ← integral_complex_ofReal]
    simp only [Complex.ofReal_mul]
  rwa [e] at key

end TruthMines.Core.Analysis.FluidKinetic
