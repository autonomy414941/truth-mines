module

public import TruthMines.Core.Analysis.FluidKinetic.CollisionOperator
public import TruthMines.Core.Analysis.FluidKinetic.VelocityAveraging

/-!
# Regularity of velocity averages for kinetic equations
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Module Set Filter TemperedDistribution
open scoped RealInnerProductSpace SchwartzMap ENNReal NNReal

namespace TruthMines.Core.Analysis.FluidKinetic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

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

/-- **Averaging lemma for `v · ∇ₓ f = g`.** -/
theorem memSobolev_half_velocityAverage_stationary {f g : E × E → ℂ} (hf : MemLp f 2)
    (hg : MemLp g 2) (h : IsWeakTransport volume id f g) {ψ : E → ℂ}
    (hψ : AEStronglyMeasurable ψ volume) {M R : ℝ≥0} (hM : ∀ v, ‖ψ v‖ ≤ M)
    (hR : ∀ v, (R : ℝ) < ‖v‖ → ψ v = 0) :
    ∃ hρ : MemLp (velocityAverage volume f ψ) 2 volume,
      MemSobolev (1 / 2) 2 (hρ.toLp _ : 𝓢'(E, ℂ)) :=
  ⟨_, memSobolev_velocityAverage continuous_id hf hg h (memLp_two_of_bounded_of_support hψ hM hR)
    (isNondegenerate_id hM hR) one_pos one_lt_two⟩

/-- **Averaging lemma for `∂ₜ f + v · ∇ₓ f = g`.** -/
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

/-- **Averaging for the Boltzmann equation.** -/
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
