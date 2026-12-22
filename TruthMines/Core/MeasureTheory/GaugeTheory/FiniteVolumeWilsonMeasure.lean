module

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import TruthMines.Core.MeasureTheory.GaugeTheory.Lattice4DWilson

/-!
# The finite periodic Wilson Gibbs probability measure

The original finite-volume density and real and complex expectation
comparisons from the plaquette-correlation and infinite-transfer developments.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open _root_.MeasureTheory Filter Set
open scoped ENNReal

/-- Normalized Boltzmann density `exp(-S_W(β, U)) / Z_{N, L}(β)` in `ℝ≥0∞`. -/
noncomputable def wilsonDensityENN (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (β : ℝ) (U : GaugeConfig N L) : ℝ≥0∞ :=
  ENNReal.ofReal (boltzmannWeight β U / partitionFunction N L β)

/-- Normalized finite-torus 4D `SU(N)` Wilson Gibbs probability measure on `GaugeConfig N L`. -/
noncomputable def wilsonMeasure (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (β : ℝ) : Measure (GaugeConfig N L) :=
  (configHaar N L).withDensity (wilsonDensityENN N L β)

private theorem integral_wilsonMeasure_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} {L : Fin 4 → ℕ} [∀ i, NeZero (L i)]
    (β : ℝ) (F : GaugeConfig N L → E) :
    (∫ U, F U ∂(wilsonMeasure N L β)) =
      (partitionFunction N L β)⁻¹ •
        (∫ U, boltzmannWeight β U • F U ∂(configHaar N L)) := by
  unfold wilsonMeasure wilsonDensityENN
  have hZ := partitionFunction_pos N L β
  have hd : Continuous (fun U : GaugeConfig N L =>
      boltzmannWeight β U / partitionFunction N L β) :=
    (continuous_boltzmannWeight β).div_const _
  have hn (U : GaugeConfig N L) : 0 ≤ boltzmannWeight β U / partitionFunction N L β :=
    div_nonneg (boltzmannWeight_pos β U).le hZ.le
  have he : AEMeasurable (fun U : GaugeConfig N L =>
      ENNReal.ofReal (boltzmannWeight β U / partitionFunction N L β)) (configHaar N L) :=
    (ENNReal.continuous_ofReal.comp hd).aemeasurable
  have hlt : ∀ᵐ U ∂(configHaar N L),
      ENNReal.ofReal (boltzmannWeight β U / partitionFunction N L β) < ∞ :=
    Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
  rw [integral_withDensity_eq_integral_toReal_smul₀ he hlt]
  simp_rw [ENNReal.toReal_ofReal (hn _)]
  calc
    _ = ∫ U : GaugeConfig N L, (partitionFunction N L β)⁻¹ •
        (boltzmannWeight β U • F U) ∂(configHaar N L) := by
      refine integral_congr_ae (Eventually.of_forall fun U => ?_)
      change (boltzmannWeight β U / partitionFunction N L β) • F U =
        (partitionFunction N L β)⁻¹ • (boltzmannWeight β U • F U)
      rw [smul_smul, div_eq_inv_mul]
    _ = _ := integral_smul _ _

theorem integral_wilsonMeasure {N : ℕ} {L : Fin 4 → ℕ} [∀ i, NeZero (L i)]
    (β : ℝ) (F : GaugeConfig N L → ℝ) :
    ∫ U, F U ∂(wilsonMeasure N L β) = wilsonExpectation N L β F := by
  simpa only [wilsonExpectation, smul_eq_mul, div_eq_inv_mul, mul_comm] using
    (integral_wilsonMeasure_smul β F)

/-- Complex counterpart of the real finite-volume Wilson integral formula. -/
theorem integral_wilsonMeasure_complex {N : ℕ} {L : Fin 4 → ℕ} [∀ i, NeZero (L i)]
    (β : ℝ) (F : GaugeConfig N L → ℂ) :
    ∫ U, F U ∂(wilsonMeasure N L β) = wilsonExpectationC N L β F := by
  simpa only [wilsonExpectationC, Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul] using
    (integral_wilsonMeasure_smul β F)

instance instIsProbabilityMeasureWilsonMeasure (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (β : ℝ) : IsProbabilityMeasure (wilsonMeasure N L β) := by
  constructor
  have h1 := integral_wilsonMeasure (N := N) (L := L) β (fun _ => (1 : ℝ))
  simp only [integral_const, Measure.real, smul_eq_mul, mul_one, wilsonExpectation, one_mul] at h1
  have hZ : partitionFunction N L β ≠ 0 := ne_of_gt (partitionFunction_pos N L β)
  rw [show (∫ U : GaugeConfig N L, boltzmannWeight β U ∂configHaar N L) =
      partitionFunction N L β from rfl, div_self hZ] at h1
  exact (ENNReal.toReal_eq_one_iff ((wilsonMeasure N L β) Set.univ)).mp h1

end TruthMines.Core.MeasureTheory.GaugeTheory
