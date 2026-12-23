module

public import TruthMines.ThermalPressure.Layer

/-!
# Identification of the kinetic product with the Wilson transfer
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory WilsonTransfer SU2WilsonBessel WilsonWeakCoupling CompactHarmonic WilsonThermal
open scoped ENNReal InnerProductSpace ComplexConjugate

variable {L : ℕ} [NeZero L]

/-- Kinetic density on a whole spatial slice. -/
def stepDensity (L : ℕ) [NeZero L] (β : ℝ) : C(Slice L, ℂ) :=
  ⟨density Finset.univ (stepK β), density_continuous _ _⟩

theorem stepDensity_eq (β : ℝ) (U V : Slice L) :
    stepDensity L β (U⁻¹*V) = (Real.exp (-β * wilsonKernelEnergy U V) : ℂ) := by
  change (∏ e, stepK β ((U e)⁻¹ * V e)) = _
  simp only [← kinetic_right, ← Complex.ofReal_prod, ← Real.exp_sum, ← Finset.mul_sum,
    wilsonKernelEnergy, halfTrace, Nat.cast_ofNat]

private theorem full_translate (q : C(Slice L, ℂ)) (F : C(Slice L, ℂ)) :
    rightConvolution (law L) q (sliceToLp F) =
      sliceToLp (∫ U, q U • rightTranslate U F ∂law L) := by
  have hc : Continuous (fun U => rightTranslate U F) := by
    let t : C(Slice L × Slice L, ℂ) :=
      ⟨fun p => F (p.2*p.1), F.continuous.comp (continuous_snd.mul continuous_fst)⟩
    exact t.curry.continuous
  have hi : Integrable (fun U => q U • rightTranslate U F) (law L) :=
    compact_int (q.continuous.smul hc)
  rw [rightConvolution_apply, ← sliceToLp.integral_comp_comm hi]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  dsimp only
  rw [map_smul]
  rfl

private theorem kinetic_on {β : ℝ} (hβ : 0 ≤ β) (F : C(Slice L, ℂ)) :
    rightConvolution (law L) (stepDensity L β) (sliceToLp F) =
      wilsonTransferL2 β 1 (sliceToLp F) := by
  rw [full_translate]
  have hc : Continuous (fun U => rightTranslate U F) := by
    let t : C(Slice L × Slice L, ℂ) :=
      ⟨fun p => F (p.2*p.1), F.continuous.comp (continuous_snd.mul continuous_fst)⟩
    exact t.curry.continuous
  unfold wilsonTransferL2
  rw [ContinuousLinearMap.comp_apply]
  apply congrArg sliceToLp
  ext U : 1
  have hi : Integrable (fun U => (stepDensity L β) U • rightTranslate U F) (law L) :=
    compact_int ((stepDensity L β).continuous.smul hc)
  rw [ContinuousMap.integral_apply hi,
    wilsonTransferContinuous_eq_integral hβ]
  have he : (∫ V, (Real.exp (-β * wilsonKernelEnergy U V) : ℂ) *
      ((1 : C(Slice L, ℂ)) U * star ((1 : C(Slice L, ℂ)) V) * (sliceToLp F) V) ∂law L) =
      ∫ V, stepDensity L β (U⁻¹ * V) * F V ∂law L := by
    refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (law L) (𝕜 := ℂ) F] with V hv
    simp only [stepDensity_eq, ContinuousMap.one_apply, star_one, one_mul]
    change sliceToLp F V = _ at hv
    rw [hv]
  refine Eq.trans ?_ he.symm
  conv_rhs => rw [← integral_mul_left_eq_self (fun V => stepDensity L β (U⁻¹*V) * F V) U]
  simp only [ContinuousMap.smul_apply, smul_eq_mul, inv_mul_cancel_left]
  rfl

theorem kinetic_all {β : ℝ} (hβ : 0 ≤ β) (v : All L) :
    rightConvolution (law L) (stepDensity L β) v = wilsonTransferL2 β 1 v :=
  on_dense (rightConvolution (law L) (stepDensity L β)).continuous
    (wilsonTransferL2 β 1).continuous (kinetic_on hβ) v

theorem kinetic_layer {β : ℝ} (hβ : 0 ≤ β) (v : State L) :
    (layer Finset.univ (stepK_central β) v).1 = wilsonTransferL2 β 1 v.1 := by
  rw [layer_univ]
  exact kinetic_all hβ v.1

end TruthMines.ThermalPressure
