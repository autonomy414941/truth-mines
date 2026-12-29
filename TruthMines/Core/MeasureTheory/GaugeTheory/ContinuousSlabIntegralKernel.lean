module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import TruthMines.Core.MeasureTheory.GaugeTheory.FiniteKernelTrace

@[expose] public section

set_option autoImplicit false

open MeasureTheory InnerProductSpace
open scoped ENNReal InnerProductSpace

namespace TruthMines.Core.MeasureTheory.GaugeTheory.ContinuousSlabIntegralKernel

noncomputable section

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]

private def kernelSection (x : X) : C(X × X, ℂ) →L[ℂ] C(X, ℂ) :=
  ContinuousMap.compCLM ℂ ℂ ⟨fun y => (x, y), continuous_const.prodMk continuous_id⟩

omit [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] in
private theorem continuous_kernelSection (K : C(X × X, ℂ)) :
    Continuous (fun x => kernelSection x K) :=
  ContinuousMap.continuous_of_continuous_uncurry (fun x => kernelSection x K) K.continuous

omit [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] in
private theorem norm_kernelSection_le (K : C(X × X, ℂ)) (x : X) :
    ‖kernelSection x K‖ ≤ ‖K‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun y => K.norm_coe_le_norm (x, y)

private abbrev pairing2 :
    Lp ℂ (2 : ℝ≥0∞) μ →L[ℂ] Lp ℂ (2 : ℝ≥0∞) μ →L[ℂ] ℂ :=
  (ContinuousLinearMap.mul ℂ ℂ).lpPairing μ 2 2

private abbrev toLp2 : C(X, ℂ) →L[ℂ] Lp ℂ (2 : ℝ≥0∞) μ :=
  ContinuousMap.toLp 2 μ ℂ

private def kernelBilin :
    C(X × X, ℂ) →ₗ[ℂ] Lp ℂ (2 : ℝ≥0∞) μ →ₗ[ℂ] C(X, ℂ) where
  toFun K :=
    { toFun := fun f =>
        ⟨fun x => pairing2 μ (toLp2 μ (kernelSection x K)) f,
          ((pairing2 μ).flip f).continuous.comp
            ((toLp2 μ).continuous.comp (continuous_kernelSection K))⟩
      map_add' f g := ContinuousMap.ext fun x => (pairing2 μ (toLp2 μ (kernelSection x K))).map_add f g
      map_smul' c f := ContinuousMap.ext fun x => (pairing2 μ (toLp2 μ (kernelSection x K))).map_smul c f }
  map_add' K L := by
    apply LinearMap.ext
    intro f
    apply ContinuousMap.ext
    intro x
    change pairing2 μ (toLp2 μ (kernelSection x (K + L))) f =
      pairing2 μ (toLp2 μ (kernelSection x K)) f + pairing2 μ (toLp2 μ (kernelSection x L)) f
    simp only [map_add, add_apply]
  map_smul' c K := by
    apply LinearMap.ext
    intro f
    apply ContinuousMap.ext
    intro x
    change pairing2 μ (toLp2 μ (kernelSection x (c • K))) f =
      c • pairing2 μ (toLp2 μ (kernelSection x K)) f
    simp only [map_smul, smul_apply]

omit [SecondCountableTopology X] in
private theorem norm_kernelBilin (K : C(X × X, ℂ)) (f : Lp ℂ (2 : ℝ≥0∞) μ) :
    ‖kernelBilin μ K f‖ ≤ (‖pairing2 μ‖ * ‖toLp2 μ‖) * ‖K‖ * ‖f‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro x
  change ‖pairing2 μ (toLp2 μ (kernelSection x K)) f‖ ≤ _
  have h1 : ‖toLp2 μ (kernelSection x K)‖ ≤ ‖toLp2 μ‖ * ‖K‖ :=
    ((toLp2 μ).le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_kernelSection_le K x) (norm_nonneg _))
  calc
    _ ≤ ‖pairing2 μ‖ * ‖toLp2 μ (kernelSection x K)‖ * ‖f‖ :=
      (pairing2 μ).le_opNorm₂ _ _
    _ ≤ ‖pairing2 μ‖ * (‖toLp2 μ‖ * ‖K‖) * ‖f‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (norm_nonneg (pairing2 μ))) (norm_nonneg _)
    _ = _ := by ring

/-- A continuous kernel defines a continuous representative on Haar-L²
inputs, with bounded operator dependence on the sup-norm kernel. -/
@[no_expose] def kernelToContinuous :
    C(X × X, ℂ) →L[ℂ] Lp ℂ (2 : ℝ≥0∞) μ →L[ℂ] C(X, ℂ) :=
  LinearMap.mkContinuous₂ (kernelBilin μ) (‖pairing2 μ‖ * ‖toLp2 μ‖) (norm_kernelBilin μ)

omit [SecondCountableTopology X] in
theorem kernelToContinuous_apply (K : C(X × X, ℂ)) (f : Lp ℂ (2 : ℝ≥0∞) μ) (x : X) :
    kernelToContinuous μ K f x = ∫ y, K (x, y) * f y ∂μ := by
  change pairing2 μ (toLp2 μ (kernelSection x K)) f = _
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) μ (𝕜 := ℂ) (kernelSection x K)] with y hy
  change (toLp2 μ (kernelSection x K) : X → ℂ) y = kernelSection x K y at hy
  change ((toLp2 μ (kernelSection x K) : X → ℂ) y) * f y = K (x, y) * f y
  rw [hy]
  rfl

/-- The Hilbert operator belonging to an arbitrary continuous kernel. -/
def kernelToL2 :
    C(X × X, ℂ) →L[ℂ] Lp ℂ (2 : ℝ≥0∞) μ →L[ℂ] Lp ℂ (2 : ℝ≥0∞) μ :=
  (ContinuousLinearMap.compL ℂ (Lp ℂ (2 : ℝ≥0∞) μ) C(X, ℂ)
    (Lp ℂ (2 : ℝ≥0∞) μ) (ContinuousMap.toLp 2 μ ℂ)).comp (kernelToContinuous μ)

omit [SecondCountableTopology X] in
/-- A separated kernel already acts by a single inner product before
passing its continuous representative to the Hilbert space. -/
theorem kernelToContinuous_pairedKernel (φ ψ : C(X, ℂ)) :
    kernelToContinuous μ (FiniteKernelTrace.pairedOuterKernel φ ψ) =
      (innerSL ℂ (ContinuousMap.toLp 2 μ ℂ ψ)).smulRight φ := by
  apply ContinuousLinearMap.ext
  intro f
  change kernelToContinuous μ _ f = ⟪toLp2 μ ψ, f⟫_ℂ • φ
  have hInner : ⟪toLp2 μ ψ, f⟫_ℂ = ∫ y, star (ψ y) * f y ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) μ (𝕜 := ℂ) ψ] with y hy
    change (toLp2 μ ψ : X → ℂ) y = ψ y at hy
    rw [hy, RCLike.inner_apply]
    exact mul_comm _ _
  apply ContinuousMap.ext
  intro x
  rw [kernelToContinuous_apply, ContinuousMap.smul_apply, smul_eq_mul, hInner,
    mul_comm (∫ y, star (ψ y) * f y ∂μ) (φ x), ← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y => by
    simp only [FiniteKernelTrace.pairedOuterKernel, ContinuousMap.coe_mk, mul_assoc]

omit [SecondCountableTopology X] in
theorem kernelToL2_pairedKernel (φ ψ : C(X, ℂ)) :
    kernelToL2 μ (FiniteKernelTrace.pairedOuterKernel φ ψ) =
      rankOne ℂ (ContinuousMap.toLp 2 μ ℂ φ) (ContinuousMap.toLp 2 μ ℂ ψ) := by
  apply ContinuousLinearMap.ext
  intro f
  change toLp2 μ (kernelToContinuous μ (FiniteKernelTrace.pairedOuterKernel φ ψ) f) = _
  rw [kernelToContinuous_pairedKernel, ContinuousLinearMap.smulRight_apply, map_smul]
  rfl


end
end TruthMines.Core.MeasureTheory.GaugeTheory.ContinuousSlabIntegralKernel
