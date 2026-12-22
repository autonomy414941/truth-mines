module

public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-!
# The integrated right regular representation of a compact group

Translations are integrated **at each Haar-`L²` vector**. Strong
continuity suffices; norm continuity of the representation as an
operator-valued function is neither required nor asserted.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory
open scoped Topology ENNReal InnerProductSpace

namespace TruthMines.Core.MeasureTheory.GaugeTheory.CompactHarmonic

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
variable (μ : Measure G) [Measure.IsMulRightInvariant μ]

abbrev HaarL2 := Lp ℂ 2 μ

def rightRegular (g : G) : HaarL2 μ →ₗᵢ[ℂ] HaarL2 μ :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x => x * g) (measurePreserving_mul_right μ g)

variable [CompactSpace G] [IsProbabilityMeasure μ]

abbrev haarToL2 : C(G, ℂ) →L[ℂ] HaarL2 μ :=
  ContinuousMap.toLp 2 μ ℂ

def rightTranslate (g : G) (F : C(G, ℂ)) : C(G, ℂ) :=
  F.comp ⟨fun x => x * g, continuous_id.mul continuous_const⟩

theorem rightRegular_haarToL2 (g : G) (F : C(G, ℂ)) :
    rightRegular μ g (haarToL2 μ F) = haarToL2 μ (rightTranslate g F) := by
  rfl

variable [μ.WeaklyRegular]

theorem continuous_rightRegular (v : HaarL2 μ) :
    Continuous (fun g : G => rightRegular μ g v) := by
  let inst : μ.InnerRegularCompactLTTop := ⟨fun _ hs r hr => by
    obtain ⟨F, hFs, hF, hrF⟩ := Measure.WeaklyRegular.innerRegular_measurable
      (μ := μ) hs r hr
    exact ⟨F, hFs, hF.isCompact, hrF⟩⟩
  let R : C(G, C(G, G)) :=
    ContinuousMap.curry ⟨fun p : G × G => p.2 * p.1, continuous_snd.mul continuous_fst⟩
  have hPres (g : G) : MeasurePreserving (R g) μ μ := measurePreserving_mul_right μ g
  exact (continuous_const (y := v)).compMeasurePreservingLp R.continuous hPres (by norm_num)

private theorem integrable_weightedRight (f : C(G, ℂ)) (v : HaarL2 μ) :
    Integrable (fun g => f g • rightRegular μ g v) μ :=
  (f.continuous.smul (continuous_rightRegular μ v)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem norm_rightIntegral_le (f : C(G, ℂ)) (v : HaarL2 μ) :
    ‖∫ g, f g • rightRegular μ g v ∂μ‖ ≤ ‖f‖ * ‖v‖ := by
  refine (norm_integral_le_integral_norm _).trans ?_
  have hi := (integrable_weightedRight μ f v).norm
  calc
    (∫ g, ‖f g • rightRegular μ g v‖ ∂μ) ≤ ∫ _ : G, ‖f‖ * ‖v‖ ∂μ :=
      integral_mono hi (integrable_const _) (fun g => by
        rw [norm_smul, (rightRegular μ g).norm_map]
        exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm g) (norm_nonneg v))
    _ = ‖f‖ * ‖v‖ := by simp

/-- The right regular representation integrated against a continuous function. -/
def rightConvolution (f : C(G, ℂ)) : HaarL2 μ →L[ℂ] HaarL2 μ :=
  LinearMap.mkContinuous
    { toFun := fun v => ∫ g, f g • rightRegular μ g v ∂μ
      map_add' := fun v w => by
        simp only [map_add, smul_add]
        exact integral_add (integrable_weightedRight μ f v) (integrable_weightedRight μ f w)
      map_smul' := fun c v => by
        simp only [map_smul, RingHom.id_apply]
        simp_rw [smul_comm (f _) c, integral_smul] }
    ‖f‖ (norm_rightIntegral_le μ f)

theorem rightConvolution_apply (f : C(G, ℂ)) (v : HaarL2 μ) :
    rightConvolution μ f v = ∫ g, f g • rightRegular μ g v ∂μ :=
  rfl

theorem norm_rightConvolution_le (f : C(G, ℂ)) : ‖rightConvolution μ f‖ ≤ ‖f‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) (fun v => by
    rw [rightConvolution_apply]
    exact norm_rightIntegral_le μ f v)

def rightConvolutionₗ : C(G, ℂ) →ₗ[ℂ] (HaarL2 μ →L[ℂ] HaarL2 μ) where
  toFun := rightConvolution μ
  map_add' f h := by
    apply ContinuousLinearMap.ext
    intro v
    change rightConvolution μ (f + h) v = rightConvolution μ f v + rightConvolution μ h v
    simp only [rightConvolution_apply, ContinuousMap.add_apply, add_smul]
    exact integral_add (integrable_weightedRight μ f v) (integrable_weightedRight μ h v)
  map_smul' c f := by
    apply ContinuousLinearMap.ext
    intro v
    change rightConvolution μ (c • f) v = c • rightConvolution μ f v
    simp only [rightConvolution_apply, ContinuousMap.smul_apply, smul_eq_mul, mul_smul, integral_smul]

@[simp] theorem rightConvolutionₗ_apply (f : C(G, ℂ)) :
    rightConvolutionₗ μ f = rightConvolution μ f :=
  rfl

end TruthMines.Core.MeasureTheory.GaugeTheory.CompactHarmonic
