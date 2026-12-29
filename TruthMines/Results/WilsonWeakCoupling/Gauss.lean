module

public import TruthMines.Results.WilsonWeakCoupling.Bare

/-!
# Removal of the Gauss average on physical input
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.WilsonWeakCoupling

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory SU2WilsonBessel
open WilsonTransfer WilsonThermal
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open scoped ENNReal InnerProductSpace

variable {L : ℕ} [NeZero L]

abbrev State (L : ℕ) [NeZero L] := ↥(gaugeFixed (N := 2) (S := cube L))
abbrev Gauge (L : ℕ) [NeZero L] := SliceGaugeGroup (S := cube L) (N := 2)

private theorem bare_gauge (s : ℝ) (U V : Slice L) (g : Gauge L) :
    (bare L s).K (sliceGauge g U) (sliceGauge g V) = (bare L s).K U V := by
  have hs (W : Slice L) : spatialActionOnSlice (s^2) (sliceLift (sliceGauge g W)) =
      spatialActionOnSlice (s^2) (sliceLift W) := by
    have hh (e : Link4D (sliceLengths (cube L))) (he : e.2 ≠ 0) :
        sliceLift (sliceGauge g W) e = gaugeTransform g (sliceLift W) e := by
      simp only [sliceLift, dite_eq_left he]
      rfl
    rw [spatialActionOnSlice_congr (s^2) _ _ hh]
    simp only [spatialActionOnSlice, trace_plaquetteHolonomy_gaugeTransform]
  have hm : moving (sliceGauge g U) (sliceGauge g V) = moving U V := by
    apply mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)
    rw [moving_sq, moving_sq]
    simp only [sliceGauge_apply, chord_right, chord_left]
  rw [bare_eq, bare_eq, hm, hs, hs]

/-- Continuous representative before the Gauss average. -/
def output (s : ℝ) (f : State L) : C(Slice L, ℂ) :=
  wilsonTransferContinuous (s^2) (sliceWeight (s^2)) f.1

theorem output_eq (s : ℝ) (f : State L) (U : Slice L) :
    output s f U = ∫ V, ((bare L s).K U V : ℂ) * f.1 V ∂(law L) :=
  spatialWilson_transfer_integral (sq_nonneg s) f.1 U

private theorem output_invariant (s : ℝ) (f : State L) (U : Slice L) (g : Gauge L) :
    output s f (sliceGauge g U) = output s f U := by
  have hc : Continuous (sliceGauge g) :=
    continuous_sliceGauge_pair.comp (continuous_const.prodMk continuous_id)
  have hi : Function.Injective (sliceGauge g) := by
    intro V W h
    funext e
    have he := congrFun h e
    rw [sliceGauge_apply, sliceGauge_apply] at he
    exact mul_left_cancel (mul_right_cancel he)
  have hp := measurePreserving_sliceGauge g
  have hf := gaugePullLp_apply_ae g f.1
  rw [mem_gaugeFixed.mp f.2 g] at hf
  rw [output_eq, output_eq, ← hp.integral_comp
    (hc.isClosedEmbedding hi).measurableEmbedding
    (fun V => ((bare L s).K (sliceGauge g U) V : ℂ) * f.1 V)]
  apply integral_congr_ae
  filter_upwards [hf] with V hv
  change f.1 V = f.1 (sliceGauge g V) at hv
  rw [bare_gauge, ← hv]

theorem physical_output (s : ℝ) (f : State L) :
    ((spatialPhysicalWilsonTransfer (s^2) f).1 : Slice L → ℂ) =ᵐ[law L] ⇑(output s f) := by
  have hg : gaussContinuous (output s f) = output s f := by
    ext U
    simp only [gaussContinuous_apply, output_invariant, integral_const, probReal_univ, one_smul]
  rw [coe_spatialPhysicalWilsonTransfer]
  change ((sliceToLp (gaussContinuous (output s f))) : Slice L → ℂ) =ᵐ[law L] _
  rw [hg]
  exact ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (law L) (𝕜 := ℂ) (output s f)

end TruthMines.WilsonWeakCoupling
