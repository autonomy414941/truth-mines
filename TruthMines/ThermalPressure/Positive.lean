module

public import TruthMines.ThermalPressure.Regular

/-!
# Positive columns for every time separation
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory WilsonTransfer SU2WilsonBessel WilsonWeakCoupling CompactHarmonic WilsonThermal
open scoped ENNReal InnerProductSpace ComplexConjugate

variable {L : ℕ} [NeZero L]

theorem regular_of_rep {β : ℝ} {v : State L} {F : C(Slice L, ℂ)}
    (ha : ⇑v.1 =ᵐ[law L] ⇑F) (f : Slice L → ℝ) (hf : ∀ U, F U = (↑(f U) : ℂ))
    (hp : ∀ U, 0 ≤ f U) (hr : ∀ e x U, f (move e x U) ≤
      Real.exp (rate β * chord x 1) * f U) :
    ∃ g, Regular β v g := by
  have hc : Continuous f := by
    have ht := Complex.continuous_re.comp F.continuous
    simpa only [Function.comp_def, hf, Complex.ofReal_re] using ht
  exact ⟨⟨f,hc⟩, ha.trans (Filter.Eventually.of_forall hf), hp, hr⟩

theorem bare_row_cont (β : ℝ) (U : Slice L) : Continuous (bareKernel β U) := by
  have hc : Continuous (fun V => (bareKernel β U V : ℂ)) := (bareRows L β U).continuous
  simpa only [Function.comp_def, Complex.ofReal_re] using Complex.continuous_re.comp hc

theorem regular_rows {β : ℝ} (hβ : 0 ≤ β) (U : Slice L) :
    ∃ f, Regular β (rows L β U) f := by
  let μ := vertexHaar (cube L) 2
  let k (V : Slice L) (g : Gauge L) := bareKernel β U (sliceGauge g V)
  have hc (V : Slice L) : Continuous (k V) :=
    (bare_row_cont β U).comp (continuous_sliceGauge_pair.comp (continuous_id.prodMk continuous_const))
  refine regular_of_rep (F := gaussContinuous (bareRows L β U)) ?_
    (fun V => ∫ g, k V g ∂μ) ?_ ?_ ?_
  · rw [rows_lp]
    exact ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (law L) (𝕜 := ℂ) _
  · intro V
    rw [gaussContinuous_apply, ← integral_complex_ofReal]
    rfl
  · exact fun V => integral_nonneg fun g => (bare_positive _ _ _).le
  intro e x V
  rw [← integral_const_mul]
  refine integral_mono (compact_int (hc _)) (compact_int (continuous_const.mul (hc _))) fun g => ?_
  dsimp only [k]
  rw [move_gauge]
  simpa only [chord_conjugate] using bare_move_right hβ e
    (g (sliceGraphTarget e) * x * (g (sliceGraphTarget e))⁻¹) U (sliceGauge g V)

theorem output_rep {β : ℝ} {v : State L} {f : Slice L → ℝ}
    (ha : ⇑v.1 =ᵐ[law L] fun U => (f U : ℂ)) (U : Slice L) :
    output (Real.sqrt β) v U =
      (↑(∫ V, bareKernel β U V * f V ∂law L) : ℂ) := by
  rw [output_eq, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [ha] with V hv
  change v.1 V = _ at hv
  rw [hv, Complex.ofReal_mul]
  rfl

theorem Regular.step {β : ℝ} (hβ : 0 ≤ β) {v : State L} {f : C(Slice L, ℝ)}
    (hv : Regular β v f) : ∃ g, Regular β ((transfer 2 (cube L) hβ).op v) g := by
  have hc (U : Slice L) : Continuous (fun V => bareKernel β U V * f V) :=
    (bare_row_cont β U).mul f.continuous
  refine regular_of_rep (transfer_ae hβ _) _ (output_rep hv.ae) ?_ ?_
  · exact fun U => integral_nonneg (fun V => mul_nonneg (bare_positive _ _ _).le (hv.pos V))
  intro e x U
  rw [← integral_const_mul]
  refine integral_mono (compact_int (hc _)) (compact_int (continuous_const.mul (hc _))) fun V => ?_
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (bare_move hβ e x U V) (hv.pos V)

theorem regular_pow {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) (U : Slice L) :
    ∃ g, Regular β (((transfer 2 (cube L) hβ).op^n) (rows L β U)) g := by
  induction n with
  | zero => rw [pow_zero]; exact regular_rows hβ U
  | succ n ih =>
    obtain ⟨_, hg⟩ := ih
    rw [pow_succ', mul_apply_eq_comp]
    exact hg.step hβ

end TruthMines.ThermalPressure
