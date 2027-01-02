/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeStripTrace
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Tactic

/-! # Constant limits of the actual mean-subtracted traces

A limit in measure of fields differing negligibly from spatial constants
is itself almost everywhere constant. This uses the native subsequence
theorem for convergence in measure. The boundary normalization and the
independent estimates establishing convergence in measure are kept as
separate, explicit hypotheses.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter
open scoped ContDiff Topology ENNReal
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular

namespace TruthMines.Results.KerrDeSitterUniqueness.NativeStrip

/-- If a sequence converges in measure and its deviations from arbitrary
real constants converge to zero in measure, its limit is a.e. constant. -/
theorem ae_constant_of_measure_limit {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] (hμ : μ ≠ 0)
    (f : ℕ → α → ℝ) (c : ℕ → ℝ) (v : α → ℝ)
    (hf : TendstoInMeasure μ f atTop v)
    (hc : TendstoInMeasure μ (fun n x => f n x-c n) atTop (fun _ => 0)) :
    ∃ C : ℝ, v =ᵐ[μ] (fun _ => C) := by
  obtain ⟨s,hs,hf'⟩ := hf.exists_seq_tendsto_ae
  obtain ⟨t,ht,hc'⟩ := (hc.comp hs.tendsto_atTop).exists_seq_tendsto_ae
  have good : ∀ᵐ x ∂μ, Tendsto (fun n => c (s (t n))) atTop (𝓝 (v x)) := by
    filter_upwards [hf', hc'] with x hx hy
    have H := (hx.comp ht.tendsto_atTop).sub hy
    simpa [Function.comp_def, sub_sub_cancel] using H
  let : (ae μ).NeBot := ae_neBot.mpr hμ
  obtain ⟨x,hx⟩ := good.exists
  exact ⟨v x,good.mono fun _ hy => tendsto_nhds_unique hy hx⟩

/-- Vanishing integrable absolute moments imply actual convergence in
measure on the restricted interval. -/
theorem tendstoInMeasure_of_traceL1 (f : ℕ → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ n, Continuous (f n))
    (h : Tendsto (fun n => ∫ x in Icc a b, |f n x|) atTop (𝓝 0)) :
    TendstoInMeasure (volume.restrict (Icc a b)) f atTop (fun _ => 0) := by
  let μ : Measure ℝ := volume.restrict (Icc a b)
  have hi (n : ℕ) : Integrable (f n) μ :=
    (hf n).continuousOn.integrableOn_compact isCompact_Icc
  apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
  have E (n : ℕ) : eLpNorm (f n - fun _ => 0) 1 μ =
      ENNReal.ofReal (∫ x in Icc a b, |f n x|) := by
    have Z : (f n - fun _ => 0) = f n := by ext x; simp
    rw [Z, eLpNorm_one_eq_lintegral_enorm (hi n).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm (hi n)]
    simp [μ, Real.norm_eq_abs]
  change Tendsto (fun n => eLpNorm (f n - fun _ => 0) 1 μ) atTop (𝓝 0)
  simp_rw [E]
  simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp h

/-- A limit in measure of the actual horizontal traces has a constant
value almost everywhere if the bulk quadratic coordinate gradients vanish. -/
theorem trace_limit_constant_of_sq (u : ℕ → OrbitPlane → ℝ)
    (hu : ∀ n, ContDiff ℝ ∞ (u n)) {a b ell edge : ℝ}
    (hab : a < b) (hell : 0 < ell) (he : edge ∈ Icc 0 ell)
    (hX : Tendsto (fun n => ∫ p in rect a b ell, (orbD 0 (u n) p)^2) atTop (𝓝 0))
    (hY : Tendsto (fun n => ∫ p in rect a b ell, (orbD 1 (u n) p)^2) atTop (𝓝 0))
    (v : ℝ → ℝ) (hv : TendstoInMeasure (volume.restrict (Icc a b))
      (fun n x => u n (x,edge)) atTop v) :
    ∃ C : ℝ, v =ᵐ[volume.restrict (Icc a b)] (fun _ => C) := by
  have hμ : volume.restrict (Icc a b) ≠ (0 : Measure ℝ) := by
    intro H
    have J := congrArg (fun m : Measure ℝ => m.real univ) H
    rw [measureReal_def, Measure.restrict_apply_univ, ← measureReal_def,
      Real.volume_real_Icc_of_le hab.le] at J
    simp at J
    linarith
  have hfi (n : ℕ) : Continuous (fun x => u n (x,edge)-mean a b ell (u n)) :=
    ((hu n).continuous.comp (continuous_id.prodMk continuous_const)).sub continuous_const
  apply ae_constant_of_measure_limit hμ (fun n x => u n (x,edge))
    (fun n => mean a b ell (u n)) v hv
  exact tendstoInMeasure_of_traceL1 _ a b hfi
    (trace_mean_tendsto_zero_of_sq u hu hab hell he hX hY)

end TruthMines.Results.KerrDeSitterUniqueness.NativeStrip
