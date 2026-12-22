module

public import TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic.Axial
public import TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic.FreeScaling

/-!
# The mesoscopic inverse eighth power law

Simultaneous weak coupling and large separation, uniform in the choice
of thermodynamic limit. No interchange of the limits is made. The scale
condition includes all powers below 1/384 of the inverse coupling β.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic

open MeasureTheory Filter
open scoped Topology

open TruthMines.Core.MeasureTheory.GaugeTheory
open scoped Real

/-- The separation diverges while the absolute comparison error remains
small relative to the connected signal. -/
structure Scale (β : ℕ → ℝ) (r : ℕ → ℕ) : Prop where
  weak : Tendsto β atTop atTop
  growing : Tendsto r atTop atTop
  small : Tendsto (fun k => (r k : ℝ) ^ 8 * rate (β k)) atTop (𝓝 0)

variable {N : ℕ} {β : ℕ → ℝ} {r : ℕ → ℕ}

/-- The scale is stable under fixed positive integer dilations. -/
theorem Scale.mul (h : Scale β r) (m : ℕ) (hm : 0 < m) :
    Scale β (fun k => m * r k) := by
  refine ⟨h.weak, h.growing.const_mul_atTop' hm, ?_⟩
  simpa only [Nat.cast_mul, mul_pow, mul_assoc, mul_zero] using
    h.small.const_mul ((m : ℝ) ^ 8)

theorem Scale.fits (h : Scale β r) : ∀ᶠ k in atTop, 4 * r k ≤ tileScale (β k) := by
  filter_upwards [h.weak.eventually (eventually_ge_atTop 1),
    (Real.tendsto_log_atTop.comp h.weak).eventually (eventually_ge_atTop 1),
    h.growing.eventually (eventually_ge_atTop 1),
    h.small.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))]
    with k hb hlog hr he
  have hb' : 0 < β k := by linarith
  have hr' : (1 : ℝ) ≤ r k := by exact_mod_cast hr
  change 1 ≤ Real.log (β k) at hlog
  rw [rate, ← mul_div_assoc, div_lt_iff₀ (by positivity)] at he
  apply Nat.le_floor
  push_cast
  calc
    _ ≤ 4 * ((r k : ℝ) ^ 8 * Real.log (β k)) := by
      gcongr
      exact (le_self_pow₀ hr' (by decide : 8 ≠ 0)).trans
        (le_mul_of_one_le_right (by positivity) hlog)
    _ ≤ β k ^ ((1 : ℝ) / 48) := by linarith only [he]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hb (by norm_num)

/-- Every strict subcritical power of β provides an example. -/
theorem Scale.power (hb : Tendsto β atTop atTop) {c : ℝ}
    (hc : 0 < c) (hc' : c < 1 / 384) :
    Scale β (fun k => ⌊β k ^ c⌋₊) := by
  refine ⟨hb, tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop hc).comp hb), ?_⟩
  have hv := (isLittleO_log_rpow_atTop
    (show 0 < (1 : ℝ) / 48 - c * ↑(8 : ℕ) by push_cast; linarith)).tendsto_div_nhds_zero.comp hb
  have hβ := hb.eventually (eventually_ge_atTop 1)
  refine squeeze_zero' ?_ ?_ hv
  · filter_upwards [hβ] with k hk
    have hl := Real.log_nonneg hk
    have hk' : 0 < β k := by linarith
    unfold rate
    positivity
  filter_upwards [hβ] with k hk
  have hl := Real.log_nonneg hk
  have hk' : 0 < β k := by linarith
  change _ ≤ Real.log (β k) / β k ^ ((1 : ℝ) / 48 - c * ↑(8 : ℕ))
  rw [Real.rpow_sub hk', Real.rpow_mul_natCast hk'.le]
  calc
    _ ≤ (β k ^ c) ^ (8 : ℕ) * rate (β k) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        (Nat.floor_le (by positivity)) _) (by unfold rate; positivity)
    _ = _ := by
      unfold rate
      field_simp

/-- Exact coefficient for the scaled real plaquette energy. -/
def amplitude (N : ℕ) : ℝ := ((N ^ 2 - 1 : ℕ) : ℝ) / (2 * π ^ 4)

theorem amplitude_pos (hN : 2 ≤ N) : 0 < amplitude N := by
  have h : 0 < N ^ 2 - 1 := by
    have : 2 ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left hN 2
    omega
  unfold amplitude
  positivity

theorem wick_limit (N : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 8 * suNFreeMaxwellWickCovariance N n)
      atTop (𝓝 (amplitude N)) := by
  have he : (((N ^ 2 - 1 : ℕ) : ℝ) / 2) * (1 / π ^ 2) ^ 2 = amplitude N := by
    unfold amplitude
    ring
  rw [← he]
  refine ((free_axial_limit.pow 2).const_mul (((N ^ 2 - 1 : ℕ) : ℝ) / 2)).congr fun n => ?_
  unfold suNFreeMaxwellWickCovariance
  ring

/-- Exact connected two-point asymptotics along any admissible sequence. -/
theorem axial_limit (hN : 2 ≤ N) (h : Scale β r)
    {μ : ℕ → ProbabilityMeasure (InfiniteGaugeConfig N)}
    (hμ : ∀ k, PeriodicLimit N (β k) (μ k)) :
    Tendsto (fun k => (r k : ℝ) ^ 8 * plaquetteAxialCorrelator (β k) (μ k) (r k))
      atTop (𝓝 (amplitude N)) := by
  obtain ⟨C, _, he⟩ := wilson_axial hN
  have hh := h.small.const_mul C
  rw [mul_zero] at hh
  have hd : Tendsto (fun k => (r k : ℝ) ^ 8 *
      (plaquetteAxialCorrelator (β k) (μ k) (r k) - suNFreeMaxwellWickCovariance N (r k)))
      atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hh
    filter_upwards [h.weak.eventually he, h.growing.eventually (eventually_ge_atTop 1),
      h.fits] with k hk hr hs
    rw [sub_zero, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (r k : ℝ) ^ 8)]
    rw [mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (hk (hμ k) hr hs) (by positivity)
  have ht := hd.add ((wick_limit N).comp h.growing)
  rw [zero_add] at ht
  refine ht.congr fun k => ?_
  simp only [Function.comp_def, mul_sub, sub_add_cancel]

end TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic
