module

public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.Mesoscopic.Averages
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.Mesoscopic.WindowChoice
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.Mesoscopic.FreeScaling

/-!
# Stability of the free asymptotic under short time averages

For each pair in the two blocks, the ratio of its lag to the
observation time tends to one. Extremal pairs suffice, so no
interchange of limits and growing sums is necessary.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic

open MeasureTheory Filter
open scoped Topology

open scoped Real

variable {N : ℕ} {β : ℕ → ℝ} {r d l : ℕ → ℕ}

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

private theorem nearby_lags (h : Scale β r)
    (hl : ∀ᶠ k in atTop, r k ≤ l k + 2 * width (β k) (r k) ∧
      l k ≤ r k + 2 * width (β k) (r k)) :
    Tendsto l atTop atTop ∧ Tendsto (fun k => (l k : ℝ) / r k) atTop (𝓝 1) := by
  constructor
  · apply tendsto_atTop.2
    intro n
    filter_upwards [hl, h.width_le, h.growing.eventually (eventually_ge_atTop (3 * n))]
      with k hk hw hr
    omega
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hv := h.width_ratio.const_mul 2
  rw [mul_zero] at hv
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hv
  filter_upwards [hl, h.growing.eventually (eventually_gt_atTop 0)] with k hk hr
  have hr' : 0 < (r k : ℝ) := Nat.cast_pos.mpr hr
  have hu : (l k : ℝ) ≤ r k + 2 * (width (β k) (r k) : ℝ) := by exact_mod_cast hk.2
  have hd : (r k : ℝ) ≤ l k + 2 * (width (β k) (r k) : ℝ) := by exact_mod_cast hk.1
  rw [Real.norm_eq_abs, div_sub_one hr'.ne', abs_div, abs_of_pos hr',
    ← mul_div_assoc, div_le_div_iff_of_pos_right hr', abs_le]
  constructor <;> linarith only [hu, hd]

theorem wick_block_limit (N : ℕ) (h : Scale β r)
    (hd : ∀ᶠ k in atTop, r k ≤ d k + 2 * width (β k) (r k) ∧ d k ≤ r k) :
    Tendsto (fun k => (r k : ℝ) ^ 8 * blockMean (suNFreeMaxwellWickCovariance N)
      (d k) (width (β k) (r k))) atTop (𝓝 (amplitude N)) := by
  apply block_tendsto _ (fun k => width_pos (β k) (r k))
  intro i j
  let l := fun k => d k + (i k).val + (j k).val
  have hl : ∀ᶠ k in atTop, r k ≤ l k + 2 * width (β k) (r k) ∧
      l k ≤ r k + 2 * width (β k) (r k) := by
    filter_upwards [hd] with k hk
    have hi := (i k).isLt
    have hj := (j k).isLt
    unfold l
    omega
  obtain ⟨hg, ht⟩ := nearby_lags h hl
  have hi : Tendsto (fun k => (r k : ℝ) / l k) atTop (𝓝 1) := by
    simpa only [inv_one, inv_div] using ht.inv₀ one_ne_zero
  have hv := (hi.pow 8).mul ((wick_limit N).comp hg)
  rw [one_pow, one_mul] at hv
  refine hv.congr' ?_
  filter_upwards [hg.eventually (eventually_gt_atTop 0)] with k hk
  change ((r k : ℝ) / l k) ^ 8 * ((l k : ℝ) ^ 8 * suNFreeMaxwellWickCovariance N (l k)) =
    (r k : ℝ) ^ 8 * suNFreeMaxwellWickCovariance N (l k)
  field_simp

end TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic
