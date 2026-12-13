module

public import TruthMines.PlanarSlicing.Luxemburg
public import TruthMines.PlanarSlicing.ChargeComparison

/-!
# Sharp inverse exponent for every projected order above one

Use a common scale for all directions, chosen from the average q-th
power cost. The logarithmic charge is then dominated by the q-th
power charge and a constant times the scale.
-/

@[expose] public section

open Set Metric MeasureTheory Real
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.PlanarSlicing

variable {h q : ℝ}

def powerCharge (hq : 1 < q) : Charge where
  fee d := d^q
  continuous := (continuous_rpow_const (by linarith : 0 ≤ q)).continuousOn
  nonneg d hd := rpow_nonneg hd _
  bound := 2^q
  le d h0 h2 := rpow_le_rpow h0 h2 (by linarith)

def powerFactor (q : ℝ) := 1 + (q-1)⁻¹

lemma powerFactor_pos (hq : 1 < q) : 0 < powerFactor q := by
  have := sub_pos.mpr hq
  unfold powerFactor
  positivity

private lemma unit_log_le_power (hq : 1 < q) {t : ℝ} (ht : 1 ≤ t) :
    t * log (1+t) ≤ powerFactor q * t^q := by
  have h0 := lt_of_lt_of_le zero_lt_one ht
  have hu := sub_pos.mpr hq
  have ht' : 1 ≤ t^(q-1) := one_le_rpow ht hu.le
  have h1 := log_le_sub_one_of_pos (show 0 < t^(q-1) by positivity)
  rw [log_rpow h0] at h1
  have h2 : log t ≤ (q-1)⁻¹ * t^(q-1) := by
    rw [← div_eq_inv_mul, le_div_iff₀ hu]
    linarith only [h1]
  have h3 := log_le_log (by positivity : 0 < 1+t) (show 1+t ≤ 2*t by linarith)
  rw [log_mul (by norm_num) h0.ne'] at h3
  have H : log (1+t) ≤ powerFactor q * t^(q-1) := by
    unfold powerFactor
    linarith only [h2, ht', h3, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  refine (mul_le_mul_of_nonneg_left H h0.le).trans (le_of_eq ?_)
  rw [rpow_sub h0, rpow_one]
  field_simp

lemma log_le_power (hq : 1 < q) (hh : 0 < h) {d : ℝ} (hd : 0 ≤ d) :
    logFee h d ≤ h + powerFactor q * (h/h^q) * d^q := by
  have := powerFactor_pos hq
  rcases le_total d h with hdh|hdh
  · have H := log_le_sub_one_of_pos (show 0 < 1+d/h by positivity)
    have h1 : log (1+d/h) ≤ 1 := by linarith only [H, (div_le_one hh).mpr hdh]
    exact (mul_le_of_le_one_right hd h1).trans (hdh.trans (le_add_of_nonneg_right
      (by positivity)))
  have H := mul_le_mul_of_nonneg_left (unit_log_le_power hq ((one_le_div hh).mpr hdh)) hh.le
  rw [← mul_assoc h, mul_div_cancel₀ _ hh.ne', div_rpow hd hh.le] at H
  refine H.trans (le_add_of_nonneg_of_le hh.le (le_of_eq ?_))
  ring

variable (μ ν : Measure Disk) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- The usual q-sliced distance, with q-th powers averaged over directions. -/
def sw (hq : 1 < q) := (slicedCost μ ν (powerCharge hq))^(q⁻¹)

lemma sw_nonneg (hq : 1 < q) : 0 ≤ sw μ ν hq := rpow_nonneg (slicedCost_nonneg ..) _

lemma sw_pow (hq : 1 < q) : sw μ ν hq ^ q = slicedCost μ ν (powerCharge hq) :=
  rpow_inv_rpow (slicedCost_nonneg ..) (by linarith)

private lemma power_bound (hq : 1 < q) (hh : 0 < h) (hle : sw μ ν hq ≤ h) :
    logTransport μ ν ≤ (1 + powerFactor q) * h := by
  have hp := powerFactor_pos hq
  let t := (1 + powerFactor q) * h
  have ht : 0 < t := by unfold t; positivity
  have hht : h ≤ t := by unfold t; nlinarith
  have H := slicedCost_compare μ ν (c := logCharge ht) (e := powerCharge hq)
    (B := h) (show 0 < powerFactor q * (h/h^q) by positivity) (by
      intro d hd
      refine le_trans ?_ (log_le_power hq hh hd.1)
      have hd' := hd.1
      exact mul_le_mul_of_nonneg_left (log_le_log (by positivity)
        (add_le_add le_rfl (div_le_div_of_nonneg_left hd' hh hht))) hd')
  have he := rpow_le_rpow (sw_nonneg μ ν hq) hle (show 0 ≤ q by linarith)
  rw [sw_pow] at he
  have G := H.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ powerFactor q * (h/h^q))))
  rw [mul_assoc (powerFactor q), div_mul_cancel₀ _ (by positivity)] at G
  exact csInf_le (scales_bdd μ ν) ⟨ht, G.trans (by linarith)⟩

theorem logTransport_le_power (hq : 1 < q) :
    logTransport μ ν ≤ (1 + powerFactor q) * sw μ ν hq := by
  have hc : 0 < 1 + powerFactor q := by have := powerFactor_pos hq; positivity
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hn := sw_nonneg μ ν hq
  have H := power_bound μ ν hq (h := sw μ ν hq + ε/(1 + powerFactor q))
    (by positivity) (le_add_of_nonneg_right (by positivity))
  rwa [mul_add, mul_div_cancel₀ _ hc.ne'] at H

def powerConstant (q : ℝ) := 2 * modularConstant * (1 + powerFactor q)

lemma powerConstant_pos (hq : 1 < q) : 0 < powerConstant q := by
  have := modularConstant_pos
  have := powerFactor_pos hq
  unfold powerConstant
  positivity

/-- At the critical exponent, W₂² ≤ C(q) SW_q for all q > 1. -/
theorem power_endpoint (hq : 1 < q) :
    full μ ν ≤ powerConstant q * sw μ ν hq := by
  rw [powerConstant, mul_assoc]
  exact (logarithmic_endpoint μ ν).trans
    (mul_le_mul_of_nonneg_left (logTransport_le_power μ ν hq)
      (mul_nonneg (by norm_num) modularConstant_pos.le))

end TruthMines.PlanarSlicing
