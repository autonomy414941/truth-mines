module

public import TruthMines.Core.MeasureTheory.GaugeTheory.ObservedWindow
public import TruthMines.Core.MeasureTheory.GaugeTheory.ThermalExcitation
import Mathlib.Tactic

/-!
# A relative doublet obstruction at any aspect scale

When every positive eigenvalue has a competitive second eigenvalue,
the two-mode price gives a lower bound on the full inverse purity.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.Observed

open TruthMines.Core.OperatorTheory.OsterwalderSchrader ThermalTransfer

theorem long_doublet {s : ℕ} {z r : ℝ} (hs : 2 ≤ s)
    (hz : 0 ≤ z) (h : (s : ℝ)*z ≤ 0.00308) (hr : (1-z)/(1+z) ≤ r) :
    0.9815 < r^(3*s) := by
  have ht : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hz' : z ≤ 1 := by nlinarith only [mul_nonneg (sub_nonneg.mpr ht) hz,h]
  have hu : 0 ≤ r := (div_nonneg (sub_nonneg.mpr hz') (by positivity)).trans hr
  rw [div_le_iff₀ (by positivity)] at hr
  have ha := one_add_mul_le_pow (a := r-1) (by linarith) (3*s)
  rw [add_sub_cancel] at ha
  push_cast at ha
  have hv : 1-2*z ≤ r := by
    apply le_of_mul_le_mul_right _ (show 0 < 1+z by positivity)
    linarith only [hr,sq_nonneg z]
  linarith only [h,ha,mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg s)]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : ThermalTransfer H)

theorem doublet_price {s : ℕ} {z : ℝ} (hs : 2 ≤ s)
    (hz : 0 ≤ z) (h : (s : ℝ)*z ≤ 0.00308)
    (pair : ∀ i, 0 < T.value i → ∃ j, j ≠ i ∧
      (1-z)/(1+z) ≤ T.value j / T.value i) :
    0.9998 < T.defect (3*s) := by
  by_contra! hx
  have hn : 0 < 3*s := by omega
  obtain ⟨i,hi,hc⟩ := T.excitation_of_defect hn (x := 0.9815) (by norm_num)
    (hx.trans (by norm_num [twoMode]))
  obtain ⟨j,hj,hv⟩ := pair i hi
  exact (long_doublet hs hz h hv).not_ge ((T.excitation_mode hi hn hj).trans hc)

theorem seam_price {q : ℝ} (h : 0.9998 < q) : 0.33328 < q / (2+q) := by
  rw [lt_div_iff₀ (by linarith : 0 < 2+q)]
  linarith

end TruthMines.Core.MeasureTheory.GaugeTheory.Observed
