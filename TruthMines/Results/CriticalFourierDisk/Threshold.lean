module

public import TruthMines.Results.CriticalFourierDisk.Plan
public import TruthMines.Results.MomentSlicing.PowerPlan

/-!
# A continuous cost detecting a distance threshold
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.CramerWold
open TruthMines.FourierTransport
open TruthMines.MomentSlicing
open TruthMines.Core.Analysis.GeometricBand (band)
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.CriticalFourierDisk

open TruthMines.EvenSlicing TruthMines.Core.MeasureTheory.OrthogonalHaar
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing
open Finset

variable {p t r : ℝ}

def bump (p t r : ℝ) :=
  min (t ^ margin p * r ^ (p-margin p)) (r ^ (p+margin p) / t ^ margin p)

def threshold (hp : 1 < p) (ht : 0 < t) : Tariff p where
  cost := bump p t
  continuous := by
    have hh := margin_pos hp
    have hl : 0 ≤ p-margin p := by linarith [lower_power p]
    have hu : 0 ≤ p+margin p := by linarith
    unfold bump
    fun_prop
  zero := by
    have hh := margin_pos hp
    simp [bump,Real.zero_rpow (by linarith [lower_power p] : p-margin p ≠ 0),
      Real.zero_rpow (by linarith : p+margin p ≠ 0)]
  nn := by intro x hx; unfold bump; positivity
  lower := by
    intro x y hx hy
    have hy' := hx.trans hy
    have ha := margin_pos hp
    rw [bump,bump,min_mul_of_nonneg _ _ (by positivity),min_mul_of_nonneg _ _ (by positivity),
      lower_power]
    refine min_le_min (le_of_eq (by ring)) ?_
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (powers_order hx hy (by linarith [lower_power p]) (by linarith)) (by positivity)
  upper := by
    intro x y hx hy
    have hy' := hx.trans hy
    have ha := margin_pos hp
    have ho : p + margin p ≤ order p := Nat.le_ceil _
    have hl := powers_order hx hy (by linarith [lower_power p] : 0 < p - margin p)
      (by linarith : p-margin p ≤ order p)
    have hu := powers_order hx hy (by linarith : 0 < p + margin p) ho
    simp only [Real.rpow_natCast] at hl hu
    rw [bump,bump,min_mul_of_nonneg _ _ (by positivity),min_mul_of_nonneg _ _ (by positivity)]
    refine min_le_min ?_ ?_
    · rw [mul_assoc,mul_assoc,mul_comm (y^(p-margin p)),mul_comm (x^(p-margin p))]
      exact mul_le_mul_of_nonneg_left hl (by positivity)
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,
      mul_comm (y^(p+margin p)),mul_comm (x^(p+margin p))]
    exact div_le_div_of_nonneg_right hu (by positivity)

lemma above (hp : 1 < p) (ht : 0 < t) (h : t ≤ r) : t^p ≤ bump p t r := by
  have ha := margin_pos hp
  have hr := ht.trans_le h
  refine le_min ?_ ?_
  · refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow ht.le h (by linarith [lower_power p] : 0 ≤ p-margin p))
      (by positivity : 0 ≤ t^margin p))
    rw [← Real.rpow_add ht,add_sub_cancel]
  rw [le_div_iff₀ (by positivity),← Real.rpow_add ht]
  exact Real.rpow_le_rpow ht.le h (by linarith)

lemma bump_ratio (p : ℝ) (ht : 0 < t) (hr : 0 < r) :
    bump p t r / r^p = band (t ^ margin p) (r ^ margin p) := by
  rw [bump, Real.rpow_sub hr,Real.rpow_add hr,← min_div_div_right (by positivity),band]
  congr 1 <;> field_simp

end TruthMines.CriticalFourierDisk
