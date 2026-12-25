module

public import TruthMines.Results.NewtonResistance.Window
public import TruthMines.Results.NewtonResistance.Mode
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Explicit competitors. Each has a flat top of radius 1−L, a quadratic
radial drop on the rim, and an angular mode of order 1/L. The coefficient
zero recovers the unperturbed body of revolution. -/

@[expose] public noncomputable section

open scoped Classical
open scoped Real
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace ComplexConjugate
namespace TruthMines.Results.NewtonResistance

def depth (L : ℝ) (x : ℂ) := ‖x‖ - (1 - L)

/-- The trial profile with complex amplitude c. -/
def trial (L : ℝ) (n : ℕ) (c x : ℂ) :=
  if 1 - L < ‖x‖ then
    height L - depth L x - (depth L x) ^ 2 / 2 + window L (depth L x) * (mode n c x).re
  else height L

/-- Deviation of the inward radial component of the gradient from one. -/
def shift (L : ℝ) (n : ℕ) (c x : ℂ) :=
  depth L x - (L - 2 * depth L x) * (mode n c x).re

def transverse (L : ℝ) (n : ℕ) (c x : ℂ) :=
  -(window L (depth L x) * n * (mode n c x).im) / ‖x‖

/-- Differential in the rotating orthonormal frame. -/
def plane (L : ℝ) (n : ℕ) (c x : ℂ) : ℂ →L[ℝ] ℝ :=
  InnerProductSpace.toDual ℝ ℂ (direction x *
    ((-(1 + shift L n c x) : ℝ) + (transverse L n c x : ℂ) * Complex.I))

theorem plane_apply (L : ℝ) (n : ℕ) (c x y : ℂ) :
    plane L n c x (y - x) =
      -(1 + shift L n c x) * (offset x y).re + transverse L n c x * (offset x y).im := by
  let z : ℂ := ((-(1 + shift L n c x) : ℝ) : ℂ) + (transverse L n c x : ℂ) * Complex.I
  change ((y - x) * conj (direction x * z)).re = _
  rw [map_mul, ← mul_assoc, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  simp [z, offset]
  ring

theorem plane_sq (L : ℝ) (n : ℕ) (c : ℂ) {x : ℂ} (hx : 0 < ‖x‖) :
    ‖plane L n c x‖ ^ 2 = (1 + shift L n c x) ^ 2 + transverse L n c x ^ 2 := by
  rw [plane, (InnerProductSpace.toDual ℝ ℂ).norm_map, norm_mul, direction_unit hx,
    one_mul, coordinates]
  simp
  ring

variable {L : ℝ} {n : ℕ} {x c : ℂ}

theorem trial_rim (n : ℕ) (c : ℂ) (hx : 1 - L ≤ ‖x‖) :
    trial L n c x =
      height L - depth L x - (depth L x) ^ 2 / 2 + window L (depth L x) * (mode n c x).re := by
  unfold trial
  rcases hx.eq_or_lt with he | h
  · have hh : depth L x = 0 := sub_eq_zero.mpr he.symm
    simp [hh, window, he]
  · exact ite_eq_left h

theorem trial_bounds (hL : 0 ≤ L) (hL' : L ≤ 1 / 2)
    (n : ℕ) (hc : ‖c‖ ≤ 1 / 1000) (hx : x ∈ disk) :
    0 ≤ trial L n c x ∧ trial L n c x ≤ height L := by
  rcases le_or_gt ‖x‖ (1 - L) with h | h
  · rw [trial, ite_eq_right (not_lt.mpr h)]
    exact ⟨by unfold height; positivity, le_rfl⟩
  rw [trial_rim n c h.le]
  have hd : 0 ≤ depth L x := sub_nonneg.mpr h.le
  have hd' : depth L x ≤ L := by unfold depth; linarith [mem_disk.mp hx]
  have hh := (mode_re n c (show 0 < ‖x‖ by linarith)).trans hc
  have h0 := (window_bounds hd hd').1
  have hm := mul_le_mul_of_nonneg_left (hh.trans (by norm_num : (1 / 1000 : ℝ) ≤ 1)) h0
  rw [← abs_of_nonneg h0, ← abs_mul, abs_of_nonneg h0] at hm
  obtain ⟨hl, hu⟩ := abs_le.mp hm
  unfold height window at *
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hd') (show 0 ≤ 1 - depth L x by linarith)]
  · nlinarith

end TruthMines.Results.NewtonResistance
