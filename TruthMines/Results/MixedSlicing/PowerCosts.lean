module

public import TruthMines.Results.MixedSlicing.Statement
public import TruthMines.Results.MixedSlicing.Rates
public import TruthMines.Results.CriticalFourierDisk.Plan
public import TruthMines.Results.MomentSlicing.PowerPlan

/-!
# A common range of growth for the critical distance costs
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.MixedSlicing

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport TruthMines.Core.Analysis.FourierTransport
open Finset
open TruthMines.CriticalFourierDisk
open scoped ContDiff

variable {d n k : ℕ} {a s t u x y r L B R : ℝ} {e : Space d}

def angularPower (d : ℕ) (r : ℝ) := 2 + tilt d r

variable (hd : 2 < d) (hr : 1 < r) (hs : r < 2)
include hd hr

lemma tilt_pos : 0 < tilt d r :=
  div_pos (sub_pos.mpr (by exact_mod_cast hd)) (by linarith)

lemma power_upper : angularPower d r ≤ order (d : ℝ) := by
  have hd' : 2 < (d : ℝ) := by exact_mod_cast hd
  refine le_trans ?_ (Nat.le_ceil ((d : ℝ) + margin d))
  unfold angularPower tilt margin
  linarith [div_le_self (sub_nonneg.mpr hd'.le) hr.le]

include hs

lemma power_lower : 1 + margin d ≤ angularPower d r := by
  have hd' : 2 < (d : ℝ) := by exact_mod_cast hd
  have hu := div_le_div_of_nonneg_left (sub_nonneg.mpr hd'.le) (by linarith : 0 < r) hs.le
  unfold angularPower tilt margin
  linarith

def powerCost : Tariff (d : ℝ) where
  cost x := x ^ angularPower d r
  continuous := by
    have : 0 ≤ angularPower d r := by unfold angularPower; linarith [tilt_pos hd hr]
    fun_prop
  zero := Real.zero_rpow (by unfold angularPower; linarith [tilt_pos hd hr])
  nn hx := Real.rpow_nonneg hx _
  lower := by
    intro x y hx hy
    exact powers_order hx hy (by unfold margin; linarith [Nat.cast_nonneg (α := ℝ) d])
      (power_lower hd hr hs)
  upper := by
    intro x y hx hy
    simpa only [Real.rpow_natCast,mul_comm] using powers_order hx hy
      (by unfold angularPower; linarith [tilt_pos hd hr] : 0 < angularPower d r)
      (power_upper hd hr)

omit hd hs in
lemma power_linear (d : ℕ) : angularPower d r - d = -(tilt d r * (r-1)) := by
  unfold angularPower tilt
  field_simp
  ring

omit hd hs in
lemma power_square (d : ℕ) : (angularPower d r - squareOrder d) * 2 = tilt d r * (2-r) := by
  unfold angularPower tilt squareOrder TruthMines.Core.Analysis.FourierTransport.loss
  field_simp
  ring

end TruthMines.MixedSlicing
