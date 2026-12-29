module

public import TruthMines.Results.VacuumCurvatureContinuation.NearEnd
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Power bounds near the open endpoint -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCurvatureContinuation

open TruthMines.Results.VacuumCumulativeContinuation

namespace Time

def power (d : ℝ) := weight (-d)

def Growth (f : ℝ → ℝ) (d : ℝ) := ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in edge, f t ≤ C * power d t

variable {R s t d e : ℝ} {f g : ℝ → ℝ}

theorem power_pos (ht : t < 0) (d : ℝ) : 0 < power d t := weight_pos ht _

theorem power_cont (R d : ℝ) : ContinuousOn (power d) (span R) := weight_cont _ _

theorem power_mul (ht : t < 0) (d e : ℝ) :
    power d t * power e t = power (d+e) t := by
  rw [power,power,power,weight_mul ht,neg_add]

theorem power_time (ht : t < 0) (d : ℝ) :
    (-t)*power d t = power (d-1) t := by
  rw [power,weight_time ht,power,show -(d-1) = -d+1 by ring]

theorem power_mono (ht : t < 0) (hl : -t ≤ 1) (he : d ≤ e) : power d t ≤ power e t :=
  Real.rpow_le_rpow_of_exponent_ge (neg_pos.mpr ht) hl (neg_le_neg he)

theorem power_axis (hs : s ≤ t) (ht : t < 0) (hd : 0 ≤ d) :
    power d s ≤ power d t :=
  Real.rpow_le_rpow_of_nonpos (neg_pos.mpr ht) (neg_le_neg hs) (neg_nonpos.mpr hd)

@[simp] theorem power_zero (t : ℝ) : power 0 t = 1 := by simp [power,weight]
@[simp] theorem power_one (t : ℝ) : power 1 t = (-t)⁻¹ := by rw [power,weight,Real.rpow_neg_one]

theorem power_ge (ht : t < 0) (hl : -t ≤ 1) (hd : 0 ≤ d) : 1 ≤ power d t :=
  (power_zero t).symm.trans_le (power_mono ht hl hd)

theorem Growth.weaken (h : Growth f d) (he : d ≤ e) : Growth f e := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  filter_upwards [h,close_to_end] with t ht hr
  exact ht.trans (mul_le_mul_of_nonneg_left (power_mono hr.1 hr.2 he) hC.le)

theorem Growth.mono (h : Growth f d) (he : ∀ᶠ t in edge, g t ≤ f t) : Growth g d := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,(h.and he).mono fun _ hb => hb.2.trans hb.1⟩

theorem Growth.add (h : Growth f d) (k : Growth g d) :
    Growth (fun t => f t + g t) d := by
  obtain ⟨A,hA,ha⟩ := h
  obtain ⟨B,hB,hb⟩ := k
  refine ⟨A+B,add_pos hA hB,?_⟩
  filter_upwards [ha,hb] with t ht hu
  exact (add_le_add ht hu).trans_eq (add_mul _ _ _).symm

theorem Growth.scale (h : Growth f d) {C : ℝ} (hc : 0 < C) :
    Growth (fun t => C * f t) d := by
  obtain ⟨A,hA,ha⟩ := h
  exact ⟨C*A,mul_pos hc hA,ha.mono fun _ ht =>
    (mul_le_mul_of_nonneg_left ht hc.le).trans_eq (mul_assoc _ _ _).symm⟩

theorem Growth.shift (h : Growth f d) (a : ℝ) :
    Growth (fun t => power a t * f t) (a+d) := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  filter_upwards [h,close_to_end] with t ht hr
  rw [← power_mul hr.1,mul_left_comm C]
  exact mul_le_mul_of_nonneg_left ht (power_pos hr.1 _).le

theorem Growth.time (h : Growth f d) :
    Growth (fun t => (-t) * f t) (d-1) := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  filter_upwards [h,close_to_end] with t ht hr
  rw [← power_time hr.1,mul_left_comm C]
  exact mul_le_mul_of_nonneg_left ht (neg_pos.mpr hr.1).le

end Time

end TruthMines.Results.VacuumCurvatureContinuation
