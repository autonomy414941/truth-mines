module

public import TruthMines.Results.VacuumCumulativeContinuation.FirstEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Powers of the remaining time on a finite shrinking interval -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCumulativeContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation.Polar

def OrderBound (R α : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ t ∈ times R, f t ≤ C * (-t)^α

def slow (g : Sym2Field4) (R K : ℝ) := OrderBound R (-1/100) (growth g R K)

variable {R t α β C b : ℝ} {f h : ℝ → ℝ}

theorem order_bound (hc : ∀ t ∈ times R, f t ≤ C * (-t)^α) :
    OrderBound R α f := by
  refine ⟨max 1 C,le_max_left _ _,fun t ht => (hc _ ht).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (neg_nonneg.mpr ht.2.le) _)

theorem order_mul (h : 0 < -t) (a b α β : ℝ) :
    a * (-t)^α * (b * (-t)^β) = a*b * (-t)^(α+β) := by
  rw [Real.rpow_add h]
  ring

theorem order_cont (ht : t ∈ times R) (α : ℝ) :
    ContinuousOn (fun u => (-u)^α) (Icc (-R) t) :=
  continuousOn_id.neg.rpow_const (fun _ hs => Or.inl (neg_pos.mpr (in_past ht hs).2).ne')

theorem OrderBound.weaken (h : OrderBound R α f) (he : β ≤ α) : OrderBound R β f := by
  obtain ⟨C,hc,hf⟩ := h
  refine order_bound (C := C*R^(α-β)) (fun t ht => (hf _ ht).trans ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_le_radius (neg_pos.mpr ht.2) (neg_le.mpr ht.1) he)
    (zero_le_one.trans hc)

theorem OrderBound.scale (h : OrderBound R α f) (hc : 0 ≤ C) :
    OrderBound R α (fun t => C*f t) := by
  obtain ⟨D,_,hd⟩ := h
  refine order_bound (C := C*D) fun t ht => ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hd _ ht) hc

theorem OrderBound.add (hf : OrderBound R α f) (hh : OrderBound R α h) :
    OrderBound R α (fun t => f t + h t) := by
  obtain ⟨A,_,ha⟩ := hf
  obtain ⟨B,_,hb⟩ := hh
  refine order_bound (C := A+B) fun t ht => ?_
  rw [add_mul]
  exact add_le_add (ha _ ht) (hb _ ht)

theorem OrderBound.mul (hf : OrderBound R α f) (hh : OrderBound R β h)
    (hn : ∀ t ∈ times R, 0 ≤ h t) :
    OrderBound R (α+β) (fun t => f t * h t) := by
  obtain ⟨A,hA,ha⟩ := hf
  obtain ⟨B,_,hb⟩ := hh
  refine order_bound (C := A*B) fun t ht => ?_
  rw [← order_mul (neg_pos.mpr ht.2)]
  exact mul_le_mul (ha _ ht) (hb _ ht) (hn _ ht)
    (mul_nonneg (zero_le_one.trans hA) (Real.rpow_nonneg (neg_nonneg.mpr ht.2.le) _))

theorem OrderBound.sq (hf : OrderBound R α f) (hn : ∀ t ∈ times R, 0 ≤ f t) :
    OrderBound R (α+α) (fun t => f t ^ 2) := by
  simp_rw [_root_.sq]
  exact hf.mul hf hn

theorem OrderBound.le (hf : OrderBound R α f) (he : ∀ t ∈ times R, h t ≤ f t) :
    OrderBound R α h := by
  obtain ⟨A,_,ha⟩ := hf
  exact order_bound (C := A) fun _ ht => (he _ ht).trans (ha _ ht)

theorem order_power (R α : ℝ) : OrderBound R α (fun t => (-t)^α) :=
  order_bound (C := 1) fun _ _ => (one_mul _).symm.le

theorem order_const (R C : ℝ) : OrderBound R 0 (fun _ => C) :=
  order_bound (C := C) fun _ _ => by simp

theorem OrderBound.late (hR : 0 < R) (ha : 0 < α) (hb : 0 < b)
    (hf : OrderBound R α f) :
    ∃ a ∈ times R, ∀ t ∈ Ico a 0, f t ≤ b := by
  obtain ⟨C,_,hc⟩ := hf
  have hi : ContinuousAt (fun t : ℝ => C * (-t)^α) 0 :=
    continuousAt_const.mul (continuousAt_id.neg.rpow_const (Or.inr ha.le))
  have he : ∀ᶠ t : ℝ in 𝓝 0, C * (-t)^α < b :=
    hi.eventually (gt_mem_nhds (by simp [Real.zero_rpow ha.ne',hb] : C * (-(0:ℝ))^α < b))
  obtain ⟨d,hd,hf⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨max (-d/2) (-R),⟨le_max_right _ _,max_lt (by linarith) (neg_lt_zero.mpr hR)⟩,
    fun t ht => ?_⟩
  have hx : t ∈ Metric.ball (0:ℝ) d := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_neg ht.2]
    linarith only [hd,(le_max_left _ _).trans ht.1]
  exact (hc t ⟨(le_max_right _ _).trans ht.1,ht.2⟩).trans (le_of_lt (hf hx))

end TruthMines.Results.VacuumCumulativeContinuation
