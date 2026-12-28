module

public import TruthMines.Results.VacuumCumulativeContinuation.EnergyOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Linear dependence on a running weighted energy bound -/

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

def Trial (R : ℝ) (F : ℝ → ℝ) (m t : ℝ) :=
  ∀ s ∈ Icc (-R) t, F s ≤ m * (-s)^(-1/2:ℝ)

def Relative (R : ℝ) (F : ℝ → ℝ) (α : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ m : ℝ, 1 ≤ m → ∀ t ∈ times R, Trial R F m t →
    f t ≤ m * (C * (-t)^α)

variable {R t u m α β C : ℝ} {f h F : ℝ → ℝ}

theorem Trial.earlier (hf : Trial R F m t) (hu : u ≤ t) : Trial R F m u :=
  fun s hs => hf s ⟨hs.1,hs.2.trans hu⟩

theorem relative_bound (hc : ∀ m : ℝ, 1 ≤ m → ∀ t ∈ times R, Trial R F m t →
    f t ≤ m * (C * (-t)^α)) : Relative R F α f := by
  refine ⟨max 1 C,le_max_left _ _,fun m hm t ht h => (hc m hm t ht h).trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg (neg_nonneg.mpr ht.2.le) _)) (zero_le_one.trans hm)

theorem OrderBound.relative (hf : OrderBound R α f) (F : ℝ → ℝ) :
    Relative R F α f := by
  obtain ⟨A,hA,ha⟩ := hf
  refine ⟨A,hA,fun m hm t ht _ => (ha _ ht).trans ?_⟩
  exact le_mul_of_one_le_left (mul_nonneg (zero_le_one.trans hA)
    (Real.rpow_nonneg (neg_nonneg.mpr ht.2.le) _)) hm

theorem relative_self (R : ℝ) (F : ℝ → ℝ) : Relative R F (-1/2) F := by
  refine ⟨1,le_rfl,fun m _ t ht h => ?_⟩
  rw [one_mul]
  exact h t (right_mem_Icc.mpr ht.1)

theorem Relative.close (h : Relative R F α f) (hf : OrderBound R (-1/2) F) :
    OrderBound R α f := by
  obtain ⟨A,ha,hf⟩ := hf
  obtain ⟨C,_,hc⟩ := h
  refine order_bound (C := A*C) fun t ht => ?_
  rw [mul_assoc]
  exact hc A ha t ht (fun _ hs => hf _ (in_past ht hs))

theorem Relative.le (hf : Relative R F α f) (he : ∀ t ∈ times R, h t ≤ f t) :
    Relative R F α h := by
  obtain ⟨A,hA,ha⟩ := hf
  exact ⟨A,hA,fun _ hm _ ht h => (he _ ht).trans (ha _ hm _ ht h)⟩

theorem Relative.add (hf : Relative R F α f) (hh : Relative R F α h) :
    Relative R F α (fun t => f t + h t) := by
  obtain ⟨A,_,ha⟩ := hf
  obtain ⟨B,_,hb⟩ := hh
  refine relative_bound (C := A+B) fun m hm t ht h => ?_
  rw [add_mul,mul_add]
  exact add_le_add (ha _ hm _ ht h) (hb _ hm _ ht h)

theorem Relative.mul (hf : Relative R F α f) (hh : OrderBound R β h)
    (hn : ∀ t ∈ times R, 0 ≤ h t) :
    Relative R F (α+β) (fun t => f t * h t) := by
  obtain ⟨A,hA,ha⟩ := hf
  obtain ⟨B,_,hb⟩ := hh
  refine relative_bound (C := A*B) fun m hm t ht h => ?_
  rw [← order_mul (neg_pos.mpr ht.2),← mul_assoc m]
  exact mul_le_mul (ha _ hm _ ht h) (hb _ ht) (hn _ ht)
    (mul_nonneg (zero_le_one.trans hm)
      (mul_nonneg (zero_le_one.trans hA) (Real.rpow_nonneg (neg_nonneg.mpr ht.2.le) _)))

theorem relative_sum {g : ℕ → ℝ → ℝ} {s : Finset ℕ}
    (h : ∀ i ∈ s, Relative R F α (g i)) :
    Relative R F α (fun t => ∑ i ∈ s, g i t) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine relative_bound (C := 0) fun m _ t _ _ => ?_
    simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

end TruthMines.Results.VacuumCumulativeContinuation
