module

public import TruthMines.Results.VacuumHarmonicContinuation.PastMean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Realization on a past interval and comparison with a threshold -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumHarmonicContinuation

open TruthMines.VacuumShrinkingEndContinuation
namespace Past

variable {a b t l m : ℝ} {f : ℝ → ℝ}

theorem attain (hf : ContinuousOn f (Icc a b)) (ht : t ∈ Icc a b) :
    ∃ l ∈ Icc 0 (t-a), peak a f t = avg f t l ∧
      ∀ z ∈ Icc (0:ℝ) 1, avg f t ((t-a)*z) ≤ peak a f t := by
  have h : ContinuousOn (fun z => avg f t ((t-a)*z)) (Icc (0:ℝ) 1) := by
    have hc := avg_cont (F := fun _ => f) (u := id) (K := Icc a b)
      isCompact_Icc continuousOn_id (fun _ h => h)
      (hf.comp continuousOn_snd fun _ h => ⟨h.2.1,h.2.2.trans h.1.2⟩)
    exact hc.comp (f := fun z : ℝ => (t,z)) (by fun_prop) fun _ hz => ⟨ht,hz⟩
  obtain ⟨z,hz,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) h
  have he : peak a f t = avg f t ((t-a)*z) :=
    IsGreatest.csSup_eq ⟨⟨_,hz,rfl⟩,by rintro _ ⟨y,hy,rfl⟩; exact hm hy⟩
  refine ⟨_,⟨mul_nonneg (sub_nonneg.mpr ht.1) hz.1,
    mul_le_of_le_one_right (sub_nonneg.mpr ht.1) hz.2⟩,he,?_⟩
  intro y hy
  rw [he]
  exact hm hy

theorem peak_self (hf : ContinuousOn f (Icc a b)) (ht : t ∈ Icc a b) :
    f t ≤ peak a f t := by
  obtain ⟨_,_,_,h⟩ := attain hf ht
  simpa only [mul_zero,avg_zero] using h 0 (left_mem_Icc.mpr zero_le_one)

theorem avg_le (hf : ContinuousOn f (Icc a b)) (ht : t ∈ Icc a b)
    (hl : l ∈ Icc 0 (t-a)) : avg f t l ≤ peak a f t := by
  obtain ⟨_,_,_,h⟩ := attain hf ht
  rcases lt_or_eq_of_le ht.1 with hp|hp
  · have hd := sub_pos.mpr hp
    simpa only [mul_div_cancel₀ _ hd.ne'] using
      h (l/(t-a)) ⟨div_nonneg hl.1 hd.le,(div_le_one hd).mpr hl.2⟩
  have hz : l = 0 := by linarith [hl.1,hl.2]
  rw [hz,avg_zero]
  exact peak_self hf ht

theorem peak_le (hf : ContinuousOn f (Icc a b)) (ht : t ∈ Icc a b)
    (h : ∀ u ∈ Icc a t, f u ≤ m) : peak a f t ≤ m := by
  obtain ⟨l,hl,he,_⟩ := attain hf ht
  rw [he,avg]
  have hi : ContinuousOn (fun y => f (t-l*y)) (Icc (0:ℝ) 1) := by
    refine hf.comp (f := fun y => t-l*y) (by fun_prop) ?_
    intro y hy
    exact ⟨by linarith [hl.2,mul_le_of_le_one_right hl.1 hy.2],
      (sub_le_self _ (mul_nonneg hl.1 hy.1)).trans ht.2⟩
  have hle := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    (hi.intervalIntegrable_of_Icc zero_le_one) (intervalIntegrable_const (c := m))
    (fun y hy => h _ ⟨by linarith [hl.2,mul_le_of_le_one_right hl.1 hy.2],
      sub_le_self _ (mul_nonneg hl.1 hy.1)⟩)
  simpa using hle

theorem earlier (hf : ContinuousOn f (Icc a b)) (ht : t ∈ Icc a b)
    (hm : m ≤ peak a f t) (hn : f t < m) :
    ∃ u ∈ Ico a t, m * (t-u) ≤ ∫ s in u..t, f s := by
  obtain ⟨l,hl,he,_⟩ := attain hf ht
  have h : 0 < l := lt_of_le_of_ne hl.1 (by intro hz; rw [← hz,avg_zero] at he; linarith)
  refine ⟨t-l,⟨by linarith [hl.2],by linarith⟩,?_⟩
  rw [he,avg_eq _ _ h.ne'] at hm
  rw [sub_sub_cancel,mul_comm]
  exact (le_inv_mul_iff₀ h).mp hm

end Past

end TruthMines.Results.VacuumHarmonicContinuation
