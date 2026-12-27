/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.LocalSum

/-!
# Support on the integral model

The coupling used at a negative level is harmless for integrality.
Each summand in the shift of the final coordinate belongs to the
integer ring even when the lower unipotent itself does not.
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open MeasureTheory

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

open IsUltrametricDist
open scoped Classical

public lemma translate_bound {t : LocalField v} {C : ℝ} (ht : ‖t‖ ≤ C) (x : LocalField v) :
    ‖x+t‖ ≤ C ↔ ‖x‖ ≤ C := by
  constructor
  · intro h
    have hn : ‖-t‖ ≤ C := by rwa [norm_neg]
    simpa using (norm_add_le_max (x+t) (-t)).trans (max_le h hn)
  · intro h
    exact (norm_add_le_max _ _).trans (max_le h ht)

private lemma shape_support (r : Raw) (h : r.Usable) (w : Angles v)
    (y : Triple v) (d : LocalField v) (hy : y ∈ box v r.J)
    (hs : r.shapeFunction v w y d ≠ 0) : ‖d‖ ≤ 1 := by
  by_cases he : r.early
  · have hn : r.level + 1 ≤ 0 := by
      have := (r.initial h he).1
      unfold Raw.level
      omega
    have ht : ‖∑ i, fiber v r.point w i * y i‖ ≤ 1 := by
      apply norm_sum_le_of_forall_le_of_nonneg zero_le_one
      intro i _
      rw [norm_mul,norm_fiber]
      apply (mul_le_mul_of_nonneg_left ((mem_box v _ _).mp hy i)
        (zpow_pos v.step_pos _).le).trans
      rw [← zpow_natCast,← zpow_add₀ v.step_pos.ne']
      apply zpow_le_one_of_nonpos₀ v.one_lt_step.le
      have := Raw.slice_cutoff h he i
      omega
    apply (translate_bound v ht d).mp
    change ‖joint v r.point w y d‖ ≤ 1
    by_contra! hd
    have h₁ := lt_of_le_of_lt (zpow_le_one_of_nonpos₀ v.one_lt_step.le
      (show r.level ≤ 0 by omega)) hd
    have h₂ := lt_of_le_of_lt (zpow_le_one_of_nonpos₀ v.one_lt_step.le hn) hd
    exact hs (by simp [Raw.shapeFunction,he,band,disk_apply,h₁.not_ge,h₂.not_ge])
  · by_contra hd
    exact hs (by simp [Raw.shapeFunction,he,disk_apply,hd])

public lemma profile_box {r : Raw} {A : Weights} {w : Angles v}
    {y : Triple v} {d : LocalField v} (hn : r.profile v A w y d ≠ 0) :
    y ∈ box v r.J ∧ r.shapeFunction v w y d ≠ 0 := by
  unfold Raw.profile at hn
  split at hn
  next hy => exact ⟨hy,right_ne_zero_of_mul hn⟩
  next => exact (hn rfl).elim

public lemma basic_support (A : Weights) : supported v (basic v A) := by
  intro x w y d hn
  obtain ⟨a,ha,hh⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  obtain ⟨hy,ht⟩ := profile_box v hh
  rw [← (mem_pool x a).mp ha]
  refine ⟨a.val.integral a.property.1,shape_support v a.val a.property.1 w y d hy ht,?_⟩
  intro i
  rw [norm_mul,norm_power]
  apply (mul_le_mul_of_nonneg_right ((mem_box v _ _).mp hy i)
    (zpow_pos v.step_pos _).le).trans
  rw [← zpow_natCast,← zpow_add₀ v.step_pos.ne']
  apply zpow_le_one_of_nonpos₀ v.one_lt_step.le
  have := (a.val.J_bounds i).2
  omega

end TruthMines.Results.TripleProductBasic
