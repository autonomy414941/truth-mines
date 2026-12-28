/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Extension

/-!
# Support on the integral model in all coordinates

Every tensor entry is controlled even away from the normalized
four-dimensional subspace.
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

open scoped Classical
open Finset

variable {v}

open Matrix
open scoped Matrix

namespace Geometry

open IsUltrametricDist

private lemma norm_tensor (r : Rotation v) (a b : Corner) : ‖tensorMatrix v r a b‖ ≤ 1 := by
  rw [tensorMatrix,Matrix.of_apply,norm_prod]
  rw [Fin.prod_univ_three]
  have h (i : B) := finitePlaceIntegralEntryNorm v (r.1 i).property (a i) (b i)
  exact ((mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (h 2)).trans (mul_le_of_le_one_right (norm_nonneg _) (h 1))).trans (h 0)

private lemma matrix_test (r : Rotation v) (i : B) (g : FinitePlaceGL 3 v)
    (hd : ‖(block v r i * g).val.det‖ = 1)
    (hu : ∀ j : B, j ≠ 0 → ∀ l, ‖(block v r i * g).val j l‖ ≤ 1) :
    ‖g.val.det‖ = 1 ∧ ∀ j : B, j ≠ 0 → ∀ l, ‖g.val j l‖ ≤ 1 := by
  constructor
  · rwa [Units.val_mul,Matrix.det_mul,norm_mul,
      finitePlaceIntegralSubgroup_norm_det v (block_compact r i),one_mul] at hd
  · intro j hj l
    obtain ⟨a,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hj
    have he : g = block v r⁻¹ i * (block v r i * g) := by
      rw [block_inv,Pi.inv_apply,inv_mul_cancel_left]
    rw [he,Units.val_mul,Matrix.mul_apply,Fin.sum_univ_succ,block_left,zero_mul,zero_add]
    apply norm_sum_le_of_forall_le_of_nonneg zero_le_one
    intro b _
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (finitePlaceIntegralEntryNorm v (block_compact r⁻¹ i) a.succ b.succ)).trans
      (hu b.succ (Fin.succ_ne_zero b) l)

public lemma Extends.support {F : Bundle v} {b : Physical v}
    (h : Extends F b) (hf : integralModel v F) : physicalSupport v b := by
  intro p g hn
  have hp : p ∈ openOrbit v := by_contra fun hh => hn (h.2 p g hh)
  refine ⟨hp,?_⟩
  obtain ⟨T,κ,w,d,r,rfl⟩ := hp
  rw [h.1,prolong] at hn
  split at hn
  swap
  · exact (hn rfl).elim
  next hi =>
    obtain ⟨hd,hg⟩ := hf _ _ _ _ _ (right_ne_zero_of_mul hn)
    refine ⟨?_,?_,fun i => matrix_test r i _ (hg i).1 (hg i).2⟩
    · intro i j
      rw [turn_row,norm_mul,norm_power]
      apply (mul_le_of_le_one_left (zpow_pos v.step_pos _).le
        (finitePlaceIntegralEntryNorm v ((r.1 i)⁻¹).property j 0)).trans
      exact zpow_le_one_of_nonpos₀ v.one_lt_step.le (neg_nonpos.mpr (hi.1 i))
    · intro a
      rw [turn_tensor,norm_mul,(Place.mem_subgroup_fin v _).mp r.2.property,one_mul]
      apply (norm_add_le_max _ _).trans
      apply max_le
      · rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (norm_tensor r top a)).trans hd
      · apply norm_sum_le_of_forall_le_of_nonneg zero_le_one
        intro i _
        rw [norm_mul,norm_entry]
        apply (mul_le_of_le_one_right (zpow_pos v.step_pos _).le
          (norm_tensor r (tip i) a)).trans
        exact zpow_le_one_of_nonpos₀ v.one_lt_step.le (neg_nonpos.mpr (hi.2 i))

end Geometry

end TruthMines.Results.TripleProductBasic
