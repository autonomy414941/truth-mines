/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.FrameOverlap

/-!
# Descent of the section under changes of frame

At negative row or fiber orders use zero. On the integral part the
Plücker factor and the simultaneous shear action are compatible
with every overlap.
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

@[expose] public def prolong (F : Bundle v) (T κ : Levels) (w : Angles v)
    (d : LocalField v) (g : Groups v) : ℂ :=
  if 0 ≤ T ∧ 0 ≤ κ then
    (rootQ v : ℂ) ^ (-(∑ i, κ i)) * F (fun i => (T i).toNat) (fun i => (κ i).toNat) w d g
  else 0

private lemma unit_angle (a : LocalField v) (ha : ‖a‖ = 1) :
    ∃ u : Angular v, u.val.val = a := by
  have hn : a ≠ 0 := norm_ne_zero_iff.mp (by rw [ha]; simp)
  exact ⟨⟨Units.mk0 _ hn,(Place.mem_subgroup_fin v _).mpr ha⟩,rfl⟩

private lemma transition {F : Bundle v} (hf : frameInvariant v F)
    {T κ : Levels} {w w' : Angles v} {d d' : LocalField v} {r : Rotation v}
    (he : turn v (coordinates v T κ w d) r = coordinates v T κ w' d') (g : Groups v) :
    prolong F T κ w' d' ((block v r)⁻¹ * g) = prolong F T κ w d g := by
  unfold prolong
  by_cases h : 0 ≤ T ∧ 0 ≤ κ
  swap
  · rw [ite_eq_right h,ite_eq_right h]
  rw [ite_eq_left h,ite_eq_left h]
  have hr := (frame_levels he).1
  have ha := frame_first he
  choose u hu using fun i => unit_angle (ratio r i) (hr.ratio_norm i)
  let s : Triple v := fun i => (r.1 i).val.val 0 1
  have hu' (i : B) : (u i).val.val = ((r.1 i).val.val 1 1)⁻¹ := by
    rw [hu,ratio,ha,one_mul]
  have hw (i : B) : (w' i).val.val = epsilon r * (u i).val.val * (w i).val.val := by
    have ht := hr.tip_value T κ w d i
    rw [he,coordinate_tip,entry,entry] at ht
    apply mul_left_cancel₀ (show power v (κ i) ≠ 0 from Units.ne_zero _)
    rw [ht,hu]
    ac_rfl
  have hd : d' = epsilon r*d +
      ∑ i, entry v (((κ i).toNat) : ℤ) (w' i) * s i := by
    have ht := hr.top_value T κ w d
    rw [he,coordinate_top] at ht
    rw [ht]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [Int.toNat_of_nonneg (h.2 i),entry,entry,hw,hu']
    dsimp only [s]
    ac_rfl
  have hg : (block v r)⁻¹ * g = (fun i => shear v (-s i) * Gn.diag ![1,1,(u i).val] * g i) := by
    funext i
    rw [Pi.mul_apply,Pi.inv_apply,block_shear hr i (ha i) (u i) (hu' i)]
  rw [hg,hd,hf _ _ w w' d g (epsilon r) u s hr.epsilon_norm
    (fun i => ⟨finitePlaceIntegralEntryNorm v (r.1 i).property 0 1,hw i⟩)]

public lemma overlap {F : Bundle v} (hf : frameInvariant v F)
    {T κ T' κ' : Levels} {w w' : Angles v} {d d' : LocalField v} {r r' : Rotation v}
    (he : turn v (coordinates v T κ w d) r = turn v (coordinates v T' κ' w' d') r')
    (g : Groups v) :
    prolong F T κ w d (block v r * g) = prolong F T' κ' w' d' (block v r' * g) := by
  have he' : turn v (coordinates v T κ w d) (r*r'⁻¹) = coordinates v T' κ' w' d' := by
    rw [← turn_mul,he,turn_mul,mul_inv_cancel,turn_one]
  obtain ⟨_,rfl,rfl⟩ := frame_levels he'
  have hh := transition hf he' (block v r * g)
  rw [block_mul,block_inv,_root_.mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel_left] at hh
  exact hh.symm

end Geometry

end TruthMines.Results.TripleProductBasic
