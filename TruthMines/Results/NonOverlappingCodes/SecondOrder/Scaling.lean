/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Topology.Order.IntermediateValue
public import TruthMines.Results.NonOverlappingCodes.SecondOrder.Weights

/-!
# Scaling the prefix and its completion

Use the first positive scale t at which either set of counts
through h has total mass one. Scale a backward weight at
distance j by the same factor t^j as a forward count at level j.
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.SecondOrder

open Finset
noncomputable section

variable {q n h : ℕ} {t : ℝ}

def scaled (l : ℕ → ℕ) (t : ℝ) (i : ℕ) : ℝ := l i * t^i

lemma scaled_nonneg (l : ℕ → ℕ) (ht : 0 ≤ t) (i : ℕ) : 0 ≤ scaled l t i := by
  unfold scaled
  positivity

lemma scaled_product (l r : ℕ → ℕ) (t : ℝ) {i m : ℕ} (hi : i ≤ m) :
    scaled l t i * scaled r t (m-i) = (l i:ℝ) * r (m-i) * t^m := by
  rw [scaled, scaled, mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le hi]

lemma as_segment (F : FeasibleProfile q n) (ht : 0 ≤ t) (hh : h < n) :
    Segment h (scaled F.l t) (scaled F.r t) (q*t-1) where
  left := scaled_nonneg _ ht
  right := scaled_nonneg _ ht
  first := by simp only [scaled, pow_one, ← add_mul, ← Nat.cast_add, F.level1_sum]; ring
  step := by
    intro m hm hu
    unfold scaled at *
    rw [← add_mul, ← Nat.cast_add, F.level_step m hm (by omega), Nat.cast_sum, sum_mul]
    refine sum_congr rfl fun i hi => ?_
    have := mem_Icc.mp hi
    rw [Nat.cast_mul]
    exact (scaled_product F.l F.r t (by omega)).symm

lemma scaled_weights (l r : ℕ → ℕ) (ht : 0 ≤ t) (h : ℕ) :
    Weights h (scaled l t) (scaled r t) (scaled (halfHorizonWeight l r) t) where
  start := by simp [scaled]
  nonneg := scaled_nonneg _ ht
  step := by
    intro i hi _
    obtain ⟨j,rfl⟩ : ∃ j, i = j+1 := ⟨i-1, by omega⟩
    have aux (D : ℕ → ℕ) :
        (↑(∑ k ∈ Icc 1 (j+1), halfHorizonWeight l r (j+1-k) * D k) : ℝ) * t^(j+1) =
          applySeq (scaled D t) (scaled (halfHorizonWeight l r) t) (j+1) := by
      rw [Nat.cast_sum, sum_mul, applySeq]
      refine sum_congr rfl fun k hk => ?_
      rw [Nat.cast_mul, scaled_product _ _ _ (mem_Icc.mp hk).2, mul_comm _ (D k:ℝ)]
    rw [scaled, halfHorizonWeight_succ, Nat.cast_max, max_mul_of_nonneg _ _ (by positivity),
      halfHorizonBranchL, halfHorizonBranchR, aux, aux, max_comm]

private lemma exists_scale (F : FeasibleProfile q n) (hh : 1 ≤ h) :
    ∃ t : ℝ, 0 ≤ t ∧ min (rest (scaled F.l t) h) (rest (scaled F.r t) h) = 0 := by
  let g (t : ℝ) := -min (rest (scaled F.l t) h) (rest (scaled F.r t) h)
  have hc : Continuous g := by unfold g rest scaled; fun_prop
  have hz (l : ℕ → ℕ) : rest (scaled l 0) h = 1 := by
    rw [rest, sum_eq_zero, sub_zero]
    intro i hi
    have := mem_Icc.mp hi
    simp [scaled, zero_pow (show i ≠ 0 by omega)]
  have he : rest (scaled F.l 1) h ≤ 0 := by
    refine (rest_anti (scaled_nonneg _ (by norm_num : (0:ℝ) ≤ 1)) hh).trans ?_
    have hl : (1:ℝ) ≤ F.l 1 := by exact_mod_cast F.l1_pos
    simpa [scaled] using sub_nonpos.mpr hl
  obtain ⟨t,ht,ht'⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num) hc.continuousOn
    (show (0:ℝ) ∈ Set.Icc (g 0) (g 1) from
      ⟨by simp [g, hz], neg_nonneg.mpr ((min_le_left _ _).trans he)⟩)
  exact ⟨t,ht.1,neg_eq_zero.mp ht'⟩

lemma scale_at_cut (F : FeasibleProfile q n) (hq : 2 ≤ q) (hh : 1 ≤ h) (hu : h < n) :
    ∃ t : ℝ, 0 ≤ t ∧ Capped h (scaled F.l t) (scaled F.r t) (1/q) (q*t-1) ∧
      rest (scaled F.l t) h * rest (scaled F.r t) h = 0 := by
  obtain ⟨t,ht,he⟩ := exists_scale F hh
  have hc := as_segment F ht hu
  have hr := le_min_iff.mp he.ge
  have hp : rest (scaled F.l t) h * rest (scaled F.r t) h = 0 := by
    rcases min_choice (rest (scaled F.l t) h) (rest (scaled F.r t) h) with h1 | h2
    · exact mul_eq_zero_of_left (h1.symm.trans he) _
    · exact mul_eq_zero_of_right _ (h2.symm.trans he)
  have hd : 0 ≤ (q:ℝ)*t-1 := by
    rw [← hc.beyond hh hp]
    exact sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (hc.right i) (hc.left j)
  have hq' : (2:ℝ) ≤ q := by exact_mod_cast hq
  have ht' : 1/(q:ℝ) ≤ t := (div_le_iff₀ (by linarith : 0 < (q:ℝ))).mpr (by linarith)
  refine ⟨t,ht,⟨hc,by positivity,one_div_le_one_div_of_le (by norm_num) hq',hd,
    ht'.trans ?_,ht'.trans ?_,hr.1,hr.2⟩,hp⟩
  · rw [scaled, pow_one]
    exact le_mul_of_one_le_left ht (by exact_mod_cast F.l1_pos)
  · rw [scaled, pow_one]
    exact le_mul_of_one_le_left ht (by exact_mod_cast F.r1_pos)

end

end TruthMines.NonOverlappingCodes.SecondOrder
