/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.ClassicalLengths.Payment
public import TruthMines.Results.NonOverlappingCodes.ClassicalLengths.Far
public import TruthMines.Results.NonOverlappingCodes.ClassicalLengths.Short

/-!
# Average over the product layers

For odd n the weights at distances below r+2 affect very little
mass. Each associated layer uses the tail on both sides. The
surplus on the other layers therefore suffices.
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.ClassicalLengths

open Finset SecondOrder
noncomputable section

variable {k n i j r m : ℕ} {d t : ℝ}
variable {A B W : ℕ → ℝ} {M : ℝ} {h : ℕ}

namespace Close

variable (p : Close k n r A B W d t)
include p

private lemma layer_small (hm : n-(r+1) ≤ m) (hu : m ≤ n) :
    layer n A B m ≤ (10^8*d)^2 := by
  have hn := p.many
  have hr := p.rmin
  have ho := p.len.odd
  let S := Icc (m-n/2) (min (n/2) (m-1))
  have hs : S ⊆ Icc (r-1+1) (n/2) := by
    intro i hi
    have := mem_Icc.mp hi
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have ha : ∑ i ∈ S, A i ≤ 10^8*d := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => p.f.left i)) ?_
    rw [← rest_diff A (by omega)]
    exact (sub_le_self _ p.f.capL).trans (p.x_cap le_rfl)
  have hp := p.pos
  rw [sq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ha (by positivity))
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  have := mem_Icc.mp hi
  exact mul_le_mul_of_nonneg_left (p.b_cap (by omega) (by omega)) (p.f.left i)

private lemma one_layer (hm : n/2+1 ≤ m) (hu : m ≤ n) :
    W (n-m) * layer n A B m ≤
      (ceiling k d - d/50)*layer n A B m +
        if n-(r+1) ≤ m then d/50 * (10^8*d)^2 else 0 := by
  have hp := p.pos
  have h0 := layer_nonneg p.f.toSegment m
  have ho := p.len.odd
  split
  next h =>
    by_cases hz : m = n
    · rw [hz,p.len.last_zero,mul_zero,mul_zero,zero_add]
      positivity
    have hw := p.start p.target (i := n-m) (by omega) (by omega)
    linarith only [mul_le_mul_of_nonneg_right hw h0,
      mul_le_mul_of_nonneg_left (p.layer_small h hu) hp.le]
  next h =>
    obtain ⟨L,b,bk⟩ := p.block
    rw [add_zero]
    exact mul_le_mul_of_nonneg_right
      (le_sub_comm.mp (bk.gap (j := n-m) (by omega) (by omega))) h0

theorem close : total n A B W ≤ d*goal k d := by
  have hp := p.pos
  have hn := p.many
  have hh := p.len.room
  let E := d/50 * (10^8*d)^2
  have he : 0 ≤ E := by unfold E; positivity
  have hs : (∑ m ∈ Icc (n/2+1) n, if n-(r+1) ≤ m then E else 0) ≤ d^2/100 := by
    rw [← sum_filter]
    have hsub : {m ∈ Icc (n/2+1) n | n-(r+1) ≤ m} ⊆ Icc (n-(r+1)) n := by
      intro m hm
      obtain ⟨h1,h2⟩ := mem_filter.mp hm
      exact mem_Icc.mpr ⟨h2,(mem_Icc.mp h1).2⟩
    refine le_trans (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => he)) ?_
    rw [sum_const,nsmul_eq_mul,Nat.card_Icc,show n+1-(n-(r+1)) = r+2 by omega]
    have hkr : (r:ℝ) ≤ k := by exact_mod_cast p.rmax
    unfold E
    push_cast
    linarith only [mul_le_mul_of_nonneg_right p.kd (sq_nonneg d),
      mul_le_mul_of_nonneg_right p.tiny (sq_nonneg d),
      mul_le_mul_of_nonneg_right hkr (pow_nonneg hp.le 3),sq_nonneg d]
  refine le_trans (sum_le_sum fun m hm => p.one_layer (mem_Icc.mp hm).1 (mem_Icc.mp hm).2) ?_
  rw [sum_add_distrib,← mul_sum,layers (by omega) p.f.toSegment p.he]
  unfold goal
  unfold E at hs
  linarith only [hs,sq_nonneg d]

end Close

theorem Departure.bound (p : Departure k n r A B W d t) : total n A B W ≤ d*goal k d := by
  rcases le_total r 16 with h | h
  · exact p.short h
  have g : Long k n r A B W d t := ⟨p,h⟩
  rcases le_or_gt (r+22) k with he|he
  · exact g.far he
  exact Close.close ⟨g,he⟩

end

end TruthMines.NonOverlappingCodes.ClassicalLengths
