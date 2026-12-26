module

public import TruthMines.Results.BetaDistance.Sampling

/-!
# Passing the Hamming bound through a sliding block code

A width-W code multiplies the number of discrepancies by at most W,
up to the W positions at the end. Its length-m factors are determined
by input factors of length at most m+W.
-/

@[expose] public section
noncomputable section

namespace TruthMines.BetaDistance

open TruthMines.Core.NumberTheory.Arith TruthMines.Core.NumberTheory.Transcendence
open TruthMines.MahlerPeriods TruthMines.BetaExpansions TruthMines.Cobham
open Filter Real Finset
open scoped Classical Topology

open TruthMines.Core.Combinatorics.Words

variable {W B N : ℕ} {d w e : ℕ → ℤ}

private theorem coded_bound (f : (Fin W → ℤ) → ℤ) (h : PrefixBound w N B)
    (he : ∀ i, e i = if i < N then w i else 0) :
    PrefixBound (fun i => f (block e W i)) N ((B+1)*(1+W)) := by
  have hf : (Set.range e).Finite := by
    apply (((finite_toSet (range N)).image w).insert 0).subset
    rintro _ ⟨i,rfl⟩
    rw [he]
    split
    · exact .inr ⟨i,mem_range.mpr (by assumption),rfl⟩
    · exact .inl rfl
  intro m hm
  let g (x : Fin (m+W) → ℤ) (j : Fin m) :=
    f (fun k => x ⟨j.val+k.val,by omega⟩)
  have hs : (↑((range (N+1-m)).image (block (fun i => f (block e W i)) m)) : Set _) ⊆
      g '' Set.range (block e (m+W)) := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    refine ⟨_,Set.mem_range_self i,?_⟩
    funext j
    apply congrArg f
    funext k
    exact congrArg e (Nat.add_assoc i j.val k.val).symm
  have hb := finite_blocks hf (m+W)
  rw [← Set.ncard_coe_finset]
  apply (Set.ncard_le_ncard hs (hb.image g)).trans
  apply (Set.ncard_image_le hb).trans
  apply (h.padded he _ (by omega : 0 < m+W)).trans
  rw [mul_assoc,add_mul 1 W,one_mul]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hm) _)

private theorem loss (f : (Fin W → ℤ) → ℤ) (d : ℕ → ℤ)
    (he : ∀ i, e i = if i < N then w i else 0) :
    distance (fun i => f (block d W i)) (fun i => f (block e W i)) N ≤
      distance d w N * W + W := by
  let E := (range N).filter fun i => d i ≠ w i
  let S := (E ×ˢ range W).image fun t => t.1 - t.2
  have hs : #S ≤ distance d w N * W := by
    apply card_image_le.trans
    rw [card_product,card_range]
    exact le_rfl
  have ht : #(Ico (N-W) N) ≤ W := by rw [Nat.card_Ico]; omega
  apply le_trans _ ((card_union_le S (Ico (N-W) N)).trans (Nat.add_le_add hs ht))
  apply card_le_card
  intro i hi
  obtain ⟨hi,h⟩ := mem_filter.mp hi
  apply mem_union.mpr
  by_cases h' : i+W ≤ N
  · left
    obtain ⟨k,hk⟩ : ∃ k : Fin W, d (i+k.val) ≠ e (i+k.val) := by
      by_contra! h'
      exact h (congrArg f (funext h'))
    have hl : i+k.val < N := by omega
    rw [he,ite_eq_left hl] at hk
    exact mem_image.mpr ⟨(i+k.val,k.val),mem_product.mpr ⟨mem_filter.mpr
      ⟨mem_range.mpr hl,hk⟩,mem_range.mpr k.isLt⟩,Nat.add_sub_cancel ..⟩
  · exact .inr (mem_Ico.mpr ⟨by omega,mem_range.mp hi⟩)

theorem distance_of_code (f : (Fin W → ℤ) → ℤ) (h : ∀ B : ℕ, ∀ C : ℝ,
    ∀ᶠ N in atTop, ∀ w, PrefixBound w N B →
      C * log N < (distance (fun i => f (block d W i)) w N : ℝ)) (B : ℕ) (C : ℝ) :
    ∀ᶠ N in atTop, ∀ w, PrefixBound w N B → C * log N < (distance d w N : ℝ) := by
  have hl : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h ((B+1)*(1+W)) ((C+1)*W),hl.eventually (eventually_ge_atTop 1)]
    with N hn hl w hw
  let e (i) := if i < N then w i else 0
  have he (i) : e i = if i < N then w i else 0 := rfl
  have hc := (hn _ (coded_bound f hw he)).trans_le (Nat.cast_le.mpr (loss f d he))
  push_cast at hc
  by_contra! hh
  linarith only [hc,mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) W),
    mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) W)]

end TruthMines.BetaDistance
