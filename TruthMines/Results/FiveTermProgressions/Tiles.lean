module

public import TruthMines.Results.FiveTermProgressions.Geometry
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counting the integer columns

Use 48000 columns per horizontal unit and 4608000 rows per vertical
unit. The vertical index is translated by 1152000 so it is nonnegative.
Leave out columns 143999 and 144000 on either side of the cut.
-/

@[expose] public section

open Finset
namespace TruthMines.Results.FiveTermProgressions

def band (l r a b c d : ℤ) : Finset (ℤ × ℤ) :=
  (Ico l r).biUnion fun i => {i} ×ˢ Ico (a+b*i) (c+d*i)

private theorem mem_band {l r a b c d i j : ℤ} :
    (i,j) ∈ band l r a b c d ↔ l ≤ i ∧ i < r ∧ a+b*i ≤ j ∧ j < c+d*i := by
  simp [band,and_assoc]

private theorem band_count {l r a b c d : ℤ} (h : l ≤ r)
    (hw : ∀ i : ℤ, l ≤ i → i < r → a+b*i ≤ c+d*i) :
    2*(#(band l r a b c d) : ℤ) =
      (r-l)*(2*(c-a)+(d-b)*(l+r-1)) := by
  let f (i : ℤ) := c+d*i-(a+b*i)
  let g (i : ℤ) := l+r-1-i
  have E : (#(band l r a b c d) : ℤ) = ∑ i ∈ Ico l r, f i := by
    unfold band
    rw [card_biUnion, Nat.cast_sum]
    · refine sum_congr rfl fun i hi => ?_
      rw [card_product,card_singleton,one_mul,
        Int.card_Ico_of_le _ _ (hw i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2)]
    · intro i _ j _ hij
      apply disjoint_left.mpr
      rintro ⟨x,y⟩ hx hy
      simp only [mem_product, mem_singleton] at hx hy
      exact hij (hx.1.symm.trans hy.1)
  have hg (i : ℤ) (hi : i ∈ Ico l r) : g i ∈ Ico l r := by
    simp only [mem_Ico,g] at hi ⊢
    omega
  have rev : (∑ i ∈ Ico l r, f i) = ∑ i ∈ Ico l r, f (g i) := by
    apply sum_nbij' g g hg hg <;> intros <;> simp [g]
  rw [E,two_mul]
  calc
    _ = ∑ i ∈ Ico l r, (f i+f (g i)) := by rw [sum_add_distrib,← rev]
    _ = ∑ _i ∈ Ico l r, (2*(c-a)+(d-b)*(l+r-1)) := by
      apply sum_congr rfl
      intro i _
      unfold f g
      ring
    _ = _ := by rw [sum_const,nsmul_eq_mul,Int.card_Ico_of_le _ _ h]

def tiles : Finset (ℤ × ℤ) :=
  band 0 3000 1872000 (-15) 3456000 30 ∪
  band 3000 9600 1872000 (-15) 3528000 45 ∪
  band 9600 13600 1872000 (-15) 2808000 120 ∪
  band 13600 16000 1872000 (-15) 4032000 30 ∪
  band 16000 57600 1152000 0 4032000 30 ∪
  band 57600 143999 1152000 0 5760000 0 ∪
  band 144001 163200 0 0 1152000 0 ∪
  band 144001 163200 4608000 0 5760000 0 ∪
  band 163200 192000 (-4895970) 30 1152000 0 ∪
  band 163200 192000 (-287970) 30 5760000 0

attribute [local irreducible] band

theorem tile_count : (#tiles : ℤ) = 684734710500 := by
  have plus {s t : Finset (ℤ × ℤ)} (h : Disjoint s t) :
      2*(#(s ∪ t) : ℤ) = 2*(#s : ℤ) + 2*(#t : ℤ) := by
    rw [card_union_of_disjoint h,Nat.cast_add,mul_add]
  suffices 2*(#(tiles) : ℤ) = 1369469421000 by omega
  unfold tiles
  repeat' first
    | rw [plus (by
        apply disjoint_left.mpr
        rintro ⟨x,y⟩ hx hy
        simp only [mem_union,mem_band] at hx hy
        omega)]
    | rw [band_count (by decide) (by intros; omega)]
  decide +kernel

theorem tile_bounds {a b : ℤ} (h : (a,b) ∈ tiles) :
    0 ≤ a ∧ a < 192000 ∧ 0 ≤ b ∧ b < 5760000 := by
  simp only [tiles,mem_union,mem_band] at h
  omega

/-- The pixels fit under every edge, including the edge of negative
slope in the upper slots. The two missing columns give a uniform margin. -/
theorem tile_allowed {a b p T U : ℤ} (hp : 0 < p) (h : (a,b) ∈ tiles)
    (ht : a*p ≤ 16000*T ∧ 16000*T < (a+1)*p)
    (hu : b*p ≤ 288000*(U+4*p) ∧ 288000*(U+4*p) < (b+1)*p) :
    Allowed p T U ∧ (p ≤ 160000*(T-9*p) ∨ p ≤ 160000*(9*p-T)) := by
  have mul {x y : ℤ} (e : x ≤ y) := mul_le_mul_of_nonneg_right e hp.le
  have mul' {x y : ℤ} (e : x < y) : (x+1)*p ≤ y*p := mul (by omega)
  simp only [tiles,mem_union,mem_band,or_assoc] at h
  unfold Allowed Region Low Depth
  rcases h with h|h|h|h|h|h|h|h|h|h
  all_goals
    obtain ⟨i,j,k,l⟩ := h
    have I := mul i
    have J := mul' j
    have K := mul k
    have L := mul' l
    simp only [add_mul,mul_assoc,zero_mul,one_mul,neg_mul] at I J K L ht hu
    omega

end TruthMines.Results.FiveTermProgressions
