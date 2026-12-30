module

public import TruthMines.Results.BetaDistance.Sampling

/-!
# Repeated blocks with matching labels

At most 4n positions are excluded by one discrepancy. The available
interval grows exponentially in j while the loss grows linearly.
The auxiliary labels will record the raw digits needed to recover an
initial state from a linear combination of shifted states.
-/

@[expose] public section
noncomputable section

namespace TruthMines.BetaDistance

open TruthMines.Core.NumberTheory.Arith TruthMines.Core.NumberTheory.Transcendence
open TruthMines.MahlerPeriods TruthMines.BetaExpansions TruthMines.Cobham
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables
open Filter Real Finset
open scoped Classical Topology

open TruthMines.Core.Combinatorics.Words

variable {d w : ℕ → ℤ} {F : Type} [Fintype F]

private theorem room (B R : ℕ) : ∃ j : ℕ, 5 + B + 4*(R*j) < 2^j := by
  let t := 5 + B + 8*R
  have ht : 1 ≤ t := by unfold t; omega
  have h : 5 + B + 4*(R*(t+t)) ≤ t*t := by
    calc
      _ = 5+B + 8*R*t := by ring
      _ ≤ (5+B)*t + 8*R*t := Nat.add_le_add_right (Nat.le_mul_of_pos_right _ ht) _
      _ = t*t := by rw [← add_mul]
  refine ⟨t+t,h.trans_lt ?_⟩
  rw [pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt Nat.lt_two_pow_self Nat.lt_two_pow_self

private theorem matching {B R n L : ℕ} (a : ℕ → F) (hn : 0 < n)
    (hw : (Set.range w).Finite) (hb : words w (4*n) ≤ B*n)
    (hc : #(differences d w n (L*n)) ≤ R) (hl : 5 + Fintype.card F * B + 4*R < L) :
    ∃ i j, i < j ∧ j + 4*n ≤ L*n ∧ a i = a j ∧ block d (4*n) i = block d (4*n) j := by
  let bad := ((differences d w n (L*n)) ×ˢ range (4*n)).image (fun e => e.1 - e.2)
  let S := Ico n (L*n - 4*n) \ bad
  have hbad : #bad ≤ 4*R*n := by
    apply card_image_le.trans
    rw [card_product,card_range,mul_comm 4 R,mul_assoc]
    exact Nat.mul_le_mul_right _ hc
  have hs : Fintype.card F * B * n < #S := by
    apply lt_of_lt_of_le _ (le_card_sdiff _ _)
    have h := Nat.mul_lt_mul_of_pos_right hl hn
    rw [add_mul,add_mul] at h
    rw [Nat.card_Ico]
    omega
  have good (i : S) : i.val + 4*n ≤ L*n ∧ block d (4*n) i = block w (4*n) i := by
    obtain ⟨hi,h⟩ := mem_sdiff.mp i.property
    obtain ⟨hi,hi'⟩ := mem_Ico.mp hi
    refine ⟨by omega,?_⟩
    funext k
    by_contra he
    apply h
    refine mem_image.mpr ⟨(i.val+k.val,k.val),mem_product.mpr ⟨?_,mem_range.mpr k.isLt⟩,?_⟩
    · exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,he⟩
    · exact Nat.add_sub_cancel ..
  let W := Set.range (block w (4*n))
  let : Fintype W := (finite_blocks hw _).fintype
  let f (i : S) : F × W := (a i,⟨_,Set.mem_range_self i.val⟩)
  have he : Fintype.card (F × W) < Fintype.card S := by
    rw [Fintype.card_prod,Fintype.card_coe,← Nat.card_eq_fintype_card (α := W),
      Nat.card_coe_set_eq]
    exact (Nat.mul_le_mul_left _ hb).trans_lt (by rw [← mul_assoc]; exact hs)
  obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f he
  have ha : a i = a j := congrArg Prod.fst he
  have h : block d (4*n) i = block d (4*n) j := (good i).2.trans
    ((congrArg (fun z : F × W => z.2.val) he).trans (good j).2.symm)
  rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun h => hij (Subtype.ext h)) with h' | h'
  · exact ⟨i,j,h',(good j).1,ha,h⟩
  · exact ⟨j,i,h',(good i).1,ha.symm,h.symm⟩

theorem Comparison.matches [Sampling] (H : Comparison d) (hd : (Set.range d).Finite)
    (a : ℕ → F) : ∃ L : ℕ, ∀ᶠ n in along, ∃ i j, i < j ∧ j + 4*n ≤ L*n ∧
      a i = a j ∧ block d (4*n) i = block d (4*n) j := by
  obtain ⟨j,hj⟩ := room (Fintype.card F * H.B) H.R
  refine ⟨2^j,?_⟩
  filter_upwards [H.bound, H.count j,(eventually_gt_atTop 0).filter_mono along_le]
    with n hb hc hn
  exact matching a hn (hd.subset (Set.range_subset_iff.mpr (H.letters n))) hb hc hj

end TruthMines.BetaDistance
