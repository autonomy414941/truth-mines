module

public import TruthMines.BetaExpansions.Heights

/-!
# Equal blocks force equal remainders

If the difference of two remainders is nonzero, its ratio to the
difference after a common block is a power of the base. Its logarithmic
height would grow linearly in the block length.
-/

public section
noncomputable section

namespace TruthMines.BetaExpansions

open Core.NumberTheory Arith MahlerPeriods Digits Cobham Filter Real
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {α Z : K} {f : ℤ → K} {d : ℕ → ℤ}
  {i j m : ℕ}

private theorem cost (ha : α ≠ 0) (h : block d m i = block d m j)
    (hne : remainder α f d Z i ≠ remainder α f d Z j) :
    m * height α ≤ 2 * log 2 +
      (height (remainder α f d Z i) + height (remainder α f d Z j)) +
      (height (remainder α f d Z (i+m)) + height (remainder α f d Z (j+m))) := by
  let r := remainder α f d Z
  have he : r i - r j = α^m * (r (i+m) - r (j+m)) := by
    unfold r
    rw [remainder_add ha f d Z i m, remainder_add ha f d Z j m, chunk_eq α f h]
    ring
  have hd : r (i+m) - r (j+m) ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at he
    exact hne (sub_eq_zero.mp he)
  have he' : α^m = (r i - r j) / (r (i+m) - r (j+m)) :=
    (eq_div_iff hd).mpr he.symm
  rw [← height_pow,he']
  apply (height_div_le ..).trans
  change _ ≤ 2 * log 2 + (height (r i) + height (r j)) +
    (height (r (i+m)) + height (r (j+m)))
  linarith only [height_sub_le (r i) (r j), height_sub_le (r (i+m)) (r (j+m))]

private theorem repeated_block (hd : (Set.range d).Finite) {N : ℕ} (hm : words d m ≤ N) :
    ∃ i j, i < j ∧ j ≤ N ∧ block d m i = block d m j := by
  let U := Set.range (block d m)
  let : Fintype U := (finite_blocks hd m).fintype
  let g (i : Fin (N+1)) : U := ⟨_,Set.mem_range_self i.val⟩
  have hc : Fintype.card U ≤ N := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact hm
  obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by rw [Fintype.card_fin]; omega)
  rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun h => hij (Fin.ext h)) with h | h
  · exact ⟨i,j,h,by omega,congrArg Subtype.val he⟩
  · exact ⟨j,i,h,by omega,congrArg Subtype.val he.symm⟩

variable [Algebra K ℂ] [Sampling] {B : ℕ}

theorem coincidence (ha : α ≠ 0) (hα : ‖algebraMap K ℂ α‖ < 1)
    (hd : (Set.range d).Finite) (hw : ∀ᶠ n in along, words d (4*n) ≤ B*n)
    (hz : series α f d = algebraMap K ℂ Z) :
    ∃ i j, i < j ∧ remainder α f d Z i = remainder α f d Z j := by
  let v : Place K := .inf (.mk (algebraMap K ℂ))
  have hneg : localSize v α < 0 :=
    mul_neg_of_pos_of_neg v.weight_pos (log_neg (v.abv.pos ha) hα)
  have hp : 0 < height α := neg_neg_iff_pos.mp ((localSize_height v α).1.trans_lt hneg)
  obtain ⟨C,D,h⟩ := height_bound ha hα hd hw hz (B+4)
  have hs := sublinear (2*log 2 + 4*C) (4*D) (a := 4 * height α) (by positivity)
  obtain ⟨n,hn,hn',hn''⟩ := (hw.and (h.and hs)).exists
  obtain ⟨i,j,hij,hj,he⟩ := repeated_block hd hn
  refine ⟨i,j,hij,?_⟩
  by_contra hne
  have hl := cost ha he hne
  rw [Nat.cast_mul, Nat.cast_ofNat] at hl
  rw [add_mul] at hn'
  linarith only [hl,hn'',hn' i (by omega),hn' j (by omega),
    hn' (i+4*n) (by omega),hn' (j+4*n) (by omega)]

end TruthMines.BetaExpansions
