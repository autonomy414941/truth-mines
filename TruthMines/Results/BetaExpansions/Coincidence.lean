module

public import TruthMines.Results.BetaExpansions.Heights
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Geometry.MarkedHeights

/-!
# Equal blocks force equal remainders

If the difference of two remainders is nonzero, its ratio to the
difference after a common block is a power of the base. Its logarithmic
height would grow linearly in the block length.
-/

public section
noncomputable section

namespace TruthMines.BetaExpansions

open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.MarkedHeights

open Core.NumberTheory Arith Core.Combinatorics.Words Cobham Filter Real
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables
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

theorem repeated_block (hd : (Set.range d).Finite) {N : ℕ} (hm : words d m ≤ N) :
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

omit [Sampling] in
theorem contracting_height (ha : α ≠ 0) (hα : ‖algebraMap K ℂ α‖ < 1) :
    0 < height α := by
  let v : Place K := .inf (.mk (algebraMap K ℂ))
  have hneg : localSize v α < 0 :=
    mul_neg_of_pos_of_neg v.weight_pos (log_neg (v.abv.pos ha) hα)
  exact neg_neg_iff_pos.mp ((localSize_height v α).1.trans_lt hneg)

/-- The coincident pair may be constrained by any auxiliary condition
as long as pairs occur at the sampled scales. -/
theorem HasPrefixes.matching {R : ℕ → ℕ → Prop} {L : ℕ}
    (ha : α ≠ 0) (hα : ‖algebraMap K ℂ α‖ < 1)
    (hd : (Set.range d).Finite) (hw : HasPrefixes α f d 0)
    (hz : series α f d = algebraMap K ℂ Z)
    (hm : ∀ᶠ n in along, ∃ i j, i < j ∧ j + 4*n ≤ L*n ∧ R i j ∧
      block d (4*n) i = block d (4*n) j) :
    ∃ i j, i < j ∧ R i j ∧ remainder α f d Z i = remainder α f d Z j := by
  have hp := contracting_height ha hα
  obtain ⟨C,D,h⟩ := HasPrefixes.height_bound ha hα hd hw hz L
  have hs := sublinear (2*log 2 + 4*C) (4*D) (a := 4 * height α) (by positivity)
  obtain ⟨n,⟨i,j,hij,hj,hr,he⟩,hn',hn''⟩ := (hm.and (h.and hs)).exists
  refine ⟨i,j,hij,hr,?_⟩
  by_contra hne
  have hl := cost ha he hne
  rw [Nat.cast_mul, Nat.cast_ofNat] at hl
  linarith only [hl,hn'',hn' i (by omega),hn' j (by omega),
    hn' (i+4*n) (by omega),hn' (j+4*n) (by omega)]

theorem coincidence (ha : α ≠ 0) (hα : ‖algebraMap K ℂ α‖ < 1)
    (hd : (Set.range d).Finite) (hw : ∀ᶠ n in along, words d (4*n) ≤ B*n)
    (hz : series α f d = algebraMap K ℂ Z) :
    ∃ i j, i < j ∧ remainder α f d Z i = remainder α f d Z j := by
  obtain ⟨i,j,hij,-,he⟩ := HasPrefixes.matching (R := fun _ _ => True) (L := B+4)
    ha hα hd (prefixes_of_words ha hα f hd hw) hz (by
      filter_upwards [hw] with n hn
      obtain ⟨i,j,hij,hj,he⟩ := repeated_block hd hn
      exact ⟨i,j,hij,by rw [add_mul]; omega,trivial,he⟩)
  exact ⟨i,j,hij,he⟩

end TruthMines.BetaExpansions
