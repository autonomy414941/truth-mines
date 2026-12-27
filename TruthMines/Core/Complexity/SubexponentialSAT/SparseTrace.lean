module

public import TruthMines.Core.Complexity.SubexponentialSAT.SparseWord
public import Mathlib.Data.List.OfFn

/-! A bounded-weight carry trace enumerates precisely the valid
masks, once each. The finite sets in the proof are used to measure
the trace; the executable successor never constructs them. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT

open scoped Classical
open Finset Sparsification

def bitsOfMask {D : ℕ} (H : Finset (Fin D)) : List Bool :=
  List.ofFn fun i => decide (i ∈ H)

@[simp] theorem bitsOfMask_length {D : ℕ} (H : Finset (Fin D)) :
    (bitsOfMask H).length = D := by simp [bitsOfMask]

private theorem countTrue_ofFn {D : ℕ} (f : Fin D → Bool) :
    (List.ofFn f).count true = ∑ i : Fin D, (f i).toNat := by
  induction D with
  | zero => simp
  | succ D ih =>
      rw [List.ofFn_succ, Fin.sum_univ_succ]
      cases f 0 <;> simp [ih,Nat.add_comm]

theorem bitsOfMask_count {D : ℕ} (H : Finset (Fin D)) :
    (bitsOfMask H).count true = H.card := by
  rw [bitsOfMask,countTrue_ofFn]
  simp [Bool.toNat]

theorem exists_bitsOfMask {D : ℕ} (xs : List Bool) (hD : xs.length = D) :
    ∃ H : Finset (Fin D), bitsOfMask H = xs := by
  let f : Fin D → Bool := fun i => xs[i.val]'(by rw [hD]; exact i.isLt)
  let H := univ.filter fun i : Fin D => f i = true
  refine ⟨H,?_⟩
  apply List.ext_getElem
  · simp [hD]
  · intro i hi hi'
    simp [bitsOfMask,H,f]

/-- Finite mathematical universe of valid words. -/
def validWords (D R : ℕ) : Finset (List Bool) :=
  (replayMasks D R).image bitsOfMask

theorem mem_validWords {D R : ℕ} {xs : List Bool} :
    xs ∈ validWords D R ↔ xs.length = D ∧ xs.count true ≤ R := by
  constructor
  · intro h
    obtain ⟨H,hH,rfl⟩ := mem_image.mp h
    exact ⟨bitsOfMask_length H,by simpa [replayMasks,bitsOfMask_count] using hH⟩
  · intro h
    obtain ⟨H,hH⟩ := exists_bitsOfMask xs h.1
    refine mem_image.mpr ⟨H,?_ ,hH⟩
    simpa [replayMasks,← bitsOfMask_count H,hH] using h.2

theorem validWords_card_le (D R : ℕ) :
    (validWords D R).card ≤ (replayMasks D R).card := card_image_le

def suffixWords (D R : ℕ) (xs : List Bool) : Finset (List Bool) :=
  (validWords D R).filter fun ys => binaryValue xs ≤ binaryValue ys

/-- Successor follows the exact remaining finite order, with the
current word removed. This is a correctness proof, not a computational
implementation of the finite-set search. -/
theorem suffixWords_successor {D R : ℕ} {xs ys : List Bool} {r : ℕ}
    (hx : xs ∈ validWords D R)
    (hs : sparseSuccessor (R-xs.count true) xs = some (ys,r)) :
    ys ∈ validWords D R ∧
      suffixWords D R xs = insert xs (suffixWords D R ys) ∧
      xs ∉ suffixWords D R ys := by
  have hx' := mem_validWords.mp hx
  have h := sparseSuccessor_correct xs (R-xs.count true)
  rw [hs] at h
  simp only [Nat.add_sub_of_le hx'.2] at h
  obtain ⟨hl,hc,hv,hm⟩ := h
  have hy : ys ∈ validWords D R := mem_validWords.mpr ⟨hl.trans hx'.1,by omega⟩
  refine ⟨hy,?_,?_⟩
  · ext z
    simp only [suffixWords,mem_filter,mem_insert]
    constructor
    · intro hz
      by_cases he : z = xs
      · exact Or.inl he
      · have hzt := mem_validWords.mp hz.1
        have hb : binaryValue xs < binaryValue z := by
          rcases lt_or_eq_of_le hz.2 with hh|hh
          · exact hh
          · exact False.elim (he (binaryValue_injective_of_length (hzt.1.trans hx'.1.symm) hh.symm))
        exact Or.inr ⟨hz.1,hm z (hzt.1.trans hx'.1.symm) hzt.2 hb⟩
    · rintro (rfl|hz)
      · exact ⟨hx,le_rfl⟩
      · exact ⟨hz.1,hv.le.trans hz.2⟩
  · simp [suffixWords,not_le.mpr hv]

theorem suffixWords_last {D R : ℕ} {xs : List Bool}
    (hx : xs ∈ validWords D R)
    (hs : sparseSuccessor (R-xs.count true) xs = none) :
    suffixWords D R xs = {xs} := by
  have hx' := mem_validWords.mp hx
  have h := sparseSuccessor_correct xs (R-xs.count true)
  rw [hs] at h
  simp only [Nat.add_sub_of_le hx'.2] at h
  ext z
  simp only [suffixWords,mem_filter,mem_singleton]
  constructor
  · intro hz
    have hz' := mem_validWords.mp hz.1
    exact binaryValue_injective_of_length (hz'.1.trans hx'.1.symm)
      (le_antisymm (h z (hz'.1.trans hx'.1.symm) hz'.2) hz.2)
  · rintro rfl
    exact ⟨hx,le_rfl⟩

/-- The actual sequence of repeated carry calls. -/
inductive SparseTrace (R : ℕ) : List Bool → List (List Bool) → Prop
  | last {xs} : sparseSuccessor (R-xs.count true) xs = none →
      SparseTrace R xs [xs]
  | next {xs ys r tail} : sparseSuccessor (R-xs.count true) xs = some (ys,r) →
      SparseTrace R ys tail → SparseTrace R xs (xs::tail)

theorem exists_sparseTrace {D R : ℕ} {xs : List Bool}
    (hx : xs ∈ validWords D R) :
    ∃ l : List (List Bool), SparseTrace R xs l ∧ l.Nodup ∧
      l.toFinset = suffixWords D R xs := by
  generalize hn : (suffixWords D R xs).card = n
  induction n using Nat.strong_induction_on generalizing xs with
  | h n ih =>
    cases he : sparseSuccessor (R-xs.count true) xs with
    | none =>
      refine ⟨[xs],.last he,by simp,?_⟩
      rw [suffixWords_last hx he]
      simp
    | some pair =>
      rcases pair with ⟨ys,r⟩
      obtain ⟨hy,hs,hnot⟩ := suffixWords_successor hx he
      have hcard : n = (suffixWords D R ys).card+1 := by
        rw [← hn,hs,card_insert_of_notMem hnot]
      obtain ⟨l,hl,hnd,hset⟩ :=
        ih (suffixWords D R ys).card (by omega) hy rfl
      refine ⟨xs::l,.next he hl,?_ ,?_⟩
      · apply List.nodup_cons.mpr
        refine ⟨?_, hnd⟩
        intro hmem
        apply hnot
        rw [← hset]
        exact List.mem_toFinset.mpr hmem
      · simp [hset,hs]

private theorem binaryValue_replicate_false (D : ℕ) :
    binaryValue (List.replicate D false) = 0 := by
  induction D with
  | zero => rfl
  | succ D ih => simp [List.replicate_succ,binaryValue,ih]

/-- All masks up to the exact cutoff, no invalid words visited. -/
theorem exists_complete_sparseTrace (D R : ℕ) :
    ∃ l : List (List Bool), SparseTrace R (List.replicate D false) l ∧
      l.Nodup ∧ l.toFinset = validWords D R ∧
      l.length ≤ (replayMasks D R).card := by
  have hx : List.replicate D false ∈ validWords D R := by
    rw [mem_validWords]
    simp [List.count_replicate]
  obtain ⟨l,ht,hn,hs⟩ := exists_sparseTrace hx
  have hset : suffixWords D R (List.replicate D false) = validWords D R := by
    ext xs
    simp [suffixWords,binaryValue_replicate_false]
  rw [hset] at hs
  refine ⟨l,ht,hn,hs,?_⟩
  rw [← List.toFinset_card_of_nodup hn,hs]
  exact validWords_card_le D R

end TruthMines.Core.Complexity.SubexponentialSAT
