module

public import TruthMines.Results.CancellativeDensity.Matrix
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi

/-!
# Counting binary parity checks

Assign vectors of k+1 bits to the coordinates. At least half the
assignments are independent on any prescribed k-set, by a union
bound over nonempty subsets of the set.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Cancellative.Density

open Finset Real
open scoped Classical

abbrev Label (k : ℕ) := Fin (k+1) → ZMod 2

variable {I : Type*} [DecidableEq I] {k : ℕ}

theorem labels (k : ℕ) : Fintype.card (Label k) = 2^(k+1) := by
  simp [Label,ZMod.card]

def Free (f : I → Label k) (s : Finset I) : Prop :=
  ∀ t ⊆ s, ∑ i ∈ t, f i = 0 → t = ∅

variable [Fintype I]

private def zeroSums (k : ℕ) (s : Finset I) :=
  univ.filter (fun f : I → Label k ↦ ∑ i ∈ s, f i = 0)

private theorem zero_bound {s : Finset I} (hs : s.Nonempty) (k : ℕ) :
    (zeroSums k s).card * 2^(k+1) ≤ Fintype.card (I → Label k) := by
  obtain ⟨i,hi⟩ := hs
  let T := zeroSums k s ×ˢ (univ : Finset (Label k))
  let update (p : (I → Label k) × Label k) := Function.update p.1 i p.2
  have he : T.card = (zeroSums k s).card * 2^(k+1) := by
    simp [T]
  rw [← he,← card_univ]
  apply card_le_card_of_injOn update (fun _ _ ↦ mem_univ _)
  rintro ⟨f,x⟩ hf ⟨g,y⟩ hg h
  have hh (j : I) (hj : j ≠ i) : f j = g j := by simpa [update,hj] using congrFun h j
  have hs : ∑ j ∈ s.erase i, f j = ∑ j ∈ s.erase i, g j :=
    sum_congr rfl fun j hj ↦ hh j (mem_erase.mp hj).1
  have hf' : ∑ j ∈ s, f j = 0 := (mem_filter.mp (mem_product.mp hf).1).2
  have hg' : ∑ j ∈ s, g j = 0 := (mem_filter.mp (mem_product.mp hg).1).2
  rw [sum_erase_eq_sub hi,sum_erase_eq_sub hi,hf',hg',zero_sub,zero_sub,neg_inj] at hs
  exact Prod.ext (funext fun j ↦ by by_cases hj : j=i; exact hj.symm ▸ hs; exact hh j hj)
    (by simpa [update] using congrFun h i)

theorem half {s : Finset I} (hs : s.card = k) :
    Fintype.card (I → Label k) ≤ 2*(univ.filter fun f : I → Label k ↦ Free f s).card := by
  let T := s.powerset.erase ∅
  let N := Fintype.card (I → Label k)
  let bad := univ.filter (fun f : I → Label k ↦ ¬ Free f s)
  have he : bad ⊆ T.biUnion (zeroSums k) := by
    intro f hf
    have hh := (mem_filter.mp hf).2
    unfold Free at hh
    push Not at hh
    obtain ⟨a,ha,he,hn⟩ := hh
    exact mem_biUnion.mpr ⟨a,mem_erase.mpr ⟨hn.ne_empty,mem_powerset.mpr ha⟩,
      mem_filter.mpr ⟨mem_univ _,he⟩⟩
  have ht : T.card ≤ 2^k := (card_le_card (erase_subset ..)).trans_eq (by rw [card_powerset,hs])
  have hb : bad.card * 2^(k+1) ≤ 2^k * N := by
    refine (Nat.mul_le_mul_right _ ((card_le_card he).trans card_biUnion_le)).trans ?_
    rw [sum_mul]
    refine (sum_le_sum (g := fun _ ↦ N) (fun a ha ↦
      zero_bound (nonempty_iff_ne_empty.mpr (mem_erase.mp ha).1) k)).trans ?_
    simpa only [sum_const,smul_eq_mul] using Nat.mul_le_mul_right N ht
  have hd : 2*bad.card ≤ N := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^k by positivity)
    rw [pow_succ] at hb
    convert hb using 1
    ring
  have hu := card_filter_add_card_filter_not (s := (univ : Finset (I → Label k))) (fun f ↦ Free f s)
  rw [card_univ] at hu
  unfold N bad at hd
  omega


end TruthMines.Cancellative.Density
