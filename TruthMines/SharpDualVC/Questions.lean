module

public import TruthMines.SharpDualVC.Radon
import Mathlib.Data.Fintype.EquivFin

/-!
# Sharp dual VC dimension and Radon number for extremal classes

The extremal-class parts of Open Questions 2 and 3 of Chase, Chornomaz,
Hanneke, Moran and Yehudayoff, *Dual VC Dimension Obstructs Sample
Compression by Embeddings*, COLT 2024, pp. 6 and 8 of the conference PDF.

Take all cuts of `2*d + 1` points in any order. Run the chain construction
on their smaller sides, orienting each output back to the original cut.
-/

@[expose] public section

namespace TruthMines.SharpDualVC

open Finset

variable {n d : ℕ} (e : Finset (Fin (2 * d + 1)) ≃ Fin n)

/-- Use the smaller side of each cut as its test set. -/
private def smallSide (i : Fin n) : Finset (Fin (2 * d + 1)) :=
  if (e.symm i).card ≤ d then e.symm i else (e.symm i)ᶜ

private def direct : Finset (Fin n) :=
  univ.filter fun i => (e.symm i).card ≤ d

private theorem smallSide_card (i : Fin n) : (smallSide e i).card ≤ d := by
  unfold smallSide
  split
  · assumption
  · rw [card_compl, Fintype.card_fin]
    omega

private def constantRow (B : Finset (Fin (2 * d + 1))) :=
  write (smallSide e) (direct e) (fun _ => B)

private theorem constantRow_mem {B : Finset (Fin (2 * d + 1))} (h : B.Nonempty) :
    constantRow e B ∈ chainClass (smallSide e) (direct e) :=
  write_mem _ _ _ (fun _ _ _ => le_rfl) (fun _ => h)

private theorem singleton_label (p : Fin (2 * d + 1)) (B : Finset (Fin (2 * d + 1))) :
    e B ∈ constantRow e {p} ↔ p ∈ B := by
  by_cases h : B.card ≤ d <;> simp [constantRow, write, smallSide, direct, h]

/-- Every subset of the singleton rows is realized by a column. -/
private theorem dual_lower :
    2 * d + 1 ≤ (dual (chainClass (smallSide e) (direct e))).vcDim := by
  let f (p : Fin (2 * d + 1)) := constantRow e {p}
  have hinj : Function.Injective f := by
    intro p q he
    have h : e {p} ∈ f q := he ▸ (singleton_label e p {p}).mpr (mem_singleton_self _)
    exact (mem_singleton.mp ((singleton_label e q {p}).mp h)).symm
  have hc : (univ.image f).card = 2 * d + 1 := by
    rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  apply le_trans hc.ge
  apply Shatters.card_le_vcDim
  intro T ht
  let B := univ.filter fun p => f p ∈ T
  let C := chainClass (smallSide e) (direct e)
  refine ⟨C.filter (fun r => e B ∈ r), mem_image.mpr ⟨e B, mem_univ _, rfl⟩, ?_⟩
  ext r
  by_cases hr : r ∈ univ.image f
  · obtain ⟨p, _, rfl⟩ := mem_image.mp hr
    have hp : f p ∈ C := constantRow_mem e (singleton_nonempty p)
    have hlabel : e B ∈ f p ↔ p ∈ B := singleton_label e p B
    rw [mem_inter, mem_filter, hlabel]
    simp [B, hp]
  · simp [hr, show r ∉ T from fun h => hr (ht h)]

/-- On a set of `d+1` points omit one point in turn, reserving a fixed
point so that every desired labeling has a nonempty constant chain. -/
private theorem primal_lower : d ≤ (chainClass (smallSide e) (direct e)).vcDim := by
  obtain ⟨U, _, hu⟩ := exists_subset_card_eq
    (show d + 1 ≤ (univ : Finset (Fin (2 * d + 1))).card by simp; omega)
  obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < U.card)
  let f (p : Fin (2 * d + 1)) := e (U.erase p)
  have hinj : Set.InjOn f ↑(U.erase a) := by
    intro p hp q _ he
    have he' : U.erase p = U.erase q := e.injective he
    by_contra hn
    have h : p ∈ U.erase q := mem_erase.mpr ⟨hn, (mem_erase.mp hp).2⟩
    rw [← he'] at h
    exact notMem_erase _ _ h
  have hc : ((U.erase a).image f).card = d := by
    rw [card_image_of_injOn hinj, card_erase_of_mem ha, hu, Nat.add_sub_cancel]
  apply le_trans hc.ge
  apply Shatters.card_le_vcDim
  intro T ht
  let B := U.filter fun p => p = a ∨ f p ∉ T
  have hb : B.Nonempty := ⟨a, mem_filter.mpr ⟨ha, .inl rfl⟩⟩
  refine ⟨_, constantRow_mem e hb, ?_⟩
  ext i
  by_cases hi : i ∈ (U.erase a).image f
  · obtain ⟨p, hp, rfl⟩ := mem_image.mp hi
    obtain ⟨hne, hpu⟩ := mem_erase.mp hp
    have hle : (U.erase p).card ≤ d := by rw [card_erase_of_mem hpu, hu]; omega
    have hm : f p ∈ constantRow e B ↔ B ⊆ U.erase p := by
      simp [f, constantRow, write, direct, smallSide, hle]
    rw [mem_inter, hm, and_iff_right (mem_image_of_mem f hp)]
    constructor
    · intro h
      by_contra hn
      exact notMem_erase p U (h (mem_filter.mpr ⟨hpu, .inr hn⟩))
    · intro h q hq
      obtain ⟨hqu, hq⟩ := mem_filter.mp hq
      refine mem_erase.mpr ⟨?_, hqu⟩
      rintro rfl
      exact hq.elim hne (fun he => he h)
  · simp [hi, show i ∉ T from fun h => hi (ht h)]

/-- In every dimension a single extremal class attains both upper bounds
from Theorems B and C of Chase et al. (2024). -/
theorem exists_sharp_extremal (d : ℕ) :
    ∃ C : Finset (Finset (Fin (2 ^ (2 * d + 1)))),
      C.card = C.shatterer.card ∧ C.vcDim = d ∧
        (dual C).vcDim = 2 * d + 1 ∧ radonNumber C = 2 * d + 1 := by
  let e : Finset (Fin (2 * d + 1)) ≃ Fin (2 ^ (2 * d + 1)) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_finset, Fintype.card_fin])
  let C := chainClass (smallSide e) (direct e)
  have h₁ : 2 * d + 1 ≤ (dual C).vcDim := dual_lower e
  have h₂ : (dual C).vcDim ≤ radonNumber C := dual_vc_le_radon C
  have h₃ : radonNumber C ≤ 2 * d + 1 :=
    chainClass_radon_le (Nat.pow_pos (by decide)) _ _
  exact ⟨C, chainClass_extremal (Nat.succ_pos _) _ _,
    (chainClass_vc_le (smallSide_card e) _).antisymm (primal_lower e),
    (h₂.trans h₃).antisymm h₁, h₃.antisymm (h₁.trans h₂)⟩

end TruthMines.SharpDualVC
