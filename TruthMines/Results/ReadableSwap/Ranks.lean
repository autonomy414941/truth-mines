module

public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card

/-!
# Choosing helpers by rank

When cutting a cell, a set of fixed workers can grow by at most
one name. Using increasing ranks lets a cell and its faces summon
distinct helpers without coordinating their choices.
-/

@[expose] public section

namespace TruthMines.Results.ReadableSwap

open Finset

variable {P A : Type} [LinearOrder P] {T U : Finset P} {i j : P} {m n : ℕ}

def rank (T : Finset P) (i : P) := (T.filter (· < i)).card

theorem rank_mono (h : T ⊆ U) (i : P) : rank T i ≤ rank U i :=
  card_le_card (filter_subset_filter _ h)

theorem rank_step (h : U ⊆ insert j T) (i : P) : rank U i ≤ rank T i + 1 := by
  refine le_trans (card_le_card ?_) (card_insert_le j (T.filter (· < i)))
  intro u hu
  obtain ⟨hm,hl⟩ := mem_filter.mp hu
  exact mem_insert.mpr ((mem_insert.mp (h hm)).imp_right fun ht => mem_filter.mpr ⟨ht,hl⟩)

theorem rank_lt (hi : i ∈ T) : rank T i < T.card :=
  card_lt_card ⟨filter_subset _ _,fun h => (lt_irrefl _) (mem_filter.mp (h hi)).2⟩

theorem rank_strict (hi : i ∈ T) (e : i < j) : rank T i < rank T j := by
  apply card_lt_card
  refine ⟨fun l hl => mem_filter.mpr ((mem_filter.mp hl).imp_right fun he => lt_trans he e),
    fun h => ?_⟩
  exact (lt_irrefl i) (mem_filter.mp (h (mem_filter.mpr ⟨hi,e⟩))).2

theorem rank_inj (T : Finset P) : Set.InjOn (rank T) ↑T := by
  intro i hi j hj e
  rcases lt_trichotomy i j with hl|hl|hl
  · exact ((rank_strict hi hl).ne e).elim
  · exact hl
  exact ((rank_strict hj hl).ne e.symm).elim

theorem rank_exists (h : n < T.card) : ∃ i ∈ T, rank T i = n := by
  have he : T.image (rank T) = range T.card := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro a ha
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      exact mem_range.mpr (rank_lt hi)
    rw [card_range,card_image_of_injOn (rank_inj T)]
  exact mem_image.mp (he.symm ▸ (mem_range.mpr h) : n ∈ T.image (rank T))

def band (T : Finset P) (m n : ℕ) := T.filter fun i => m ≤ rank T i ∧ rank T i < n

theorem mem_band : i ∈ band T m n ↔ i ∈ T ∧ m ≤ rank T i ∧ rank T i < n := mem_filter

theorem band_le (T : Finset P) (m n : ℕ) : (band T m n).card ≤ n - m := by
  rw [← Nat.card_Ico]
  exact card_le_card_of_injOn (rank T) (fun _ hi => mem_Ico.mpr (mem_band.mp hi).2)
    ((rank_inj T).mono fun _ hi => (mem_band.mp hi).1)

theorem card_band (h : n ≤ T.card) (m : ℕ) : (band T m n).card = n - m := by
  refine le_antisymm (band_le ..) ?_
  rw [← Nat.card_Ico]
  refine le_trans (card_le_card ?_) (card_image_le (s := band T m n) (f := rank T))
  intro a ha
  obtain ⟨i,hi,he⟩ := rank_exists (lt_of_lt_of_le (mem_Ico.mp ha).2 h)
  exact mem_image.mpr ⟨i,mem_band.mpr ⟨hi,he.symm ▸ mem_Ico.mp ha⟩,he⟩

theorem union_bound {J : Finset A} {f : A → Finset P}
    (h : ∀ a ∈ J, (f a).card ≤ n) : (J.biUnion f).card ≤ J.card * n :=
  card_biUnion_le.trans ((sum_le_sum h).trans_eq (sum_const_nat fun _ _ => rfl))

end TruthMines.Results.ReadableSwap
