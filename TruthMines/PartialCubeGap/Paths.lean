module

public import Mathlib.Combinatorics.SetFamily.Shatter
public import Mathlib.Data.Finset.Max

/-!
# Shortest paths in a binary class

An elementary move changes one coordinate on which the endpoints differ.
To check that a subgraph is isometric it suffices to find such a move
at either endpoint of each pair. The resulting paths are given with
their exact Hamming lengths.
-/

@[expose] public section

namespace TruthMines.PartialCubeGap

open Finset
open scoped symmDiff

variable {X : Type} [DecidableEq X] {C : Finset (Finset X)} {x y : Finset X}

def Move (C : Finset (Finset X)) (x y : Finset X) : Prop :=
  (∃ i ∈ x, i ∉ y ∧ x.erase i ∈ C) ∨ (∃ i ∈ y, i ∉ x ∧ insert i x ∈ C)

def Steps (C : Finset (Finset X)) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → Move C x y

/-- The subgraph induced by C in the Hamming cube is isometric. -/
def Isometric (C : Finset (Finset X)) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ∃ w : ℕ → Finset X,
    w 0 = x ∧ w (x ∆ y).card = y ∧
    (∀ i ≤ (x ∆ y).card, w i ∈ C) ∧
    ∀ i < (x ∆ y).card, (w i ∆ w (i + 1)).card = 1

private theorem next (hx : x ∈ C) (h : Move C x y) :
    ∃ z ∈ C, (x ∆ z).card = 1 ∧ Move C z x ∧ ∃ i ∈ x ∆ y, z ∆ y = (x ∆ y).erase i := by
  rcases h with ⟨i, hi, hn, hm⟩ | ⟨i, hi, hn, hm⟩
  · refine ⟨_, hm, card_eq_one.mpr ⟨i, ?_⟩,
      .inr ⟨i, hi, notMem_erase i _, by rwa [insert_erase hi]⟩, i, mem_symmDiff.mpr (.inl ⟨hi,hn⟩), ?_⟩
    · ext j
      by_cases he : j = i
      · simp [he, mem_symmDiff, hi]
      simp [mem_symmDiff, he]
    ext j
    by_cases he : j = i
    · simp [he, mem_symmDiff, hn]
    simp [mem_symmDiff, he]
  refine ⟨_, hm, card_eq_one.mpr ⟨i, ?_⟩,
    .inl ⟨i, mem_insert_self .., hn, by rwa [erase_insert hn]⟩, i, mem_symmDiff.mpr (.inr ⟨hi,hn⟩), ?_⟩
  · ext j
    by_cases he : j = i
    · simp [he, mem_symmDiff, hn]
    simp [mem_symmDiff, he]
  ext j
  by_cases he : j = i
  · simp [he, mem_symmDiff, hi]
  simp [mem_symmDiff, he]

private theorem move_mono {z : Finset X} (h : Move C x z) (hs : x ∆ z ⊆ x ∆ y) :
    Move C x y := by
  rcases h with ⟨i, hi, hn, hm⟩ | ⟨i, hi, hn, hm⟩
  · have hh := mem_symmDiff.mp (hs (mem_symmDiff.mpr (.inl ⟨hi,hn⟩)))
    exact .inl ⟨i, hi, (hh.resolve_right (fun h => h.2 hi)).2, hm⟩
  have hh := mem_symmDiff.mp (hs (mem_symmDiff.mpr (.inr ⟨hi,hn⟩)))
  exact .inr ⟨i, (hh.resolve_left (fun h => hn h.1)).1, hn, hm⟩

theorem steps_of_either (h : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → Move C x y ∨ Move C y x) :
    Steps C := by
  intro x hx y hy hn
  generalize he : (x ∆ y).card = d
  induction d using Nat.strong_induction_on generalizing y with
  | h d ih =>
    rcases h x hx y hy hn with hm | hm
    · exact hm
    obtain ⟨z, hz, -, hr, i, hi, he'⟩ := next hy hm
    rw [symmDiff_comm y] at hi
    rw [symmDiff_comm z, symmDiff_comm y] at he'
    by_cases hxz : x = z
    · exact hxz.symm ▸ hr
    have hl : (x ∆ z).card < d := by rw [he', ← he]; exact card_erase_lt_of_mem hi
    exact move_mono (ih _ hl z hz hxz rfl) (he' ▸ erase_subset _ _)

theorem Steps.isometric (hc : Steps C) : Isometric C := by
  intro x hx y hy
  generalize he : (x ∆ y).card = d
  induction d generalizing x with
  | zero =>
    have hxy := symmDiff_eq_empty.mp (card_eq_zero.mp he)
    exact ⟨fun _ => x, rfl, hxy, fun _ _ => hx, by simp⟩
  | succ d ih =>
    have hn : x ≠ y := symmDiff_nonempty.mp (card_pos.mp (he ▸ Nat.succ_pos d))
    obtain ⟨z,hz,hd,-,i,hi,he'⟩ := next hx (hc x hx y hy hn)
    have hl := card_erase_add_one hi
    rw [← he', he] at hl
    obtain ⟨w, hw, hw', hmem, hedge⟩ := ih z hz (Nat.succ.inj hl)
    let v : ℕ → Finset X | 0 => x | n+1 => w n
    refine ⟨v, rfl, hw', ?_, ?_⟩
    · rintro (_|i) hi
      · exact hx
      exact hmem i (Nat.le_of_succ_le_succ hi)
    rintro (_|i) hi
    · change (x ∆ w 0).card = 1
      rwa [hw]
    exact hedge i (Nat.lt_of_succ_lt_succ hi)

end TruthMines.PartialCubeGap
