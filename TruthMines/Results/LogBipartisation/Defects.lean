module

public import Mathlib.Data.Nat.Log
public import TruthMines.Results.LogBipartisation.TerminalCuts

/-!
# Binary assignments and terminal cuts

Both orientations of each edge are stored. Inside a neighborhood of
the monochromatic edges, a cheap assignment on a small vertex set
extends to a cheap assignment on the entire neighborhood.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.LogBipartisation

variable {V : Type*}

def wrong (A : Arcs V) (b : V → Bool) : Arcs V :=
  A.filter fun e => b e.1 = b e.2

def right (A : Arcs V) (b : V → Bool) : Arcs V :=
  A.filter fun e => b e.1 ≠ b e.2

def Budget (A : Arcs V) : Prop :=
  ∀ W : Finset V, ∃ d : V → Bool, 8192 * (wrong (inside A W) d).card ≤ Nat.log 2 W.card

variable {A : Arcs V} {W : Finset V} {b : V → Bool} {e : V × V}

@[simp] lemma mem_wrong : e ∈ wrong A b ↔ e ∈ A ∧ b e.1 = b e.2 := mem_filter

@[simp] lemma mem_right : e ∈ right A b ↔ e ∈ A ∧ b e.1 ≠ b e.2 := mem_filter

lemma SymmetricArcs.right (ha : SymmetricArcs A) (b : V → Bool) :
    SymmetricArcs (LogBipartisation.right A b) := by
  intro u v e
  obtain ⟨he, h⟩ := mem_right.mp e
  exact mem_right.mpr ⟨ha he, Ne.symm h⟩

lemma Budget.inside (ha : Budget A) (W : Finset V) :
    Budget (LogBipartisation.inside A W) := by
  intro Z
  obtain ⟨d, hd⟩ := ha Z
  refine ⟨d, le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) hd⟩
  intro e he
  simp only [mem_wrong, mem_inside] at he ⊢
  exact ⟨⟨he.1.1.1, he.1.2⟩, he.2⟩

private def flip (b : V → Bool) (X : Set V) (v : V) :=
  if v ∈ X then b v else !(b v)

private lemma pay_cut (ha : SymmetricArcs A) (b : V → Bool) (X : Set V) :
    (wrong A (flip b X)).card ≤
      (wrong (wrong A b) (flip b X)).card + 2 * (exits (right A b) X).card := by
  let C := exits (right A b) X
  have sub : wrong A (flip b X) ⊆ wrong (wrong A b) (flip b X) ∪
      (C ∪ C.image Prod.swap) := by
    intro e he
    obtain ⟨he, h⟩ := mem_wrong.mp he
    by_cases h' : b e.1 = b e.2
    · exact mem_union_left _ (mem_wrong.mpr ⟨mem_wrong.mpr ⟨he, h'⟩, h⟩)
    apply mem_union_right
    have hc : e.1 ∈ X ↔ e.2 ∉ X := by
      unfold flip at h
      split_ifs at h <;> simp_all
    by_cases hx : e.1 ∈ X
    · exact mem_union_left _ (mem_exits.mpr ⟨mem_right.mpr ⟨he, h'⟩, hx, hc.mp hx⟩)
    · have hy : e.2 ∈ X := by tauto
      have hh : e.swap ∈ C := mem_exits.mpr ⟨mem_right.mpr ⟨ha he, Ne.symm h'⟩, hy, hx⟩
      exact mem_union_right _ (mem_image.mpr ⟨_, hh, Prod.swap_swap e⟩)
  rw [two_mul]
  exact (card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add_left ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _)) _))

private lemma test_cut (A : Arcs V) (b d : V → Bool) (W : Finset V) :
    exits (inside (right A b) W) {v | d v = b v} ⊆ wrong (inside A W) d := by
  intro e he
  simp only [mem_exits, mem_inside, mem_right, Set.mem_ofPred_eq] at he
  obtain ⟨⟨⟨h, hb⟩, hw⟩, hx, hy⟩ := he
  refine mem_wrong.mpr ⟨mem_inside.mpr ⟨h, hw⟩, ?_⟩
  rw [hx]
  exact (Bool.eq_not_of_ne hb).trans (Bool.eq_not_of_ne hy).symm

lemma extend_assignment [Fintype V] (ha : SymmetricArcs A) (b : V → Bool)
    {r t : ℕ} (hsize : (wrong A b).card ≤ t)
    (hr : ∀ v ∈ endpoints (right A b),
      Near (relation (right A b)) (· ∈ endpoints (wrong A b)) r v) :
    ∃ W : Finset V, W.card ≤ 2*t + 2^(2*t) * (2 * (2 * 4^(r+(t+1)) * t)) ∧
      ∀ d : V → Bool, (wrong (inside A W) d).card < t →
        ∃ c : V → Bool, (wrong A c).card ≤ 3 * (wrong (inside A W) d).card := by
  obtain ⟨W, hw, hcard, test⟩ := terminal_cuts (ha.right b) hr t
  have ht := (endpoints_card _).trans (Nat.mul_le_mul_left 2 hsize)
  refine ⟨W, hcard.trans (Nat.add_le_add ht
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ht))), fun d hd => ?_⟩
  have hcut := card_le_card (test_cut A b d W)
  obtain ⟨X, hx, hX⟩ := test _ (hcut.trans_lt hd)
  have heq : ∀ v ∈ endpoints (wrong A b), flip b X v = d v := by
    intro v hv
    unfold flip
    rw [hx _ hv]
    simp only [Set.mem_ofPred_eq]
    split
    · exact Eq.symm (by assumption)
    · exact (Bool.eq_not_of_ne (by assumption)).symm
  have hsub : wrong (wrong A b) (flip b X) ⊆ wrong (inside A W) d := by
    intro e he
    obtain ⟨he, hd'⟩ := mem_wrong.mp he
    obtain ⟨hu, hv⟩ := in_endpoints he
    rw [heq _ hu, heq _ hv] at hd'
    exact mem_wrong.mpr ⟨mem_inside.mpr ⟨(mem_wrong.mp he).1, hw hu, hw hv⟩, hd'⟩
  exact ⟨flip b X, (pay_cut ha b X).trans
    ((Nat.add_le_add (card_le_card hsub) (Nat.mul_le_mul_left _ (hX.trans hcut))).trans
      (by omega))⟩

end TruthMines.Results.LogBipartisation
