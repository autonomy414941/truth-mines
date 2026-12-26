module

public import TruthMines.Results.HerzogComparison.Frame
public import Mathlib.Data.Fintype.Powerset

/-!
# Large interval tops for nonempty subsets

Split the sites into three equal blocks arranged cyclically. If just
one or two blocks are occupied, one occupied block can be followed by
a free block and then an empty one. If all three are occupied, fix
the last two. In each case the induction bound goes up by at least one.
-/

@[expose] public section

namespace TruthMines.Results.HerzogComparison

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {a b c u : Finset V} {r : ℕ}

private def triple (a b c : Finset V) :=
  {t | t ⊆ a ∪ (b ∪ c) ∧ (t ∩ a).Nonempty ∧ (t ∩ b).Nonempty ∧ (t ∩ c).Nonempty}

private theorem all_three (hd : Disjoint a (b ∪ c)) (h : Tiled r (positive a)) :
    Tiled (r + 1) (triple a b c) := by
  classical
  let I := {d : Finset V // d ⊆ b ∪ c ∧ (d ∩ b).Nonempty ∧ (d ∩ c).Nonempty}
  let D := fun (d : I) => frame a d.val d.val (positive a)
  have he (d : I) (t : Finset V) (ht : t ∈ D d) : t ∩ (b ∪ c) = d.val := by
    refine Subset.antisymm ?_ (subset_inter ht.2.1 d.property.1)
    intro x hx
    obtain ⟨hu, he⟩ := mem_inter.mp hx
    exact (mem_union.mp (ht.1 hu)).resolve_left (disjoint_right.mp hd he)
  rw [show triple a b c = {t | ∃ d : I, t ∈ D d} by
    ext t
    constructor
    · rintro ⟨ht, ha, ⟨x, hx⟩, ⟨y, hy⟩⟩
      obtain ⟨htx, hb⟩ := mem_inter.mp hx
      obtain ⟨hty, hc⟩ := mem_inter.mp hy
      refine ⟨⟨t ∩ (b ∪ c), inter_subset_right,
        ⟨x, mem_inter.mpr ⟨mem_inter.mpr ⟨htx, mem_union_left _ hb⟩, hb⟩⟩,
        ⟨y, mem_inter.mpr ⟨mem_inter.mpr ⟨hty, mem_union_right _ hc⟩, hc⟩⟩⟩,
        ?_, inter_subset_left, inter_subset_right, ha⟩
      intro i hi
      exact mem_union.mpr ((mem_union.mp (ht hi)).imp_right fun h => mem_inter.mpr ⟨hi,h⟩)
    rintro ⟨d, h⟩
    exact ⟨h.1.trans (union_subset_union Subset.rfl d.property.1), h.2.2.2,
      d.property.2.1.mono (inter_subset_inter h.2.1 Subset.rfl),
      d.property.2.2.mono (inter_subset_inter h.2.1 Subset.rfl)⟩]
  apply Tiled.all_boxes D
  · intro d
    have hn : d.val.Nonempty := d.property.2.1.mono inter_subset_left
    exact (h.frame (fun _ h => h.1) (Disjoint.mono_right d.property.1 hd) Subset.rfl).lower
      (Nat.add_le_add_left (card_pos.mpr hn) _)
  exact fun d e t ht hu => Subtype.ext ((he d t ht).symm.trans (he e t hu))

omit [Fintype V] in
private theorem absent (hu : u ⊆ a ∪ b) (hd : Disjoint c (a ∪ b)) : ¬ (u ∩ c).Nonempty := by
  rintro ⟨x,hx⟩
  exact disjoint_left.mp hd (mem_inter.mp hx).2 (hu (mem_inter.mp hx).1)

omit [Fintype V] in
private theorem shrink (hu : u ⊆ a ∪ (b ∪ c)) (hn : ¬ (u ∩ c).Nonempty) : u ⊆ a ∪ b := by
  intro i hi
  rcases mem_union.mp (hu hi) with ha | h
  · exact mem_union_left _ ha
  exact mem_union_right _ ((mem_union.mp h).resolve_right fun hc =>
    hn ⟨i, mem_inter.mpr ⟨hi,hc⟩⟩)

private theorem cycle (hab : Disjoint a b) (hbc : Disjoint b c) (hca : Disjoint c a)
    (ha : a.Nonempty) (hb : b.Nonempty) (hc : c.Nonempty)
    (ta : Tiled r (positive a)) (tb : Tiled r (positive b)) (tc : Tiled r (positive c)) :
    Tiled (r + 1) (positive (a ∪ (b ∪ c))) := by
  have da := disjoint_union_right.mpr ⟨hab, hca.symm⟩
  have db := disjoint_union_right.mpr ⟨hbc, hab.symm⟩
  have dc := disjoint_union_right.mpr ⟨hca, hbc.symm⟩
  have hh : positive (a ∪ (b ∪ c)) =
      strip a b ∪ (strip b c ∪ (strip c a ∪ triple a b c)) := by
    ext t
    constructor
    · rintro ⟨ht, hn⟩
      have h' : t ⊆ b ∪ (c ∪ a) := by rwa [← union_assoc, union_comm _ a]
      have h'' : t ⊆ c ∪ (a ∪ b) := by rwa [union_comm c, union_assoc]
      by_cases h₁ : (t ∩ a).Nonempty
      · by_cases h₃ : (t ∩ c).Nonempty
        · by_cases h₂ : (t ∩ b).Nonempty
          · exact .inr (.inr (.inr ⟨ht,h₁,h₂,h₃⟩))
          exact .inr (.inr (.inl ⟨shrink h'' h₂,h₃⟩))
        exact .inl ⟨shrink ht h₃, h₁⟩
      by_cases h₂ : (t ∩ b).Nonempty
      · exact .inr (.inl ⟨shrink h' h₁,h₂⟩)
      obtain ⟨i, hi⟩ := hn
      have he := (mem_union.mp (shrink h' h₁ hi)).resolve_left fun h => h₂ ⟨i,mem_inter.mpr ⟨hi,h⟩⟩
      exact .inr (.inr (.inl ⟨shrink h'' h₂, i, mem_inter.mpr ⟨hi,he⟩⟩))
    rintro (h | h | h | h)
    · exact ⟨h.1.trans (union_subset_union Subset.rfl subset_union_left),
        h.2.mono inter_subset_left⟩
    · exact ⟨h.1.trans subset_union_right, h.2.mono inter_subset_left⟩
    · exact ⟨h.1.trans (union_subset (subset_union_right.trans subset_union_right)
        subset_union_left), h.2.mono inter_subset_left⟩
    exact ⟨h.1, h.2.1.mono inter_subset_left⟩
  rw [hh]
  refine .join (strip_tiled hab hb ta)
    (.join (strip_tiled hbc hc tb) (.join (strip_tiled hca ha tc) (all_three da ta)
      (fun _ h t => absent h.1 db t.2.2.1)) ?_) ?_
  · rintro t ht (h | h)
    · exact absent h.1 db ht.2
    exact absent ht.1 da h.2.1
  rintro t ht (h | h | h)
  · exact absent h.1 da ht.2
  · exact absent ht.1 dc h.2
  exact absent ht.1 dc h.2.2.2

theorem positive_tiled (s : Finset V) (hs : s.card = 3 ^ r) : Tiled r (positive s) := by
  induction r generalizing s with
  | zero =>
    rw [pow_zero, card_eq_one] at hs
    obtain ⟨v, rfl⟩ := hs
    rw [show positive {v} = box {v} {v} by
      ext t
      constructor
      · rintro ⟨h, ⟨x,hx⟩⟩
        exact ⟨singleton_subset_iff.mpr ((mem_singleton.mp (h hx)) ▸ hx), h⟩
      exact fun h => ⟨h.2, v, h.1 (mem_singleton_self _)⟩]
    exact .tile _ _ Subset.rfl (Nat.zero_le _)
  | succ r ih =>
    rw [pow_succ] at hs
    obtain ⟨a, ha, ea⟩ := exists_subset_card_eq (show 3 ^ r ≤ s.card by omega)
    have ht := card_sdiff_of_subset ha
    obtain ⟨b, hb, eb⟩ := exists_subset_card_eq (show 3 ^ r ≤ (s \ a).card by omega)
    let c := (s \ a) \ b
    have ec : c.card = 3 ^ r := by
      unfold c
      rw [card_sdiff_of_subset hb]
      omega
    have hp : 0 < 3 ^ r := Nat.pow_pos (by decide)
    have he : b ∪ c = s \ a := union_sdiff_of_subset hb
    have hd : Disjoint a (b ∪ c) := by rw [he]; exact disjoint_sdiff
    have hs' : a ∪ (b ∪ c) = s := by rw [he, union_sdiff_of_subset ha]
    rw [← hs']
    obtain ⟨dab, dac⟩ := disjoint_union_right.mp hd
    exact cycle dab disjoint_sdiff dac.symm (card_pos.mp (by omega))
      (card_pos.mp (by omega)) (card_pos.mp (by omega)) (ih _ ea) (ih _ eb) (ih _ ec)

end TruthMines.Results.HerzogComparison
