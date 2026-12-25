module

public import TruthMines.Results.LatticeSandglass.Labels

/-!
# Counting concepts by short descriptions

For a concept with nonempty extent and intent, each private
object in the extent must have an active word label in the
intent. Each private attribute likewise requires an active
position label. Only two extra descriptions are needed for
possible empty sides.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.LatticeSandglass

open Finset Concept
open scoped Classical

variable {n : ℕ}

theorem few_above {i : Word n} {c : Model n} (hi : Sum.inl i ∈ c.extent) :
    Fintype.card (Set.Ici c) ≤ 8 := by
  have hh : Set.Ici c ⊆ Set.range (upperCode i) := by
    intro d hd
    exact ⟨_,upper_repr (extent_subset_extent_iff.mpr hd hi)⟩
  refine (Set.card_le_card hh).trans ((Fintype.card_range_le _).trans_eq ?_)
  simp [Fintype.card_set,Color]

theorem few_below {j : Pos n} {c : Model n} (hj : Sum.inl j ∈ c.intent) :
    Fintype.card (Set.Iic c) ≤ 8 := by
  have hh : Set.Iic c ⊆ Set.range (lowerCode j) := by
    intro d hd
    exact ⟨_,lower_repr (intent_subset_intent_iff.mpr hd hj)⟩
  refine (Set.card_le_card hh).trans ((Fintype.card_range_le _).trans_eq ?_)
  simp [Fintype.card_set,Color]

private theorem word_active {c : Model n} {i : Word n} (hi : Sum.inl i ∈ c.extent)
    (ht : c.intent.Nonempty) : i ∈ high c := by
  obtain ⟨y,hy⟩ := ht
  have hh := rel_extent_intent hi hy
  rcases y with v|⟨i',k⟩
  · exact False.elim hh
  have he : i = i' := hh
  subst i'
  exact mem_high.mpr ⟨k,hy⟩

private theorem pos_active {c : Model n} {j : Pos n} (hj : Sum.inl j ∈ c.intent)
    (hs : c.extent.Nonempty) : j ∈ low c := by
  obtain ⟨x,hx⟩ := hs
  have hh := rel_extent_intent hx hj
  rcases x with u|⟨j',l⟩
  · exact False.elim hh
  have he : j' = j := hh
  subst j'
  exact mem_low.mpr ⟨l,hx⟩

private abbrev Description (w : Finset (Word n)) (z : Finset (Pos n)) :=
  (↥w × Set Color) ⊕ (↥z × Set Color) ⊕ Set (Fin n × Color) ⊕ Bool

private def read (w : Finset (Word n)) (z : Finset (Pos n)) :
    Description w z → Model n
  | .inl (i,s) => upperCode i s
  | .inr (.inl (j,s)) => lowerCode j s
  | .inr (.inr (.inl s)) => middleCode s
  | .inr (.inr (.inr false)) => ofObjects (incidence n) ∅
  | .inr (.inr (.inr true)) => ofAttributes (incidence n) ∅

theorem cover (s : Set (Model n)) (w : Finset (Word n)) (z : Finset (Pos n))
    (hw : ∀ c ∈ s, ∀ i, Sum.inl i ∈ c.extent → i ∈ high c → i ∈ w)
    (hz : ∀ c ∈ s, ∀ j, Sum.inl j ∈ c.intent → j ∈ low c → j ∈ z) :
    Fintype.card s ≤ w.card*8 + (z.card*8 + (copies n+2)) := by
  have he : s ⊆ Set.range (read w z) := by
    intro c hc
    rcases c.extent.eq_empty_or_nonempty with ht|ht
    · refine ⟨.inr (.inr (.inr false)),?_⟩
      rw [read,← ht,ofObjects_extent]
    rcases c.intent.eq_empty_or_nonempty with hs|hs
    · refine ⟨.inr (.inr (.inr true)),?_⟩
      rw [read,← hs,ofAttributes_intent]
    by_cases hi : ∃ i, Sum.inl i ∈ c.extent
    · obtain ⟨i,hi⟩ := hi
      have hh := hw c hc i hi (word_active hi hs)
      exact ⟨.inl (⟨i,hh⟩,_),upper_repr hi⟩
    by_cases hj : ∃ j, Sum.inl j ∈ c.intent
    · obtain ⟨j,hj⟩ := hj
      have hh := hz c hc j hj (pos_active hj ht)
      exact ⟨.inr (.inl (⟨j,hh⟩,_)),lower_repr hj⟩
    obtain ⟨v,hv⟩ := middle_repr (c := c) (not_exists.mp hi) (not_exists.mp hj)
    exact ⟨.inr (.inr (.inl v)),hv⟩
  refine (Set.card_le_card he).trans ((Fintype.card_range_le _).trans_eq ?_)
  simp [Description,Fintype.card_set,Color,copies]

theorem total (s : Set (Model n)) :
    Fintype.card s ≤ 3^n * copies n * 8 + (n * copies n * 8 + (copies n+2)) := by
  have hh := cover s univ univ (fun _ _ _ _ _ ↦ mem_univ _) (fun _ _ _ _ _ ↦ mem_univ _)
  simpa [Word,Pos,Color] using hh


end TruthMines.Results.LatticeSandglass
