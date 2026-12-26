module

public import TruthMines.Core.Combinatorics.SimplicialComplex

/-!
# Partitions built from disjoint intervals

An inductive description lets us refine intervals one at a time. We
translate it into the same characteristic-poset partitions used for
Stanley decompositions.
-/

@[expose] public section

namespace TruthMines.Results.HerzogComparison

open Finset Core.Combinatorics

variable {V : Type} {K L : Set (Finset V)} {r s : ℕ}

def box (a b : Finset V) : Set (Finset V) := {u | a ⊆ u ∧ u ⊆ b}

inductive Tiled (r : ℕ) : Set (Finset V) → Prop
  | empty : Tiled r ∅
  | tile (a b : Finset V) (hab : a ⊆ b) (hb : r ≤ b.card) : Tiled r (box a b)
  | join {A B} (hA : Tiled r A) (hB : Tiled r B)
      (hd : ∀ u ∈ A, u ∉ B) : Tiled r (A ∪ B)

theorem Tiled.lower (h : Tiled r K) (hr : s ≤ r) : Tiled s K := by
  induction h with
  | empty => exact .empty
  | tile a b hab hb => exact .tile a b hab (hr.trans hb)
  | join _ _ hd ih jh => exact .join ih jh hd

theorem Tiled.all_boxes {I : Type} [Fintype I] (D : I → Set (Finset V))
    (h : ∀ i, Tiled r (D i)) (hd : ∀ i j, ∀ t ∈ D i, t ∈ D j → i = j) :
    Tiled r {t | ∃ i, t ∈ D i} := by
  classical
  suffices hh : ∀ l : Finset I, Tiled r {t | ∃ i ∈ l, t ∈ D i} by
    simpa using hh univ
  intro l
  induction l using Finset.induction_on with
  | empty =>
    simpa using (Tiled.empty : Tiled r (∅ : Set (Finset V)))
  | @insert i l hi ih =>
    rw [show {t | ∃ j ∈ insert i l, t ∈ D j} = D i ∪ {t | ∃ j ∈ l, t ∈ D j} by
      ext t
      simp only [Set.mem_ofPred, mem_insert, Set.mem_union]
      constructor
      · rintro ⟨j, rfl | hj, ht⟩
        · exact .inl ht
        exact .inr ⟨j, hj, ht⟩
      rintro (ht | ⟨j, hj, ht⟩)
      · exact ⟨i, .inl rfl, ht⟩
      exact ⟨j, .inr hj, ht⟩]
    refine .join (h i) ih ?_
    rintro t ht ⟨j, hj, ht'⟩
    exact hi ((hd i j t ht ht').symm ▸ hj)

theorem Tiled.partition (h : Tiled r K) :
    ∃ P, Partitions K P ∧ ∀ p ∈ P, r ≤ p.2.card := by
  suffices hh : ∃ P, Partitions K P ∧
      ∀ p ∈ P, r ≤ p.2.card ∧ box p.1 p.2 ⊆ K by
    obtain ⟨P, hp, hb⟩ := hh
    exact ⟨P, hp, fun p h => (hb p h).1⟩
  induction h with
  | empty =>
    exact ⟨∅, ⟨fun _ h => h.elim, fun _ h => h.elim⟩, fun _ h => h.elim⟩
  | tile a b hab hb =>
    refine ⟨{(a,b)}, ⟨?_, ?_⟩, ?_⟩
    · rintro p (rfl : p = _)
      exact ⟨⟨Subset.rfl, hab⟩, ⟨hab, Subset.rfl⟩, hab⟩
    · intro t ht
      exact ⟨(a,b), ⟨rfl, ht⟩, fun _ h => h.1⟩
    rintro p (rfl : p = _)
    exact ⟨hb, Set.Subset.rfl⟩
  | @join A B _ _ hd ih jh =>
    obtain ⟨P, hp, hs⟩ := ih
    obtain ⟨Q, hq, ht⟩ := jh
    refine ⟨P ∪ Q, ⟨?_, ?_⟩, ?_⟩
    · rintro p (h | h)
      · obtain ⟨a, b, e⟩ := hp.1 p h
        exact ⟨.inl a, .inl b, e⟩
      obtain ⟨a, b, e⟩ := hq.1 p h
      exact ⟨.inr a, .inr b, e⟩
    · rintro u (hu | hu)
      · obtain ⟨p, ⟨h, e⟩, uniq⟩ := hp.2 u hu
        refine ⟨p, ⟨.inl h, e⟩, ?_⟩
        rintro q ⟨hq' | hq', h'⟩
        · exact uniq _ ⟨hq', h'⟩
        exact (hd u hu ((ht q hq').2 h')).elim
      obtain ⟨p, ⟨h, e⟩, uniq⟩ := hq.2 u hu
      refine ⟨p, ⟨.inr h, e⟩, ?_⟩
      rintro q ⟨hq' | hq', h'⟩
      · exact (hd u ((hs q hq').2 h') hu).elim
      exact uniq _ ⟨hq', h'⟩
    rintro p (h | h)
    · exact ⟨(hs p h).1, fun _ a => .inl ((hs p h).2 a)⟩
    exact ⟨(ht p h).1, fun _ a => .inr ((ht p h).2 a)⟩

end TruthMines.Results.HerzogComparison
