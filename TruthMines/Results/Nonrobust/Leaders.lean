module

public import TruthMines.Results.Nonrobust.Mixed

/-!
# First votes and first marks on every prefix of a schedule
-/

@[expose] public noncomputable section

namespace TruthMines.Results.Nonrobust

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems
open Core.Distributed.SharedMemory.Config

namespace Mixed
variable {l w : List Actor} {p q a b : Actor} {u : Actor → Bool} {v : Bool → Bool}

def reached (l : List Actor) (j : ℕ) : Marks := {p | j < l.count p}

def voters (l : List Actor) (b : Bool) : Set Half := {h | (⟨b,h⟩ : Actor) ∈ reached l 0}

theorem leader (l : List Actor) (j : ℕ) (S : Marks) (hs : S.Nonempty) :
    ∃ a ∈ S, ∀ w : List Actor, w <+: l → (∃ p ∈ S, p ∈ reached w j) → a ∈ reached w j := by
  by_cases h : ∃ n : ℕ, ∃ t : List Actor, t <+: l ∧ t.length = n ∧ ∃ p ∈ S, p ∈ reached t j
  · obtain ⟨t,ht,he,p,hp,hj⟩ := Nat.find_spec h
    refine ⟨p,hp,fun w hw hr => ?_⟩
    have le : t.length ≤ w.length := he.le.trans (Nat.find_min' h ⟨w,hw,rfl,hr⟩)
    have htw : t <+: w := by
      rcases List.prefix_or_prefix_of_prefix ht hw with e | e
      · exact e
      rw [e.eq_of_length (le.antisymm e.length_le).symm]
    exact lt_of_lt_of_le (show j < t.count p from hj) (htw.count_le p)
  · obtain ⟨p,hp⟩ := hs
    exact ⟨p,hp,fun w hw hr => (h ⟨_,w,hw,rfl,hr⟩).elim⟩

structure Firsts (l : List Actor) (u : Actor → Bool) (v : Bool → Bool) (a b : Actor) : Prop where
  vote : ∀ i, (voters l i).Nonempty → ∃ j ∈ voters l i, u ⟨i,j⟩ = v i
  check : (reached l 2).Nonempty → a ∈ reached l 2
  source : (reached l 3).Nonempty → b ∈ reached l 3

theorem predict (l : List Actor) (u : Actor → Bool) :
    ∃ v a b, ∀ w : List Actor, w <+: l → Firsts w u v a b := by
  choose p hp h using fun i : Bool => leader l 0 {p | p.win = i} ⟨name i false 0,rfl⟩
  obtain ⟨a,_,ha⟩ := leader l 2 Set.univ ⟨normal,trivial⟩
  obtain ⟨b,_,hb⟩ := leader l 3 Set.univ ⟨normal,trivial⟩
  refine ⟨fun i => u (p i),a,b,fun w hw => ⟨?_,?_,?_⟩⟩
  · rintro i ⟨j,hj⟩
    have he : (⟨i,(p i).rest⟩ : Actor) = p i := by
      exact congrArg (fun w : Bool => Actor.mk w (p i).rest) (show (p i).win = i from hp i).symm
    refine ⟨(p i).rest,?_,congrArg u he⟩
    change (⟨i,(p i).rest⟩ : Actor) ∈ reached w 0
    rw [he]; exact h i w hw ⟨⟨i,j⟩,rfl,hj⟩
  · rintro ⟨p,hp⟩; exact ha w hw ⟨p,trivial,hp⟩
  · rintro ⟨p,hp⟩; exact hb w hw ⟨p,trivial,hp⟩

theorem more (l : List Actor) (p : Actor) :
    (l ++ [p]).count p = l.count p + 1 := by simp

theorem stays (l : List Actor) {p q : Actor} (ne : q ≠ p) :
    (l ++ [p]).count q = l.count q := by simp [Ne.symm ne]

theorem grow (l : List Actor) (p : Actor) (j : ℕ) :
    reached (l ++ [p]) j =
      if l.count p = j then insert p (reached l j) else reached l j := by
  ext q
  split <;> by_cases he : q = p
  all_goals first
    | subst q; simp [reached]; omega
    | simp only [reached,Set.mem_ofPred,stays l he,Set.mem_insert_iff,he,false_or]

theorem turnout (l : List Actor) (p : Actor) (i : Bool) :
    voters (l ++ [p]) i =
      if l.count p = 0 ∧ i = p.win then insert p.rest (voters l i) else voters l i := by
  ext j
  have he : (⟨i,j⟩ : Actor) = p ↔ i = p.win ∧ j = p.rest := by cases p; simp
  simp only [voters,Set.mem_ofPred,grow]
  split_ifs <;> simp only [Set.mem_insert_iff,Set.mem_ofPred,he] <;> tauto

end Mixed

end TruthMines.Results.Nonrobust
