module

public import TruthMines.Results.Nonrobust.Silence

/-!
# Which replies can depend on the first marked name?
-/

@[expose] public noncomputable section

namespace TruthMines.Results.Nonrobust

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems
open Core.Distributed.SharedMemory.Config

variable {K : Kind} {I R V : Type} {x y : Run K I R V} {i j : I} {p q : Actor}
  {n : ℕ} {a b : Actor} {m s : Marks} {c : Book}

def Class : Kind → Actor → Actor → Prop
  | .X, x, y => x.win = y.win
  | .Y, x, y => x.rest.2.1 = y.rest.2.1

def unused (c : Book) : Finset Label := univ.filter (fun t => ¬Reserved c (special t))
def left (s : Marks) : Finset Label := univ.filter (fun t => special t ∉ s)

theorem reserve_cost {r : Actor} (hc : ¬ Reserved c r) (u : Label) :
    (unused (insert (r,u) c)).card ≤ (unused c).card ∧
    (square r ≠ none → (unused (insert (r,u) c)).card < (unused c).card) := by
  have sub : unused (insert (r,u) c) ⊆ unused c := by
    intro i hi; simp [unused] at hi ⊢; exact hi.2
  refine ⟨card_le_card sub,fun h => card_lt_card ⟨sub,?_⟩⟩
  have rr : r = special r.rest.2.1 := by
    by_contra he; exact h (ite_eq_right he)
  intro bad
  have he : r.rest.2.1 ∈ unused c := by simp [unused,← rr,hc]
  have := bad he
  simp [unused,← rr] at this

theorem redeem_cost {r : Actor} (hc : r ∉ s) :
    (left (insert r s)).card ≤ (left s).card ∧
    (square r ≠ none → (left (insert r s)).card < (left s).card) := by
  have sub : left (insert r s) ⊆ left s := by
    intro i hi; simp [left] at hi ⊢; exact hi.2
  refine ⟨card_le_card sub,fun h => card_lt_card ⟨sub,?_⟩⟩
  have rr : r = special r.rest.2.1 := by
    by_contra he; exact h (ite_eq_right he)
  intro bad
  have he : r.rest.2.1 ∈ left s := by simp [left,← rr,hc]
  have := bad he
  simp [left,← rr] at this

inductive PairBudget (a b : Actor) : State → State → ℕ → Prop
  | lost : PairBudget a b .broken .broken 0
  | live (m : Marks) (c : Book) (s : Marks) :
    PairBudget a b (.live a m c s) (.live b m c s) ((unused c).card + (left s).card)

theorem private_cost (h : Class K a b) : Budgeted K (PairBudget a b) := by
  intro z z' n hB o
  cases hB with
  | lost => exact ⟨0,le_rfl,by rw [apply_broken]; exact .lost,fun hn => (hn rfl).elim⟩
  | live m c s =>
    cases o with
    | mark t =>
      simp only [applyOp]
      split
      · exact ⟨0,Nat.zero_le _,.lost,fun hn => (hn rfl).elim⟩
      · exact ⟨_,le_rfl,.live _ _ _,fun hn => (hn rfl).elim⟩
    | reserve r u =>
      simp only [applyOp]
      split
      · exact ⟨0,Nat.zero_le _,.lost,fun hn => (hn rfl).elim⟩
      next hc =>
        obtain ⟨h₁,h₂⟩ := reserve_cost hc u
        refine ⟨_,Nat.add_le_add_right h₁ _,.live _ _ _,fun hn => Nat.add_lt_add_right (h₂ ?_) _⟩
        intro he
        exact hn (offer_regular K he _ _ (by cases K; exact .inr rfl; exact .inl h))
    | redeem r u d k =>
      simp only [applyOp]
      split
      · exact ⟨0,Nat.zero_le _,.lost,fun hn => (hn rfl).elim⟩
      next hc =>
        obtain ⟨h₁,h₂⟩ := redeem_cost hc
        refine ⟨_,Nat.add_le_add_left h₁ _,.live _ _ _,fun hn => Nat.add_lt_add_left (h₂ ?_) _⟩
        intro he
        exact hn (answer_regular K he _ _ (by cases K; exact .inl h; exact .inr rfl) _ _ _ _ _)

abbrev full (a : Actor) : State := .live a Set.univ ∅ ∅

theorem cannot_split (h : Class K a b) (hx : x.Bound n) :
    ¬Apart (put x i (full a)) (put x i (full b)) := by
  apply silent_all (private_cost h) hx (.live _ _ _)
  simpa [unused,left,Reserved,Label] using many

end TruthMines.Results.Nonrobust
