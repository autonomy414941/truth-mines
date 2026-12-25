module

public import TruthMines.Results.Nonrobust.Reserve

/-!
# After one uninformative payment too few replies remain
-/

@[expose] public noncomputable section

namespace TruthMines.Results.Nonrobust

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems
open Core.Distributed.SharedMemory.Config

variable {I R V : Type} {x y : Run .X I R V} {i : I} {p q : Actor}
  {n : ℕ} {a b r : Actor} {m s : Marks} {c : Book} {d : Bool} {u : Label}

theorem offer_x (h : a.rest.1 = b.rest.1) (r : Actor) : offer .X a r = offer .X b r := by
  cases hq : square r <;> simp [offer,h,hq]

def credit (s : Marks) : Finset Actor := univ.filter (fun v => v ∉ s)

inductive PayBudget (a b : Actor) : State → State → ℕ → Prop
  | lost : PayBudget a b .broken .broken 0
  | live (m : Marks) (c : Book) (s : Marks) :
    PayBudget a b (.live a m c s) (.live b m c s) (credit s).card

theorem charges (h : a.rest.1 = b.rest.1) : Budgeted .X (PayBudget a b) := by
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
      · exact ⟨_,le_rfl,.live _ _ _,fun hn => (hn (offer_x h r)).elim⟩
    | redeem r u d k =>
      simp only [applyOp]
      split
      · exact ⟨0,Nat.zero_le _,.lost,fun hn => (hn rfl).elim⟩
      next hr =>
        have hs : credit (insert r s) ⊂ credit s := by
          refine ⟨fun i hi => ?_,fun hn => ?_⟩
          · simp [credit] at hi ⊢; exact hi.2
          · have := hn (show r ∈ credit s by simp [credit,hr])
            simp [credit] at this
        exact ⟨_,(card_lt_card hs).le,.live _ _ _,fun _ => card_lt_card hs⟩

theorem unpaid (hx : x.Bound n) (he : a.rest.1 = b.rest.1) (r : Actor) (c : Book) :
    ¬ Apart (put x i (.live a Set.univ c {r})) (put x i (.live b Set.univ c {r})) := by
  refine silent_all (charges he) hx (.live _ _ _) ?_
  rw [← card_univ]
  apply card_lt_card
  exact ⟨subset_univ _,fun h => by have := h (mem_univ r); simp [credit] at this⟩

namespace Verify

abbrev here (a : Actor) (c : Book) := State.live a Set.univ c ∅

def Gap (x : Run .X I R V) (i : I) (d : Bool) (c : Book) : Prop :=
  ∀ a b : Actor, a.win = false → b.win = true → a.rest.1 = d → b.rest.1 = d →
    Apart (put x i (here a c)) (put x i (here b c))

theorem Gap.bad (h : Gap x i d c) :
    Apart (put x i (here (name false d 0) c)) (put x i (here (name true d 0) c)) :=
  h _ _ rfl rfl rfl rfl

theorem Gap.active (h : Gap x i d c) (p : Actor) :
    ∃ g f, x.pc p = .ask g f := by
  cases e : x.pc p with
  | ask g f => exact ⟨g,f,rfl⟩
  | done b => exact (h.bad b ⟨[],p,e⟩ ⟨[],p,e⟩).elim

theorem Gap.mark (h : Gap x i d c) (hx : x.Bound n)
    {f : Reply → Words .X I R V} (hp : x.pc p = .ask (.use i (.mark a)) f) : False := by
  have bad := h.bad.next p p
  have ht := (show (put x i (here (name false d 0) c)).Bound n from hx).next p
  rw [put_moved hp] at ht
  rw [put_moved hp,put_moved hp] at bad
  simp only [applyOp,Set.mem_univ,ite_true,fail] at ht bad
  exact bad.not_same (p := p) ht rfl rfl

theorem Gap.reserve (h : Gap x i d c) (hx : x.Bound n)
    {f : Reply → Words .X I R V} (hp : x.pc p = .ask (.use i (.reserve r u)) f) :
    ¬ Reserved c r := by
  intro hr
  have bad := h.bad.next p p
  have ht := (show (put x i (here (name false d 0) c)).Bound n from hx).next p
  rw [put_moved hp] at ht
  rw [put_moved hp,put_moved hp] at bad
  simp only [applyOp,ite_eq_left hr,fail] at ht bad
  exact bad.not_same (p := p) ht rfl rfl

theorem Gap.valid (h : Gap x i d c) (hx : x.Bound n)
    {f : Reply → Words .X I R V} {j k : Bool}
    (hp : x.pc p = .ask (.use i (.redeem r u j k)) f) :
    Accept Set.univ c d r u := by
  by_contra hn
  have bad := h.bad.next p p
  have ht := (show (put x i (here (name false d 0) c)).Bound n from hx).next p
  rw [put_moved hp] at ht
  rw [put_moved hp,put_moved hp] at bad
  simp only [applyOp,Set.notMem_empty,ite_false,answer,name,hn] at ht bad
  rw [show insert r (∅ : Set Actor) = {r} by ext; simp] at bad
  exact unpaid (x := {x with pc := update x.pc p (f (false,0))}) (n := n) (i := i)
    (a := name false d 0) (b := name true d 0) ht rfl r c bad

end Verify

end TruthMines.Results.Nonrobust
