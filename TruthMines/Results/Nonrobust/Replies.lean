module

public import TruthMines.Results.Nonrobust.Model

/-!
# Correct replies in the mixed protocol
-/

@[expose] public noncomputable section

namespace TruthMines.Results.Nonrobust

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems
open Core.Distributed.SharedMemory.Config

namespace Mixed
variable {l w : List Actor} {p q a b : Actor} {u : Actor → Bool} {v : Bool → Bool}

theorem published (h : l.count p = 1) (v : Bool → Bool) :
    update (regs v l) p.win (v p.win) = regs v (l ++ [p]) := by
  funext j
  by_cases e : j = p.win
  · subst j
    have hh : ∃ t : Half, (⟨p.win,t⟩ : Actor) ∈ reached (l ++ [p]) 1 :=
      ⟨p.rest,by change p ∈ _; rw [grow,ite_eq_left h]; exact .inl rfl⟩
    rw [update_self]; exact (ite_eq_left hh).symm
  · have ne (t : Half) : (⟨j,t⟩ : Actor) ≠ p := fun g => e (congrArg Actor.win g)
    rw [update_of_ne e]; simp [regs,grow,h,ne]

theorem mark_step {j z t : ℕ} (f : Actor → Label) (k : Kind)
    (hz : j < z) (ht : j < t) (h : l.count p = j)
    (hs : (reached (l ++ [p]) j).Nonempty → a ∈ reached (l ++ [p]) j) :
    applyOp k (.mark p) (entry a (reached l j) (book f (reached l z)) (reached l t)) =
      (entry a (reached (l ++ [p]) j) (book f (reached (l ++ [p]) z))
        (reached (l ++ [p]) t),false,0) := by
  have he : reached (l ++ [p]) j = insert p (reached l j) := by rw [grow,ite_eq_left h]
  have hn : (reached (l ++ [p]) j).Nonempty := by rw [he]; exact ⟨_,.inl rfl⟩
  have old : p ∉ reached l j := by simp [reached,h]
  unfold entry
  rw [ite_eq_left hn,he,grow l p z,grow l p t,ite_eq_right (h ▸ hz.ne : l.count p ≠ z),
    ite_eq_right (h ▸ ht.ne : l.count p ≠ t)]
  split
  · simp [applyOp,old]
  next he' =>
    have e := Set.not_nonempty_iff_eq_empty.mp he'
    have hm (r : ℕ) (hr : j ≤ r) : reached l r = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro q hq; exact he' ⟨q,hr.trans_lt hq⟩
    have eq := hs hn
    rw [he,e] at eq
    obtain rfl : a = p := by simpa using eq
    simp [e,hm z hz.le,hm t ht.le,book,applyOp]

theorem reserve_step {j z t : ℕ} (f : Actor → Label) (k : Kind) (a : Actor)
    (hz : j < z) (ht : z < t) (h : l.count p = z) :
    applyOp k (.reserve p (f p)) (entry a (reached l j) (book f (reached l z)) (reached l t)) =
      (entry a (reached (l ++ [p]) j) (book f (reached (l ++ [p]) z))
        (reached (l ++ [p]) t),offer k a p) := by
  have hn : (reached l j).Nonempty := ⟨p,show j < l.count p by omega⟩
  have old : p ∉ reached l z := by simp [reached,h]
  simp only [entry,grow,h,ite_eq_right hz.ne.symm,ite_eq_right ht.ne,ite_true,ite_eq_left hn,
    applyOp,reserved,ite_eq_right old]
  simp only [book,Set.image_insert_eq]

theorem ask_y (a b : Actor) (h : l.count p = 6) :
    let v := offer .Y b p
    ∃ w, applyOp .Y (.redeem p 0 (offer .X a p).1 v.1) (supplies b l) =
      (supplies b (l ++ [p]),w) ∧ target p v w = face p a.rest.1 b.rest.2.1 := by
  have hn : (reached l 3).Nonempty := ⟨p,show 3 < l.count p by omega⟩
  have old : p ∉ reached l 6 := by simp [reached,h]
  simp [supplies,grow,h,entry,hn,applyOp,old]
  cases e : square p <;> simp [target,offer,answer,e,block,face]

theorem pay_x (h : l.count p = 7) (hs : Firsts l u v a b) :
    applyOp .X (.redeem p (face p a.rest.1 b.rest.2.1) false false) (checks a b l) =
      (checks a b (l ++ [p]),a.win,0) := by
  have hn : (reached l 2).Nonempty := ⟨p,show 2 < l.count p by omega⟩
  have old : p ∉ reached l 7 := by simp [reached,h]
  have hb : 3 < l.count b := hs.source ⟨p,show 3 < l.count p by omega⟩
  have ha : Accept (reached l 2) (book (fun r => block r b.rest.2.1) (reached l 5)) a.rest.1
      p (face p a.rest.1 b.rest.2.1) := by
    refine ⟨(reserved _ _ _).mpr (show 5 < l.count p by omega),b,
      show 2 < l.count b by omega,?_,rfl⟩
    rintro z ⟨r,_,rfl⟩; rfl
  simp [checks,grow,h,entry,hn,applyOp,old,answer,ha]

theorem winner (h : 2 < l.count p) (hs : Firsts l u v a b) : 2 < l.count a :=
  hs.check ⟨p,h⟩

theorem fetch (h : l.count p = 8) (hs : Firsts l u v a b) : regs v l a.win = v a.win := by
  have ha := winner (p := p) (by omega) hs
  exact ite_eq_left ⟨a.rest,show 1 < l.count a by omega⟩

end Mixed

end TruthMines.Results.Nonrobust
