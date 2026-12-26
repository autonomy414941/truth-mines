module

public import TruthMines.Results.CycleLibrary.Parallel

/-!
# Classifying the races which two observers can distinguish
-/

@[expose] public noncomputable section

namespace TruthMines.Results.CycleLibrary

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems SubConsensus
open Core.Distributed.SharedMemory.Config

variable {P I R V D E : Type} {S : Set ℕ} {x y : Run P S I R V D} {i j : I}
  {p q : P} {k m : ℕ} {A W : Finset P} {z z' : Page}

theorem commute (S : Set ℕ) (z : Page) (hz : z ≠ .fresh) (u v : Job) :
    (act S v (act S u z).1).1 = (act S u (act S v z).1).1 := by
  cases z with
  | fresh => contradiction
  | dead => simp [failed]
  | live a m c s =>
    cases u <;> cases v <;>
      simp only [act,failed] <;> split_ifs <;>
      simp [Set.insert_comm] at * <;> grind

def IsMark (o : Command) := ∃ a : Name, o = .job (.mark a)

theorem exchange (S : Set ℕ) (z : Cell) (u v : Command)
    (h : ¬ (z.2 = .fresh ∧ IsMark u)) :
    (pair S).rel (transition S v (transition S u z).1).1
      (transition S u (transition S v z).1).1 ∨ (transition S u z).1 = z := by
  rcases z with ⟨s,t⟩
  cases u with
  | base a =>
    left
    cases v with
    | base b =>
      by_cases ha : State.Silent a
      · by_cases hb : State.Silent b
        · exact ⟨State.outcomes ha hb s,rfl⟩
        · cases b <;> first | exact ⟨.inr rfl,rfl⟩ | exact (hb trivial).elim
      · cases a <;> first | exact ⟨.inr rfl,rfl⟩ | exact (ha trivial).elim
    | job => exact ⟨.inr rfl,rfl⟩
  | job a =>
    cases v with
    | base => exact .inl ⟨.inr rfl,rfl⟩
    | job b =>
      by_cases ht : t = .fresh
      · subst t
        cases a with
        | mark => exact (h ⟨rfl,_,rfl⟩).elim
        | _ => exact .inr rfl
      · exact .inl ⟨.inr rfl,commute S t ht a b⟩

structure Audience (A W : Finset P) : Prop where
  inside : W ⊆ A
  large : 3 < W.card

theorem Audience.two (h : Audience A W) (p q : P) :
    ∃ r ∈ W, ∃ t ∈ W, r ≠ t ∧ r ≠ p ∧ r ≠ q ∧ t ≠ p ∧ t ≠ q := by
  have he : 1 < ((W.erase p).erase q).card := by
    have := h.large
    rw [card_erase_eq_ite,card_erase_eq_ite]
    split_ifs <;> omega
  obtain ⟨r,hr,t,ht,ne⟩ := one_lt_card.mp he
  simp only [mem_erase] at hr ht
  exact ⟨r,hr.2.2,t,ht.2.2,ne,hr.2.1,hr.1,ht.2.1,ht.1⟩

variable [Fintype P]
variable {c d : Request P S I R V} {f : c.Result → Words P S I R V D} {g : d.Result → Words P S I R V D}

omit [Fintype P] in
theorem contention (h : Audience A W) (hx : x.Bound k)
    (hp : x.pc p = .ask c f) (hq : x.pc q = .ask d g) (pa : p ∈ A) (qa : q ∈ A) (ne : p ≠ q)
    (bad : Dist A W (x.move p) (x.move q)) :
    c.genuine p ∧ d.genuine q ∧ c.target = d.target ∧ c.target ≠ none := by
  have hp' := (other (x := x) ne).trans hp
  have hq' := (other (x := x) ne.symm).trans hq
  obtain ⟨r,hr,_,_,_,rp,rq,_⟩ := h.two p q
  rcases Call.classify x.mem p c q d with w | w | ⟨w,_⟩ | v
  · refine ((bad.left qa).same hr (h.inside hr) ((hx.next p).next q r) ?_ ?_).elim
    · rw [moved hq',moved hq,moved hp]; exact congrArg Prod.fst w
    · rw [other rq,other rp,other rq]
  · refine ((bad.rev.left pa).same hr (h.inside hr) ((hx.next q).next p r) ?_ ?_).elim
    · rw [moved hp',moved hp,moved hq]; exact congrArg Prod.fst w
    · rw [other rp,other rq,other rp]
  · refine ((bad.next qa pa).same hr (h.inside hr) ((hx.next p).next q r) ?_ ?_).elim
    · rw [moved hq',moved hp',moved hq,moved hp]; exact w
    · rw [other rq,other rp,other rp,other rq]
  · exact v

theorem only_marks {a b : Command} {f g : Output → Words P S I R V D}
    (h : Audience A W) (hx : x.Bound k)
    (hp : x.pc p = .ask (.use i a) f) (hq : x.pc q = .ask (.use i b) g)
    (pa : p ∈ A) (qa : q ∈ A) (ne : p ≠ q)
    (bad : Dist A W (x.move p) (x.move q)) : get x i = .fresh ∧ IsMark a := by
  by_contra ht
  have hp' := (other (x := x) ne).trans hp
  have hq' := (other (x := x) ne.symm).trans hq
  obtain ⟨r,hr,t,hv,rt,rp,rq,tp,tq⟩ := h.two p q
  rcases exchange S (x.mem.cells i) a b ht with w | w
  · obtain ⟨m,hm⟩ := budget ((hx.next p).next q)
    refine (bad.next qa pa).paired (i := i) hm h.inside hr hv rt ?_ ?_ ?_
    · rw [moved hq',moved hp',moved hp,moved hq]
      refine ⟨rfl,rfl,fun j e => ?_,?_⟩
      · simp only [Call.eval,update_of_ne e]
      · simp only [Call.eval,update_self]; exact w
    · rw [other rq,other rp,other rp,other rq]
    · rw [other tq,other tp,other tp,other tq]
  · refine (bad.left qa).same hr (h.inside hr) ((hx.next p).next q r) ?_ ?_
    · rw [moved hq',moved hq,moved hp]
      simp only [Call.eval,kit,EqualPower.kit,library,w,update_eq_self]
    · rw [other rq,other rp,other rq]

end TruthMines.Results.CycleLibrary
