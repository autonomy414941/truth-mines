module

public import TruthMines.CycleLibrary.Local

/-!
# Two observers after a pulse race
-/

@[expose] public noncomputable section

namespace TruthMines.CycleLibrary

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems SubConsensus
open Core.Distributed.SharedMemory.Config

variable {P I R V D E : Type} {S : Set ℕ} {x y : Run P S I R V D} {i j : I}
  {p q : P} {k m : ℕ} {A W : Finset P} {z z' : Page}

def Only (A : Finset P) (l : List P) := ∀ p ∈ l, p ∈ A

def Dist (A W : Finset P) (x y : Run P S I R V D) : Prop :=
  ∀ l t, Only A l → Only A t → ∀ p ∈ W, ∀ d,
    (x.run l).pc p = .done d → (y.run t).pc p = .done d → False

theorem Only.nil (A : Finset P) : Only A [] := by simp [Only]

theorem Only.cons {l : List P} (h : Only A l) (hp : p ∈ A) : Only A (p::l) := by
  intro j hj; rcases List.mem_cons.mp hj with rfl | e
  · exact hp
  · exact h j e

theorem Dist.rev (h : Dist A W x y) : Dist A W y x := fun l t a b p hp d e f => h t l b a p hp d f e

theorem Dist.left (h : Dist A W x y) (hp : p ∈ A) : Dist A W (x.move p) y :=
  fun l t a b => h (p::l) t (a.cons hp) b

theorem Dist.next (h : Dist A W x y) (hp : p ∈ A) (hq : q ∈ A) : Dist A W (x.move p) (y.move q) :=
  (h.left hp).rev.left hq |>.rev

theorem Dist.reach (h : Dist A W x y) {l t : List P} (hl : Only A l) (ht : Only A t) :
    Dist A W (x.run l) (y.run t) := by
  intro u v hu hv p hp d e f
  refine h (l++u) (t++v) ?_ ?_ p hp d (by rwa [run_append]) (by rwa [run_append])
  · exact fun j hj => (List.mem_append.mp hj).elim (hl j) (hu j)
  · exact fun j hj => (List.mem_append.mp hj).elim (ht j) (hv j)

theorem Dist.same (h : Dist A W x y) (hp : p ∈ W) (ha : p ∈ A) (hx : (x.pc p).Short k)
    (hm : x.mem = y.mem) (he : x.pc p = y.pc p) : False := by
  induction k generalizing x y with
  | zero =>
    cases e : x.pc p with
    | done => exact h [] [] (.nil _) (.nil _) p hp _ e (he.symm.trans e)
    | ask => simp [e,Tree.Short] at hx
  | succ k ih =>
    cases e : x.pc p with
    | done => exact h [] [] (.nil _) (.nil _) p hp _ e (he.symm.trans e)
    | ask c f =>
      have ey := he.symm.trans e
      rw [e] at hx
      apply ih (h.next ha ha)
      · rw [moved e]; simp only [update_self]; exact hx.tail _
      · rw [moved e,moved ey,hm]
      · rw [moved e,moved ey,hm]; simp

def pair (S : Set ℕ) : EqualPower.Pairing (library S) where
  rel x y := EqualPower.paired.rel x.1 y.1 ∧ x.2 = y.2
  advance := by
    rintro ⟨s,u⟩ ⟨t,v⟩ ⟨h,he⟩ a b
    change u = v at he
    subst v
    change Command at a b
    cases a with
    | job => exact .inl ⟨rfl,h,rfl⟩
    | base a =>
      cases b with
      | job => exact .inr (.inl ⟨rfl,h,rfl⟩)
      | base b =>
        rcases EqualPower.paired.advance s t h a b with ⟨ha,la⟩ | ⟨hb,lb⟩ | ⟨ha,hb,lb⟩
        · exact .inl ⟨congrArg (fun r : Letter => (r,false,∅)) ha,la,rfl⟩
        · exact .inr (.inl ⟨congrArg (fun r : Letter => (r,false,∅)) hb,lb,rfl⟩)
        · exact .inr (.inr ⟨congrArg (fun r : Letter => (r,false,∅)) ha,
            congrArg (fun r : Letter => (r,false,∅)) hb,lb,rfl⟩)

theorem Dist.paired [Fintype P] (h : Dist A W x y) (hx : Budget x k)
    (hw : W ⊆ A) (hp : p ∈ W) (hq : q ∈ W) (ne : p ≠ q)
    (hm : EqualPower.Close (pair S) i x.mem y.mem)
    (he : x.pc p = y.pc p) (hf : x.pc q = y.pc q) : False := by
  induction k using Nat.strong_induction_on generalizing x y with
  | h k ih =>
    cases e : x.pc p with
    | done => exact h [] [] (.nil _) (.nil _) p hp _ e (he.symm.trans e)
    | ask c f =>
      cases v : x.pc q with
      | done => exact h [] [] (.nil _) (.nil _) q hq _ v (hf.symm.trans v)
      | ask d g =>
        have e' := he.symm.trans e
        have v' := hf.symm.trans v
        obtain ⟨m,hmk,hh⟩ := hx.step e
        rcases hm.advance p q c d with ⟨eq,a⟩ | ⟨eq,a⟩ | ⟨eq,eq',a⟩
        · refine ih _ hmk (h.next (hw hp) (hw hp)) hh ?_ ?_ ?_
          · rw [moved e,moved e']; exact a
          · rw [moved e,moved e']; simp only [update_self,eq]
          · rw [other ne.symm,other ne.symm,hf]
        · obtain ⟨l,hl,b⟩ := hx.step v
          refine ih _ hl (h.next (hw hq) (hw hq)) b ?_ ?_ ?_
          · rw [moved v,moved v']; exact a
          · rw [other ne,other ne,he]
          · rw [moved v,moved v']; simp only [update_self,eq]
        · have u := (other (x := x) ne.symm).trans v
          have u' := (other (x := y) ne.symm).trans v'
          obtain ⟨l,hl,b⟩ := hh.step u
          refine ih _ (hl.trans hmk) ((h.next (hw hp) (hw hp)).next (hw hq) (hw hq)) b ?_ ?_ ?_
          · rw [moved u,moved u',moved e,moved e']; exact a
          · rw [other ne,other ne,moved e,moved e']; simp only [update_self,eq]
          · rw [moved u,moved u',moved e,moved e']; simp only [update_self,eq']

end TruthMines.CycleLibrary
