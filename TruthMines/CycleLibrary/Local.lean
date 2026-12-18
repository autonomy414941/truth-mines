module

public import TruthMines.CycleLibrary.Tables

/-!
# Changing the page at one address
-/

@[expose] public noncomputable section

namespace TruthMines.CycleLibrary

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems SubConsensus
open Core.Distributed.SharedMemory.Config

abbrev Run (P : Type) (S : Set ℕ) (I R V D : Type) := Config P (kit S I R V) D
abbrev Words (P : Type) (S : Set ℕ) (I R V D : Type) := Tree P (kit S I R V) D
abbrev Request (P : Type) (S : Set ℕ) (I R V : Type) := Call P (kit S I R V)

variable {P I R V D E : Type} {S : Set ℕ} {x y : Run P S I R V D} {i j : I}
  {p q : P} {k m : ℕ} {A W : Finset P} {z z' : Page}

def get (x : Run P S I R V D) (i : I) : Page := (x.mem.cells i).2

def put (x : Run P S I R V D) (i : I) (z : Page) : Run P S I R V D :=
  ⟨{x.mem with cells := update x.mem.cells i ((x.mem.cells i).1,z)},x.pc⟩

@[simp] theorem get_put (x : Run P S I R V D) (i : I) (z : Page) : get (put x i z) i = z := by
  simp only [get,put,update_self]

@[simp] theorem put_get (x : Run P S I R V D) (i : I) : put x i (get x i) = x := by
  simp [get,put]

@[simp] theorem put_put (x : Run P S I R V D) (i : I) (z z' : Page) :
    put (put x i z) i z' = put x i z' := by
  simp only [put,kit,EqualPower.kit,library,update_self,update_idem]

@[simp] theorem put_pc (x : Run P S I R V D) (i : I) (z : Page) :
    (put x i z).pc = x.pc := rfl

def change (x : Run P S I R V D) (p : P) (w : Words P S I R V D) : Run P S I R V D :=
  {x with pc := update x.pc p w}

theorem put_moved {o : Job} {f : Output → Words P S I R V D}
    (h : x.pc p = .ask (.use i (.job o)) f) (z : Page) :
    (put x i z).move p =
      put (change x p (f (0,(act S o z).2))) i (act S o z).1 := by
  rw [moved (show (put x i z).pc p = _ from h)]
  simp only [Call.eval,put,change,kit,EqualPower.kit,library,transition,update_self,update_idem]

def Touch (i : I) (g : Request P S I R V) : Prop := ∃ o, g = .use i (.job o)

theorem put_other {g : Request P S I R V} {f : g.Result → Words P S I R V D}
    (h : x.pc p = .ask g f) (hn : ¬Touch i g) (z : Page) :
    (put x i z).move p = put (x.move p) i z := by
  rw [moved (show (put x i z).pc p = _ from h),moved h]
  cases g with
  | read | write => rfl
  | post e v => simp only [Call.eval]; split <;> rfl
  | use j o =>
    by_cases ne : j = i
    · subst j
      change Command at o
      cases o with
      | job o => exact (hn ⟨o,rfl⟩).elim
      | base u =>
        simp only [put,Call.eval,kit,EqualPower.kit,library,transition,update_self,update_idem]
    · simp only [put,Call.eval,kit,EqualPower.kit,library,update_of_ne ne,
        update_of_ne (Ne.symm ne),update_comm (Ne.symm ne)]

def Budget [Fintype P] (x : Run P S I R V D) (k : ℕ) :=
  ∃ r : P → ℕ, (∑ p, r p) = k ∧ ∀ p, (x.pc p).Short (r p)

variable [Fintype P]

theorem budget (h : x.Bound k) : ∃ m, Budget x m := ⟨_,fun _ => k,rfl,h⟩

theorem Budget.bound (h : Budget x k) : x.Bound k := by
  obtain ⟨r,rfl,hr⟩ := h
  exact fun p => (hr p).mono (single_le_sum (f := r) (fun _ _ => Nat.zero_le _) (mem_univ p))

theorem Budget.shrink {c : Request P S I R V} {f : c.Result → Words P S I R V D}
    (h : Budget x k) (hp : x.pc p = .ask c f) (a : c.Result) :
    ∃ m < k, Budget (change x p (f a)) m := by
  obtain ⟨r,rfl,hr⟩ := h
  have hh := hr p
  rw [hp] at hh
  obtain ⟨v,hv,ht⟩ := hh
  let t := update r p v
  refine ⟨∑ j, t j,?_,t,rfl,?_⟩
  · apply sum_lt_sum
    · intro i _
      by_cases e : i = p
      · subst i; simpa [t] using hv.le
      · exact le_of_eq (update_of_ne e _ _)
    · exact ⟨p,mem_univ p,by simpa [t] using hv⟩
  · intro j
    by_cases e : j = p
    · subst j; simpa only [change,t,update_self] using ht a
    · simpa only [change,t,update_of_ne e] using hr j

theorem Budget.step {c : Request P S I R V} {f : c.Result → Words P S I R V D}
    (h : Budget x k) (hp : x.pc p = .ask c f) : ∃ m < k, Budget (x.move p) m := by
  rw [moved hp]; exact h.shrink hp _

end TruthMines.CycleLibrary
