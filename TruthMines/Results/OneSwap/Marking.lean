module

public import TruthMines.Results.OneSwap.Algorithm
public import TruthMines.Results.OneSwap.Moves
public import Mathlib.Data.Multiset.Sum
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Marking positions in the actual algorithm

The invariant is universal over all choices of three distinct estimates.
To prove a transition, separate the acting process and the slot from
the other processes. Their contributions to the three multisets are
determined by two bits.
-/

@[expose] public section

namespace TruthMines.Results.OneSwap

abbrev Marks := Name → Bool
abbrev Part := Local → Bool → Ranks

def values (x : Local) (j : Bool) : Ranks := if j then {x.token.val} else 0
def live (x : Local) (j : Bool) : Ranks := if j && !x.done then {x.token.rank} else 0
def plain (x : Local) (j : Bool) : Ranks := if j then 0 else {x.token.rank}

def total (f : Part) (c : Config) (p : Marks) : Ranks :=
  ∑ i, f (c.pc i) (p i)

def rest (f : Part) (c : Config) (p : Marks) (i : Name) : Ranks :=
  ∑ l ∈ Finset.univ.erase i, f (c.pc l) (p l)

def Distinct (v : Ranks) := v.card = 3 ∧ v.Nodup

def Pick (v : Ranks) (m : Word) (k : Bool) :=
  (k = true → 0 < m.token.rank) ∧ Distinct (if k then m.token.val ::ₘ v else v)

def Inv (c : Config) : Prop :=
  ∀ (p : Marks) (k : Bool), Pick (total values c p) c.mem k →
    Ranks.Good k c.mem.token.rank (total live c p) (total plain c p)

/-- The three multisets v, a, b are contributions from all other processes.
The two final bits mark the actor and the slot respectively. -/
def Check (v a b : Ranks) (x : Local) (m : Word) (j k : Bool) : Prop :=
  Pick (values x j + v) m k →
    Ranks.Good k m.token.rank (live x j + a) (plain x j + b)

def Focus (v a b : Ranks) (x : Local) (m : Word) : Prop :=
  ∀ j k, Check v a b x m j k

variable {c e : Config} {i : Name}

theorem split_total (f : Part) (c : Config) (p : Marks) (i : Name) :
    total f c p = f (c.pc i) (p i) + rest f c p i :=
  (Finset.add_sum_erase _ (fun j => f (c.pc j) (p j)) (Finset.mem_univ i)).symm

theorem swap_mark (f : Part) (c : Config) (p : Marks) (i : Name) (j : Bool) :
    total f c (Function.update p i j) = f (c.pc i) j + rest f c p i := by
  rw [split_total _ _ _ i,Function.update_self]
  congr 1
  apply Finset.sum_congr rfl
  intro l hl
  rw [Function.update_of_ne (Finset.mem_erase.mp hl).1]

theorem Inv.focus (h : Inv c) (p : Marks) (i : Name) :
    Focus (rest values c p i) (rest live c p i) (rest plain c p i) (c.pc i) c.mem := by
  intro j k
  specialize h (Function.update p i j) k
  rw [swap_mark,swap_mark,swap_mark] at h
  exact h

theorem unchanged (h : ∀ l, l ≠ i → e.pc l = c.pc l) (p : Marks) (f : Part) :
    rest f e p i = rest f c p i := by
  apply Finset.sum_congr rfl
  intro l hl
  rw [h l (Finset.mem_erase.mp hl).1]

theorem refocus (i : Name)
    (h : ∀ p : Marks, Focus (rest values c p i) (rest live c p i) (rest plain c p i)
      (c.pc i) c.mem) : Inv c := by
  intro p k
  rw [split_total _ _ _ i,split_total live _ _ i,split_total plain _ _ i]
  exact h p (p i) k

end TruthMines.Results.OneSwap
