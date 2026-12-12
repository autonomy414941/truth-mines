import TruthMines.FanSubfieldObstruction.GlynnFanRefutation

/-!
# Packed row arithmetic over the nine-element field

Two bit planes encode each ternary coordinate. A single row operation acts
on all columns and evaluation at a column recovers ordinary field arithmetic.
-/

namespace TruthMines.FanSubfieldObstruction.GlynnPacked

abbrev Planes (w : Nat) := BitVec w × BitVec w
abbrev Row (w : Nat) := Planes w × Planes w

variable {w : Nat}

def trit (a : Planes w) (i : Fin w) : ZMod 3 :=
  if a.1.getLsbD i.val then 1 else if a.2.getLsbD i.val then -1 else 0

def plus (a b : Planes w) : Planes w :=
  let az := ~~~(a.1 ||| a.2)
  let bz := ~~~(b.1 ||| b.2)
  let an := a.2 &&& ~~~a.1
  let bn := b.2 &&& ~~~b.1
  ((az &&& b.1) ||| (a.1 &&& bz) ||| (an &&& bn),
   (az &&& bn) ||| (an &&& bz) ||| (a.1 &&& b.1))

def opposite (a : Planes w) : Planes w := (a.2 &&& ~~~a.1, a.1)

def times (s : ZMod 3) (a : Planes w) : Planes w :=
  if s = 0 then (0,0) else if s = 1 then a else opposite a

theorem trit_plus (a b : Planes w) (i : Fin w) :
    trit (plus a b) i = trit a i + trit b i := by
  unfold trit plus
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, i.isLt,
    decide_true, Bool.true_and]
  cases a.1.getLsbD i.val <;> cases a.2.getLsbD i.val <;>
    cases b.1.getLsbD i.val <;> cases b.2.getLsbD i.val <;> decide

private theorem trit_opp (a : Planes w) (i : Fin w) : trit (opposite a) i = -trit a i := by
  unfold trit opposite
  simp only [BitVec.getLsbD_and,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and]
  cases a.1.getLsbD i.val <;> cases a.2.getLsbD i.val <;> decide

private theorem trit_times (s : ZMod 3) (a : Planes w) (i : Fin w) :
    trit (times s a) i = s * trit a i := by
  have hs : ∀ t : ZMod 3, t = 0 ∨ t = 1 ∨ t = -1 := by decide
  rcases hs s with rfl | rfl | rfl <;> simp [times, trit_opp, show (-1 : ZMod 3) ≠ 1 by decide]
  simp [trit]

def read (r : Row w) (i : Fin w) : F9 := ⟨trit r.1 i, trit r.2 i⟩
def add (a b : Row w) : Row w := (plus a.1 b.1, plus a.2 b.2)

def scale (s : F9) (a : Row w) : Row w :=
  (plus (times s.re a.1) (opposite (times s.im a.2)),
   plus (times s.re a.2) (times s.im a.1))

theorem read_add (a b : Row w) (i : Fin w) : read (add a b) i = read a i + read b i :=
  F9.ext (trit_plus _ _ _) (trit_plus _ _ _)

theorem read_scale (s : F9) (a : Row w) (i : Fin w) : read (scale s a) i = s * read a i := by
  change F9.mk _ _ = F9.mk _ _
  simp only [scale, trit_plus, trit_opp, trit_times, sub_eq_add_neg, read]

private def accumulate (f : Nat → Row w) : Nat → Row w
  | 0 => ((0,0),(0,0))
  | n+1 => add (accumulate f n) (f n)

private theorem read_sum (f : Nat → Row w) (n : Nat) (i : Fin w) :
    read (accumulate f n) i = ∑ j : Fin n, read (f j.val) i := by
  induction n with
  | zero => simp [accumulate,read,trit]; rfl
  | succ n ih => rw [accumulate,read_add,ih,Fin.sum_univ_castSucc]; rfl

/-- Multiply one coefficient row by a packed matrix. -/
def product {n : Nat} (c : Fin n → F9) (M : Fin n → Row w) : Row w :=
  accumulate (fun j => if hj : j < n then scale (c ⟨j,hj⟩) (M ⟨j,hj⟩) else ((0,0),(0,0))) n

theorem read_product {n : Nat} (c : Fin n → F9) (M : Fin n → Row w) (i : Fin w) :
    read (product c M) i = ∑ j, c j * read (M j) i := by
  simp [product,read_sum,read_scale]

end TruthMines.FanSubfieldObstruction.GlynnPacked
