module

public import TruthMines.DiscreteCircle.Hull
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Ring

/-!
# Square fillings with prescribed boundary multiplicity

An integral chain is a list of oriented squares, with repetitions
allowed. Equality of signed edge counts is tested against every
antisymmetric integer weight. In particular one can test on any
single oriented edge by assigning it +1, its reverse −1 and all
other edges zero.

A rational chain can be specified by a positive common denominator m
and an integral chain with boundary m times the rim. Its cost is the
number of squares divided by m. Reversal absorbs negative signs.
-/

@[expose] public section

namespace TruthMines.DiscreteCircle

structure Square where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  deriving Repr

def Square.valid (n : ℕ) (q : Square) : Prop :=
  Adj n q.a q.b ∧ Adj n q.b q.c ∧ Adj n q.c q.d ∧ Adj n q.d q.a

abbrev Weight := ℕ → ℕ → ℤ

def Skew (w : Weight) : Prop := ∀ x y, w x y = -w y x

def Square.value (w : Weight) (q : Square) : ℤ :=
  w q.a q.b + w q.b q.c + w q.c q.d + w q.d q.a

def segment (w : Weight) (p : ℕ → ℕ) (n : ℕ) : ℤ :=
  ((List.range n).map fun i ↦ w (p i) (p (i+1))).sum

def rim (w : Weight) (n : ℕ) : ℤ := segment w rise n + segment w (fall n) n

def total (w : Weight) (Q : List Square) : ℤ := (Q.map (Square.value w)).sum

def Fills (n m : ℕ) (Q : List Square) : Prop :=
  (∀ q ∈ Q, q.valid n) ∧ ∀ w, Skew w → total w Q = m * rim w n

def Possible (n m a : ℕ) : Prop := ∃ Q : List Square, Fills n m Q ∧ Q.length = a

def Minimum (n m a : ℕ) : Prop := Possible n m a ∧ ∀ b, Possible n m b → a ≤ b

/-- Twice the rational optimum is b. The second conjunct checks
the lower bound across all common denominators. -/
def RationalMinimumTwice (n b : ℕ) : Prop :=
  (∃ m a, 0 < m ∧ Possible n m a ∧ 2*a = m*b) ∧
  ∀ m a, 0 < m → Possible n m a → m*b ≤ 2*a

variable {n m k a b : ℕ}

theorem Possible.add (h : Possible n m a) (g : Possible n k b) :
    Possible n (m+k) (a+b) := by
  obtain ⟨Q, ⟨hq, hQ⟩, rfl⟩ := h
  obtain ⟨R, ⟨hr, hR⟩, rfl⟩ := g
  refine ⟨Q ++ R, ⟨?_, ?_⟩, List.length_append⟩
  · intro q hq'
    exact (List.mem_append.mp hq').elim (hq q) (hr q)
  · intro w hw
    rw [total, List.map_append, List.sum_append, ← total, ← total, hQ w hw, hR w hw]
    simp [add_mul]

theorem Possible.empty (n : ℕ) : Possible n 0 0 := by
  refine ⟨[], ⟨by simp, ?_⟩, rfl⟩
  simp [total]

theorem Possible.copies (r : ℕ) (h : Possible n m a) : Possible n (r*m) (r*a) := by
  induction r with
  | zero => simp [Possible.empty]
  | succ r ih =>
    rw [Nat.succ_mul, Nat.succ_mul]
    exact ih.add h

/-- A bound on the circulation around every valid square gives
a lower bound on any filling. -/
theorem Possible.dual (h : Possible n m a) {w : Weight} (hw : Skew w)
    (D : ℤ) (hc : ∀ q : Square, q.valid n → q.value w ≤ D) :
    (m : ℤ) * rim w n ≤ a * D := by
  obtain ⟨Q, ⟨hq, hQ⟩, rfl⟩ := h
  rw [← hQ w hw]
  clear hQ
  induction Q with
  | nil => simp [total]
  | cons q Q ih =>
    have hv := hc q (hq _ List.mem_cons_self)
    have ht := ih (fun r hr ↦ hq _ (List.mem_cons_of_mem q hr))
    simp only [total, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
      Nat.cast_one, add_mul, one_mul] at ht ⊢
    omega

end TruthMines.DiscreteCircle
