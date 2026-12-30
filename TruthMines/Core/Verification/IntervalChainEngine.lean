module

public import TruthMines.Core.Verification.PureKernelStreamEngine

/-!
# Pure-Kernel Interval-Chain, Balanced-Search, and `PTree` Slot-Stream Engine

Zero-Mathlib Lean 4 core foundation building on `TruthMines.Core.Verification.PureKernelStreamEngine`
(`PTree`, `ptreeLookupFast`, `forceNatK`) for `decide +kernel` and `rfl` interval-cover,
Pareto-chain, and packed-table certificate verifiers:

1. **Fixed-radix slot tables and sequential 16-word streams on `PTree Nat`**:
   `ptreeGetNatD0`, `ptreeGetSlot`, `WordStream`, `initStream`, and `popWord16`, reusing
   `TruthMines.Core.Verification.PureKernelStream.PTree`, `ptreeLookupFast`, and `forceNatK`.
2. **1D contiguous, monotone-Pareto, and full-line interval chain checkers**:
   `checkContiguousChain` (`checkContiguousChain_append`), `checkMonotoneUpperChain`, and
   `checkFullLineChain` (supporting both overlapping closed covers and exact contiguous partitions
   of `(-∞, +∞)`).
3. **Generic balanced binary search trees (`BalancedSearchTree`)**: `ofSortedList`,
   half-open interval lookup `lookupInterval`, and custom comparator lookup `lookupBy`.

Real-valued, order, and membership soundness theorems live in
`TruthMines.Core.IntervalChainSoundness`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Verification.IntervalChain

open TruthMines.Core.Verification.PureKernelStream (PTree ptreeLookupFast forceNatK)

/-! ### Fixed-Radix Slot Unpacking and 16-Word Streams on `PTree Nat` -/

/-- Total `O(log n)` even-odd radix lookup on `PTree Nat` via `ptreeLookupFast`, returning `0`
when `idx` is out of range or hits `.empty`. -/
def ptreeGetNatD0 (t : PTree Nat) (idx : Nat) : Nat :=
  match ptreeLookupFast t idx with
  | some v => v
  | none => 0

/-- Unpacks slot `idx` from a `PTree Nat` whose leaves each pack `slotsPerLeaf` base-`radix`
digits (`leaf_j = ∑_{s < slotsPerLeaf} val[j * slotsPerLeaf + s] * radix^s`), forcing intermediate
indices via `forceNatK` for kernel WHNF cache sharing. -/
def ptreeGetSlot (t : PTree Nat) (slotsPerLeaf radix idx : Nat) : Nat :=
  forceNatK (nat_lit 0) idx fun i =>
  forceNatK (nat_lit 0) (Nat.div i slotsPerLeaf) fun leafIdx =>
  let leaf := ptreeGetNatD0 t leafIdx
  Nat.mod (Nat.div leaf (Nat.pow radix (Nat.mod i slotsPerLeaf))) radix

/-- Sequential traversal state over a `PTree Nat` whose leaves each pack `16` fixed-radix words. -/
structure WordStream where
  cur : Nat
  rem : List Unit
  stack : List (PTree Nat)

/-- Initializes a left-to-right `WordStream` over `t`. -/
def initStream (t : PTree Nat) : WordStream :=
  ⟨0, [], [t]⟩

/-- Pops the next base-`radix` word from a `16`-words-per-leaf `WordStream` over `PTree Nat`
(returning `0` on underflow or `.empty` leaves, structurally recursive with zero `WellFounded.fix`). -/
def popWord16 (radix : Nat) (ws : WordStream) : Nat × WordStream :=
  let rec uncons : PTree Nat → List (PTree Nat) → Nat × List (PTree Nat)
    | .empty, rest => (0, rest)
    | .leaf c, rest => (c, rest)
    | .node l r, rest => uncons l (r :: rest)
  match ws.rem with
  | _ :: more =>
    (ws.cur % radix, ⟨ws.cur / radix, more, ws.stack⟩)
  | [] =>
    match ws.stack with
    | [] => (0, ⟨0, [], []⟩)
    | t :: rest =>
      let (c, stack') := uncons t rest
      (c % radix,
        ⟨c / radix, [(), (), (), (), (), (), (), (), (), (), (), (), (), (), ()], stack'⟩)

/-! ### Contiguous, Monotone-Pareto, and Full-Line Interval Chain Verifiers -/

/-- Certifies that `cs` forms an abutting chain of valid cells from `cur` to `target`
(`lo c = cur`, `valid c = true`, advancing `cur ← hi c`). -/
def checkContiguousChain {α : Type} (lo hi : α → Nat) (valid : α → Bool) :
    List α → Nat → Nat → Bool
  | [], cur, target => Nat.beq cur target
  | c :: cs, cur, target =>
    Nat.beq (lo c) cur && valid c && checkContiguousChain lo hi valid cs (hi c) target

theorem checkContiguousChain_append {α : Type} (lo hi : α → Nat) (valid : α → Bool) :
    ∀ (xs ys : List α) (a b c : Nat),
      checkContiguousChain lo hi valid xs a b = true →
      checkContiguousChain lo hi valid ys b c = true →
      checkContiguousChain lo hi valid (xs ++ ys) a c = true
  | [], ys, a, b, c, h1, h2 => by
    simp only [checkContiguousChain, Nat.beq_eq] at h1
    subst h1; exact h2
  | x :: xs, ys, a, b, c, h1, h2 => by
    simp only [List.cons_append, checkContiguousChain, Bool.and_eq_true] at h1 ⊢
    exact ⟨h1.1, checkContiguousChain_append lo hi valid xs ys (hi x) b c h1.2 h2⟩

/-- Certifies that `bs` forms a contiguous strictly-advancing chain from `curK` to `targetK`
whose upper bounds `ub b` are non-increasing (`ub b ≤ prevUb`) and end at or above `tailFloor`. -/
def checkMonotoneUpperChain {α : Type} (lo hi ub : α → Nat) (tailFloor : Nat) :
    List α → Nat → Nat → Nat → Bool
  | [], curK, targetK, prevUb =>
    Nat.beq curK targetK && Nat.ble tailFloor prevUb
  | b :: bs, curK, targetK, prevUb =>
    Nat.beq (lo b) curK && Nat.blt (lo b) (hi b) && Nat.ble (ub b) prevUb &&
      checkMonotoneUpperChain lo hi ub tailFloor bs (hi b) targetK (ub b)

/-- Certifies that `certs` covers `(-∞, +∞)` (when `state = none`) or `(reach, +∞)` (when
`state = some reach`). When `allowOverlap = true`, cells may overlap (`loN ≤ reach`, advancing
`max reach hiN`); when `allowOverlap = false`, cells must strictly abut (`loN = reach`), bounded
cells `(some loN, some hiN)` are rejected in the final list position (`rest = []`), and the list
must terminate at a single right-unbounded tail cell `(some reach, none)`. -/
def checkFullLineChain {α : Type} (allowOverlap : Bool) (loEnd hiEnd : α → Option Int) :
    Option Int → List α → Bool
  | none, [] => false
  | none, c :: rest =>
    match loEnd c, hiEnd c with
    | none, some hi0 => checkFullLineChain allowOverlap loEnd hiEnd (some hi0) rest
    | _, _ => false
  | some _, [] => false
  | some reach, c :: rest =>
    match loEnd c, hiEnd c with
    | some loN, some hiN =>
      if allowOverlap then
        decide (loN ≤ reach) && decide (loN < hiN) &&
          checkFullLineChain allowOverlap loEnd hiEnd
            (some (if decide (reach ≤ hiN) then hiN else reach)) rest
      else
        match rest with
        | [] => false
        | _ :: _ =>
          decide (loN = reach) && decide (loN < hiN) &&
            checkFullLineChain allowOverlap loEnd hiEnd (some hiN) rest
    | some loN, none =>
      if allowOverlap then decide (loN ≤ reach)
      else
        match rest with
        | [] => decide (loN = reach)
        | _ :: _ => false
    | none, _ => false

/-! ### Generic Balanced Binary Search Trees -/

/-- Balanced binary search tree built by midpoint splitting from a pre-sorted certificate list. -/
inductive BalancedSearchTree (α : Type) where
  | nil : BalancedSearchTree α
  | node (val : α) (l r : BalancedSearchTree α) : BalancedSearchTree α

/-- Builds a `BalancedSearchTree` of height at most `fuel` from a sorted list `xs`. -/
def BalancedSearchTree.ofSortedList {α : Type} : Nat → List α → BalancedSearchTree α
  | 0, _ => .nil
  | _, [] => .nil
  | fuel + 1, xs =>
    let mid := xs.length / 2
    match xs.drop mid with
    | [] => .nil
    | v :: right =>
      .node v (BalancedSearchTree.ofSortedList fuel (xs.take mid))
        (BalancedSearchTree.ofSortedList fuel right)

/-- `O(log n)` half-open interval lookup `[lo b, hi b)` on a `BalancedSearchTree`. -/
def BalancedSearchTree.lookupInterval {α : Type} (lo hi : α → Nat) :
    BalancedSearchTree α → Nat → Option α
  | .nil, _ => none
  | .node b l r, k0 =>
    if Nat.blt k0 (lo b) then l.lookupInterval lo hi k0
    else if Nat.blt k0 (hi b) then some b
    else r.lookupInterval lo hi k0

/-- `O(log n)` lookup on a `BalancedSearchTree` using a key comparator `cmp : α → Ordering`
comparing the query key against a node (`lt` goes left, `gt` goes right, `eq` returns `some`). -/
def BalancedSearchTree.lookupBy {α : Type} (cmp : α → Ordering) :
    BalancedSearchTree α → Option α
  | .nil => none
  | .node a l r =>
    match cmp a with
    | .lt => l.lookupBy cmp
    | .gt => r.lookupBy cmp
    | .eq => some a

end TruthMines.Core.Verification.IntervalChain
