module

/-!
# Pure-Kernel WHNF Forcing, Radix-Tree, and Bitmask Engine

Zero-Mathlib Lean 4 core (`Nat` / `Bool` / `List`, no external imports) foundation for
high-throughput `decide +kernel` and `rfl` certificate verification across combinatorics and graph
theory:

1. **Strict WHNF forcing combinators**: `forceNatK`, `withNat`, `withVal` eliminating lazy
   expression-DAG retention in kernel loops.
2. **Pure `Nat` order, ceiling reciprocal, and strict list helpers**: `natLt`, `maxNat`,
   `recipUpperScale`, `listLen`, `memSorted`, and `strictListNat`.
3. **Even-odd binary radix lookup and coverage tree (`PTree`)**: `PTree.lookup`, two-level
   unrolled strict lookup `ptreeLookupFast`, `splitEO`, `PTree.ofList`, bottom-up normalizers
   `strictPTreeList` and `strictPTreeNat`, and `O(log n)` duplicate/coverage tracking
   (`PTree.mapFalse`, `PTree.markTrue`).
4. **Pure-kernel bitmask range and difference-sieve primitives**: `bitIsSet`, `allBitsSet`,
   `skipOnes`, `addNewDiffs`, and `shiftOrList`.

Mathematical soundness proofs live in `TruthMines.Core.Verification.PureKernelStreamSoundness`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Verification.PureKernelStream

/-! ### Strict WHNF Forcing Combinators -/

/-- Strict `Nat` forcing primitive: reduces `n` to a flat `nat_lit` via kernel `Nat.add` before
passing it to `f`, while remaining definitionally equal (`rfl`) to `f n`. -/
def forceNatK {α : Type} (d : α) (n : Nat) (f : Nat → α) : α :=
  Nat.casesOn (Nat.add n (nat_lit 1)) d f

theorem forceNatK_eq {α : Type} (d : α) (n : Nat) (f : Nat → α) :
    forceNatK d n f = f n := rfl

/-- Strict `Bool`-valued `Nat` normalizer forcing `x` to a `Nat` literal in kernel WHNF. -/
def withNat (x : Nat) (k : Nat → Bool) : Bool :=
  match Nat.add x 1 with
  | 0 => false
  | v + 1 => k v

theorem withNat_eq (x : Nat) (k : Nat → Bool) : withNat x k = k x := rfl

/-- Strict `Nat`-valued `Nat` normalizer forcing `x` to a `Nat` literal in kernel WHNF. -/
def withVal (x : Nat) (f : Nat → Nat) : Nat :=
  match Nat.add x 1 with
  | 0 => 0
  | v + 1 => f v

theorem withVal_eq (x : Nat) (f : Nat → Nat) : withVal x f = f x := rfl

/-! ### Pure `Nat` Order, Ceiling Reciprocal, and Strict List Helpers -/

/-- Strict boolean `<` on `Nat` via kernel `Nat.ble` (direct `Bool.not`, zero typeclass dispatch). -/
@[inline] def natLt (a b : Nat) : Bool :=
  Bool.not (Nat.ble b a)

/-- Primitive maximum on `Nat` using `Nat.ble`. -/
def maxNat (a b : Nat) : Nat :=
  if Nat.ble a b then b else a

/-- Ceiling fixed-point reciprocal `⌈scale / x⌉` for `x > 0`. -/
def recipUpperScale (scale x : Nat) : Nat :=
  (scale + x - 1) / x

/-- Tail-recursive list length with strict accumulator forcing. -/
def listLen {α : Type} : List α → Nat → Nat
  | [], acc => acc
  | _ :: xs, acc =>
    forceNatK (nat_lit 0) (Nat.add acc (nat_lit 1)) fun acc1 => listLen xs acc1

/-- Membership test on a sorted `List Nat` using primitive `Bool.casesOn`. -/
def memSorted : List Nat → Nat → Bool
  | [], _ => false
  | x :: xs, y =>
    Bool.casesOn (Nat.beq x y)
      (Bool.casesOn (Nat.ble x y) false (memSorted xs y))
      true

/-- Bottom-up strict normalizer for `List Nat` (`O(n)`, zero CPS lambda chains). -/
def strictListNat : List Nat → Option (List Nat)
  | [] => some []
  | x :: xs =>
    forceNatK none x fun x1 =>
      match strictListNat xs with
      | some xs1 => some (x1 :: xs1)
      | none => none

/-! ### Even-Odd Binary Radix Lookup and Coverage Tree (`PTree`) -/

/-- Even-odd list splitter for balanced `PTree` construction (`List.rec` only). -/
def splitEO {α : Type} : List α → List α × List α
  | [] => ([], [])
  | a :: rest =>
    match splitEO rest with
    | (ev, od) => (a :: od, ev)

/-- Even-odd binary radix lookup and coverage tree for `O(log n)` pure-kernel indexing. -/
inductive PTree (α : Type) where
  | empty : PTree α
  | leaf  : α → PTree α
  | node  : PTree α → PTree α → PTree α

/-- Canonical single-bit radix lookup on `PTree`. -/
def PTree.lookup {α : Type} : PTree α → Nat → Option α
  | .empty, _ => none
  | .leaf a, 0 => some a
  | .leaf _, _ + 1 => none
  | .node l r, j =>
    Bool.casesOn (Nat.beq (Nat.mod j (nat_lit 2)) (nat_lit 0))
      (r.lookup (Nat.div j (nat_lit 2)))
      (l.lookup (Nat.div j (nat_lit 2)))

/-- Two-level unrolled strict radix lookup on `PTree` (halving WHNF cache depth). -/
def ptreeLookupFast {α : Type} : PTree α → Nat → Option α
  | .empty, _ => none
  | .leaf a, j => Bool.casesOn (Nat.beq j (nat_lit 0)) none (some a)
  | .node (.node c0 c2) (.node c1 c3), j =>
    forceNatK none (Nat.div j (nat_lit 4)) fun j4 =>
    forceNatK none (Nat.mod j (nat_lit 4)) fun r4 =>
      Bool.casesOn (Nat.beq r4 (nat_lit 0))
        (Bool.casesOn (Nat.beq r4 (nat_lit 1))
          (Bool.casesOn (Nat.beq r4 (nat_lit 2))
            (ptreeLookupFast c3 j4)
            (ptreeLookupFast c2 j4))
          (ptreeLookupFast c1 j4))
        (ptreeLookupFast c0 j4)
  | .node l r, j =>
    forceNatK none (Nat.div j (nat_lit 2)) fun j2 =>
      Bool.casesOn (Nat.beq (Nat.mod j (nat_lit 2)) (nat_lit 0))
        (ptreeLookupFast r j2)
        (ptreeLookupFast l j2)

/-- Builds a balanced `PTree` of depth at most `fuel` from a list. -/
def PTree.ofList {α : Type} : Nat → List α → PTree α
  | _, [] => .empty
  | _, [a] => .leaf a
  | 0, a :: _ => .leaf a
  | fuel + 1, a :: b :: rest =>
    match splitEO (a :: b :: rest) with
    | (ev, od) => .node (PTree.ofList fuel ev) (PTree.ofList fuel od)

/-- Bottom-up strict normalizer for `PTree (List Nat)`. -/
def strictPTreeList : PTree (List Nat) → Option (PTree (List Nat))
  | .empty => some .empty
  | .leaf xs =>
    match strictListNat xs with
    | some xs1 => some (.leaf xs1)
    | none => none
  | .node l r =>
    match strictPTreeList l with
    | none => none
    | some l1 =>
      match strictPTreeList r with
      | none => none
      | some r1 => some (.node l1 r1)

/-- Bottom-up strict normalizer for `PTree Nat`. -/
def strictPTreeNat : PTree Nat → Option (PTree Nat)
  | .empty => some .empty
  | .leaf x => forceNatK none x fun x1 => some (.leaf x1)
  | .node l r =>
    match strictPTreeNat l with
    | none => none
    | some l1 =>
      match strictPTreeNat r with
      | none => none
      | some r1 => some (.node l1 r1)

/-- Initializes a `PTree Bool` coverage tree with identical shape to `t` and all leaves `false`. -/
def PTree.mapFalse {α : Type} : PTree α → PTree Bool
  | .empty => .empty
  | .leaf _ => .leaf false
  | .node l r => .node l.mapFalse r.mapFalse

/-- Marks index `j` as `true` in a `PTree Bool` iff `j` is currently `some false` (`O(log n)`
pure-kernel duplicate-free visit check). -/
def PTree.markTrue : PTree Bool → Nat → Option (PTree Bool)
  | .empty, _ => none
  | .leaf false, 0 => some (.leaf true)
  | .leaf _, _ => none
  | .node l r, j =>
    Bool.casesOn (Nat.beq (Nat.mod j (nat_lit 2)) (nat_lit 0))
      (match r.markTrue (Nat.div j (nat_lit 2)) with
       | some r' => some (.node l r')
       | none => none)
      (match l.markTrue (Nat.div j (nat_lit 2)) with
       | some l' => some (.node l' r)
       | none => none)

/-! ### Pure-Kernel Bitmask Range and Difference-Sieve Primitives -/

/-- Primitive single-bit test `((mask >>> z) &&& 1) == 1`. -/
def bitIsSet (mask z : Nat) : Bool :=
  Nat.beq (Nat.land (Nat.shiftRight mask z) 1) 1

/-- Certifies in `O(1)` bit-operations that every bit in `[lo, hi)` of `mask` is `1`. -/
def allBitsSet (mask lo hi : Nat) : Bool :=
  if Nat.ble hi lo then true
  else
    let ones := Nat.shiftLeft 1 (hi - lo) - 1
    Nat.beq (Nat.land (Nat.shiftRight mask lo) ones) ones

/-- Advances `cur` past consecutive set bits of `mask` up to `limit` (`≤ fuel` steps). -/
def skipOnes (mask limit : Nat) : Nat → Nat → Nat
  | 0, cur => cur
  | fuel + 1, cur =>
    if Nat.ble cur limit && bitIsSet mask cur then
      skipOnes mask limit fuel (cur + 1)
    else cur

/-- Accumulates `⋁_{s ∈ chosen} 2^{cand - s}` onto `acc`. -/
def addNewDiffs (cand : Nat) : List Nat → Nat → Nat
  | [], acc => acc
  | s :: ss, acc => addNewDiffs cand ss (Nat.lor acc (Nat.shiftLeft 1 (cand - s)))

/-- Accumulates `⋁_{s ∈ chosen} (mask <<< s)` onto `acc`. -/
def shiftOrList (mask : Nat) : List Nat → Nat → Nat
  | [], acc => acc
  | s :: ss, acc => shiftOrList mask ss (Nat.lor acc (Nat.shiftLeft mask s))

end TruthMines.Core.Verification.PureKernelStream
