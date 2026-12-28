module

/-!
# Pure-Kernel Grammar and Polynomial Kronecker Evaluator for `C₇^{\boxtimes d}`

Computable first-order verification primitives for the three recursive grammar rules (`letter`,
`mixed`, and `product`) over strong powers of the seven-cycle `C₇`:

1. Shared-DAG binary fuel loops (`BLoop`) and balanced binary search trees (`BST`) avoiding
   course-of-values `Nat.brecOn` overhead in Lean's C++ kernel WHNF reducer.
2. Band-masked separation lookup (`sepBit`) over `256`-bit hexadecimal masks and local symmetry
   verification (`checkBandsMatchUpperRange`) against upper-triangular separation certificates.
3. Direct evaluators for `letter`, `mixed`, and small `product` shapes (`checkLetterShape`,
   `checkMixedShape`, `checkDirectProductRange`), exact state-cardinality verification
   (`checkProductSizesRange`), `2D` tile coverage verification (`checkTileListCovers`), and the
   hinted `2D` Horner-Kronecker polynomial tile evaluator (`checkProductTile`) with runtime
   non-overflow guards.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

noncomputable section

/-- Computable Boolean check for strong separation (non-confusability) of two vertices in `C₇`:
both indices lie in `0..6` and their cyclic distance is at least `2` (`|a - b| ∈ {2, 3, 4, 5}`). -/
def sevenCycleSepBool (a b : Nat) : Bool :=
  Bool.and (Bool.and (Nat.ble (Nat.add a 1) 7) (Nat.ble (Nat.add b 1) 7))
    (let diff := if Nat.ble b a then Nat.sub a b else Nat.sub b a
     Bool.and (Nat.ble 2 diff) (Nat.ble diff 5))

/-- Non-dependent Boolean conditional via `@Bool.rec` so Lean's C++ kernel WHNF reducer
avoids allocating dependent `@ite` and `Decidable` proof terms inside hot loops. -/
def bcond {α : Type} (b : Bool) (t e : α) : α :=
  @Bool.rec (fun _ => α) e t b

@[inline] def seqList {α β : Type} (xs : List α) (k : List α → β) : β :=
  match xs with
  | [] => k []
  | x :: rxs => k (x :: rxs)

@[inline] def seqProd {α β γ : Type} (p : α × β) (k : α → β → γ) : γ :=
  match p with
  | (a, b) => k a b

/-- Strict WHNF `nat_lit` materialization helper for Lean's call-by-name kernel reducer:
`Nat.add n 1` evaluates to a `nat_lit`, and `Nat.casesOn` extracts `m` directly as a pure
`nat_lit` without wrapping it in `Nat.succ` while keeping `forceNat n k = k n` by `rfl`. -/
def forceNat {α : Type} (n : Nat) (k : Nat → α) : α :=
  match Nat.add n 1 with
  | 0 => k 0
  | m + 1 => k m

/-- Shared binary DAG fuel tree (`2^k` leaves with `k + 1` shared environment constants). -/
inductive BLoop where
  | leaf
  | node (l r : BLoop)

def bLoop0 : BLoop := .leaf
def bLoop1 : BLoop := .node bLoop0 bLoop0
def bLoop2 : BLoop := .node bLoop1 bLoop1
def bLoop3 : BLoop := .node bLoop2 bLoop2
def bLoop4 : BLoop := .node bLoop3 bLoop3
def bLoop5 : BLoop := .node bLoop4 bLoop4
def bLoop6 : BLoop := .node bLoop5 bLoop5
def bLoop7 : BLoop := .node bLoop6 bLoop6
def bLoop8 : BLoop := .node bLoop7 bLoop7   -- 256
def bLoop9 : BLoop := .node bLoop8 bLoop8   -- 512
def bLoop10 : BLoop := .node bLoop9 bLoop9  -- 1,024
def bLoop11 : BLoop := .node bLoop10 bLoop10 -- 2,048
def bLoop12 : BLoop := .node bLoop11 bLoop11 -- 4,096
def bLoop13 : BLoop := .node bLoop12 bLoop12 -- 8,192
def bLoop14 : BLoop := .node bLoop13 bLoop13 -- 16,384

/-- Strict WHNF-forcing and terminal-short-circuiting hook for `BLoop` state machines. -/
class LoopState (S : Type) where
  branchLoop : S → (S → S) → S

/-- Generic execution of an idempotent-terminal state machine over a `BLoop` tree.
Forces intermediate states to WHNF and short-circuits terminal states so kernel WHNF stack
depth stays `O(log fuel)` instead of `O(fuel)`. -/
def iterateBLoop {S : Type} [LoopState S] (step : S → S) (t : BLoop) : S → S :=
  @BLoop.rec (fun _ => S → S)
    step
    (fun _ _ ihL ihR s => LoopState.branchLoop (ihL s) ihR)
    t

def revList {α : Type} (xs0 : List α) : List α → List α :=
  @List.rec α (fun _ => List α → List α)
    (fun acc => acc)
    (fun x _ ih acc => ih (x :: acc))
    xs0

def lenList {α : Type} (xs0 : List α) : Nat → Nat :=
  @List.rec α (fun _ => Nat → Nat)
    (fun acc => acc)
    (fun _ _ ih acc => forceNat (Nat.add acc 1) fun acc' => ih acc')
    xs0

def listGetD {α : Type} (d : α) (xs0 : List α) : Nat → α :=
  @List.rec α (fun _ => Nat → α)
    (fun _ => d)
    (fun x _ ih idx =>
      match idx with
      | 0 => x
      | i + 1 => ih i)
    xs0

def repVal {α : Type} (n0 : Nat) (v : α) : List α :=
  @Nat.rec (fun _ => List α)
    []
    (fun _ ih => seqList ih fun tl => v :: tl)
    n0

def zipAddList (xs0 : List Nat) : List Nat → List Nat :=
  @List.rec Nat (fun _ => List Nat → List Nat)
    (fun ys => ys)
    (fun x rxs ih ys =>
      match ys with
      | [] => x :: rxs
      | y :: rys =>
          forceNat (Nat.add x y) fun s =>
          seqList (ih rys) fun tl =>
          s :: tl)
    xs0

def zipSubList (xs0 : List Nat) : List Nat → List Nat :=
  @List.rec Nat (fun _ => List Nat → List Nat)
    (fun _ => [])
    (fun x rxs ih ys =>
      match ys with
      | [] => x :: rxs
      | y :: rys =>
          forceNat (Nat.sub x y) fun d =>
          seqList (ih rys) fun tl =>
          d :: tl)
    xs0

/-- Read-only balanced binary search tree keyed by `Nat`. -/
inductive BST (α : Type) where
  | empty
  | node (key : Nat) (val : α) (left right : BST α)

@[inline] def seqBST {α : Type} {β : Type} (t : BST α) (k : BST α → β) : β :=
  match t with
  | .empty => k .empty
  | .node key val l r => k (.node key val l r)

def BST.getD {α : Type} (d : α) (t : BST α) (idx : Nat) : α :=
  @BST.rec α (fun _ => α)
    d
    (fun k v _ _ ihL ihR =>
      bcond (Nat.beq idx k) v
        (bcond (Nat.ble idx k) ihL ihR))
    t

inductive Depth where
  | z
  | s (d : Depth)

def mkDepth (n0 : Nat) : Depth :=
  @Nat.rec (fun _ => Depth) .z (fun _ ih => .s ih) n0

def depth13 : Depth := .s (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s (.s .z))))))))))))

def BST.ofSortedAux {α : Type} (dep : Depth) : Nat → List (Nat × α) → BST α × List (Nat × α) :=
  @Depth.rec (fun _ => Nat → List (Nat × α) → BST α × List (Nat × α))
    (fun n xs =>
      match n with
      | 0 => (.empty, xs)
      | _ + 1 =>
          match xs with
          | [] => (.empty, [])
          | (k, v) :: rxs => (.node k v .empty .empty, rxs))
    (fun _ ih n xs =>
      match n with
      | 0 => (.empty, xs)
      | _ + 1 =>
          forceNat (Nat.div n 2) fun leftN =>
          forceNat (Nat.sub (Nat.sub n 1) leftN) fun rightN =>
          seqProd (ih leftN xs) fun lTree rem1 =>
          match rem1 with
          | [] => (lTree, [])
          | (k, v) :: rem2 =>
              seqProd (ih rightN rem2) fun rTree rem3 =>
              seqBST lTree fun lF =>
              seqBST rTree fun rF =>
              (.node k v lF rF, rem3))
    dep

@[inline] def BST.ofSorted {α : Type} (xs : List (Nat × α)) : BST α :=
  seqList xs fun xsF =>
  forceNat (lenList xsF 0) fun n =>
  (BST.ofSortedAux depth13 n xsF).1

/-! ## Packed Row and Index Unpackers -/

inductive UnpackPState where
  | done (res : List (Nat × Nat))
  | cont (n : Nat) (revAcc : List (Nat × Nat))

def unpackPStep : UnpackPState → UnpackPState
  | .done r => .done r
  | .cont n acc =>
      bcond (Nat.beq n 0) (.done (revList acc []))
        (let rem := Nat.mod n 4294967296
         bcond (Nat.beq rem 0) (.done (revList acc []))
           (forceNat (Nat.sub rem 1) fun v =>
            forceNat (Nat.div n 4294967296) fun n' =>
            forceNat (Nat.div v 32768) fun a =>
            forceNat (Nat.mod v 32768) fun b =>
            bcond (Nat.beq n' 0) (.done (revList ((a, b) :: acc) []))
              (.cont n' ((a, b) :: acc))))

def runUnpackP (t : BLoop) : UnpackPState → UnpackPState :=
  @BLoop.rec (fun _ => UnpackPState → UnpackPState)
    unpackPStep
    (fun _ _ ihL ihR st =>
      match ihL st with
      | .done res => .done res
      | .cont n acc => ihR (.cont n acc))
    t

/-- Unpacks a base-`2^32` encoded list of `(a, b)` state-index pairs (up to `2048` terms). -/
def unpackPairsFO (n0 : Nat) : List (Nat × Nat) :=
  match runUnpackP bLoop11 (.cont n0 []) with
  | .done res => seqList res fun resF => resF
  | .cont _ _ => []

inductive UnpackUState where
  | done (res : List Nat)
  | cont (n : Nat) (revAcc : List Nat)

def unpackUStep : UnpackUState → UnpackUState
  | .done r => .done r
  | .cont n acc =>
      bcond (Nat.beq n 0) (.done (revList acc []))
        (let rem := Nat.mod n 65536
         bcond (Nat.beq rem 0) (.done (revList acc []))
           (forceNat (Nat.sub rem 1) fun v =>
            forceNat (Nat.div n 65536) fun n' =>
            bcond (Nat.beq n' 0) (.done (revList (v :: acc) []))
              (.cont n' (v :: acc))))

def runUnpackU (t : BLoop) : UnpackUState → UnpackUState :=
  @BLoop.rec (fun _ => UnpackUState → UnpackUState)
    unpackUStep
    (fun _ _ ihL ihR st =>
      match ihL st with
      | .done res => .done res
      | .cont n acc => ihR (.cont n acc))
    t

def unpackU16With (t : BLoop) (n0 : Nat) : Option (List Nat) :=
  match runUnpackU t (.cont n0 []) with
  | .done res => seqList res fun resF => some resF
  | .cont _ _ => none

/-- Unpacks a base-`2^16` encoded list of state indices; returns `none` if fuel is exhausted. -/
def unpackU16Opt (n0 : Nat) : Option (List Nat) :=
  unpackU16With bLoop13 n0

def unpackU16FO (n0 : Nat) : List Nat :=
  match unpackU16Opt n0 with
  | some res => res
  | none => []

def isStrictAsc (xs0 : List Nat) : Nat → Bool :=
  @List.rec Nat (fun _ => Nat → Bool)
    (fun _ => true)
    (fun x _ ih minX => bcond (Nat.ble minX x) (ih (Nat.add x 1)) false)
    xs0

def allLtBound (hi : Nat) (xs0 : List Nat) : Bool :=
  @List.rec Nat (fun _ => Bool)
    true
    (fun x _ ih => bcond (Nat.ble (Nat.add x 1) hi) ih false)
    xs0

def isStrictPairs (xs0 : List (Nat × Nat)) : Bool :=
  @List.rec (Nat × Nat) (fun _ => Bool)
    true
    (fun p1 rxs ih =>
      match rxs with
      | [] => true
      | p2 :: _ =>
          let ok := bcond (Nat.beq p1.1 p2.1) (Nat.ble (Nat.add p1.2 1) p2.2) (Nat.ble (Nat.add p1.1 1) p2.1)
          bcond ok ih false)
    xs0

def allPairsBound (nL nR : Nat) (xs0 : List (Nat × Nat)) : Bool :=
  @List.rec (Nat × Nat) (fun _ => Bool)
    true
    (fun p _ ih =>
      bcond (Bool.and (Nat.ble (Nat.add p.1 1) nL) (Nat.ble (Nat.add p.2 1) nR)) ih false)
    xs0

def memPair (a b : Nat) (xs0 : List (Nat × Nat)) : Bool :=
  @List.rec (Nat × Nat) (fun _ => Bool)
    false
    (fun p _ ih => bcond (Bool.and (Nat.beq a p.1) (Nat.beq b p.2)) true ih)
    xs0

def numberList (xs0 : List Nat) : Nat → List (Nat × Nat) → List (Nat × Nat) :=
  @List.rec Nat (fun _ => Nat → List (Nat × Nat) → List (Nat × Nat))
    (fun _ acc => revList acc [])
    (fun x _ ih i acc =>
      forceNat (Nat.add i 1) fun i' =>
      ih i' ((i, x) :: acc))
    xs0

inductive SmallPowState where
  | done (res : List (Nat × Nat))
  | cont (i cur : Nat) (acc : List (Nat × Nat))

def smallPowStep (N Base : Nat) : SmallPowState → SmallPowState
  | .done res => .done res
  | .cont i cur acc =>
      bcond (Nat.ble N i) (.done (revList acc []))
        (forceNat (Nat.mul cur Base) fun nxt =>
         forceNat (Nat.add i 1) fun i' =>
         .cont i' nxt ((i, cur) :: acc))

def runSmallPow (N Base : Nat) (t : BLoop) : SmallPowState → SmallPowState :=
  @BLoop.rec (fun _ => SmallPowState → SmallPowState)
    (smallPowStep N Base)
    (fun _ _ ihL ihR st =>
      match ihL st with
      | .done res => .done res
      | .cont i cur acc => ihR (.cont i cur acc))
    t

def buildSmallPowList (N Base : Nat) : List (Nat × Nat) :=
  match runSmallPow N Base bLoop14 (.cont 0 1 []) with
  | .done res => res
  | .cont _ _ _ => []

def buildSmallPowBST (N Base : Nat) : BST Nat :=
  BST.ofSorted (buildSmallPowList N Base)

/-- Shared precomputed `BST` of `2^0 .. 2^255` for division-based band-mask testing. -/
def pow256BST : BST Nat :=
  buildSmallPowBST 256 2

def capRangeEnd (hi lo cnt : Nat) : Nat :=
  let ue := Nat.add lo cnt
  if Nat.ble hi ue then hi else ue

/-! ## Band-Masked Separation Predicate and Symmetry Checker -/

/-- Canonical separation predicate on `sepByA : BST (BST Nat)`: `u ≠ v` and bit `v % 256` is set
in band `v / 256` of `sepByA[u]`. -/
def sepBit (sepByA : BST (BST Nat)) (u v : Nat) : Bool :=
  Bool.and (Bool.not (Nat.beq u v))
    (Nat.testBit ((sepByA.getD .empty u).getD 0 (Nat.div v 256)) (Nat.mod v 256))

/-- Fast GMP division-based separation check using precomputed `pow2_256BST` (`2^0 .. 2^255`). -/
def sepBitFast (sepByA : BST (BST Nat)) (pow2_256BST : BST Nat) (u v : Nat) : Bool :=
  Bool.and (Bool.not (Nat.beq u v))
    (let mask := (sepByA.getD .empty u).getD 0 (Nat.div v 256)
     let p2 := pow2_256BST.getD 1 (Nat.mod v 256)
     Nat.beq (Nat.mod (Nat.div mask p2) 2) 1)

/-- Collect `(key, val)` entries of a small `BST Nat` (`<= 32` bands) in pre-order. -/
def bstEntries (dep : Depth) : BST Nat → List (Nat × Nat) → Option (List (Nat × Nat)) :=
  @Depth.rec (fun _ => BST Nat → List (Nat × Nat) → Option (List (Nat × Nat)))
    (fun t acc =>
      match t with
      | .empty => some acc
      | .node _ _ _ _ => none)
    (fun _ ih t acc =>
      match t with
      | .empty => some acc
      | .node k v l r =>
          match ih r acc with
          | none => none
          | some accR => ih l ((k, v) :: accR))
    dep

def sepBitWithUPow (sepByA : BST (BST Nat)) (v u uBand uPow2 : Nat) : Bool :=
  Bool.and (Bool.not (Nat.beq v u))
    (let mask := (sepByA.getD .empty v).getD 0 uBand
     Nat.beq (Nat.mod (Nat.div mask uPow2) 2) 1)

def matchAndAdvanceUpper (v : Nat) (ys0 : List Nat) : Option (List Nat) :=
  @List.rec Nat (fun _ => Option (List Nat))
    none
    (fun y ys ih =>
      bcond (Nat.beq v y) (some ys)
        (bcond (Nat.ble (Nat.add v 1) y) none ih))
    ys0

/-- Check every set bit `off ∈ [0, 256)` of `mask` (requiring `mask < 2^256`):
`v = band * 256 + off < nG`, `v ≠ u`, if `u < v` then `v ∈ upperVs` (advancing the sorted cursor
in lockstep), and if `v < u` then `sepBitFast sepByA pow2_256BST v u = true`. -/
inductive BandBitState where
  | ok (remUpper : List Nat)
  | fail
  | cont (off remMask : Nat) (remUpper : List Nat)

def BandBitState.toOption : BandBitState → Option (List Nat)
  | .ok rem => some rem
  | _ => none

def bandBitStep (nG u uBand uPow2 band : Nat) (sepByA : BST (BST Nat)) :
    BandBitState → BandBitState
  | .ok rem => .ok rem
  | .fail => .fail
  | .cont off remMask remUpper =>
      bcond (Nat.beq remMask 0) (.ok remUpper)
        (bcond (Nat.ble 256 off) .fail
          (forceNat (Nat.mod remMask 2) fun bit =>
           forceNat (Nat.div remMask 2) fun nxtMask =>
           forceNat (Nat.add off 1) fun off' =>
           bcond (Nat.beq bit 0)
             (.cont off' nxtMask remUpper)
             (forceNat (Nat.add (Nat.mul band 256) off) fun v =>
              bcond (Bool.or (Bool.not (Nat.ble (Nat.add v 1) nG)) (Nat.beq u v)) .fail
                (bcond (Nat.ble (Nat.add u 1) v)
                  (match matchAndAdvanceUpper v remUpper with
                   | some remUpper' => .cont off' nxtMask remUpper'
                   | none => .fail)
                  (bcond (sepBitWithUPow sepByA v u uBand uPow2)
                    (.cont off' nxtMask remUpper)
                    .fail)))))

def runBandBits (step : BandBitState → BandBitState) (t : BLoop) : BandBitState → BandBitState :=
  @BLoop.rec (fun _ => BandBitState → BandBitState)
    step
    (fun _ _ ihL ihR st =>
      match ihL st with
      | .ok rem => .ok rem
      | .fail => .fail
      | .cont off remMask rem => ihR (.cont off remMask rem))
    t

def checkBandBits (nG u uBand uPow2 band : Nat) (remUpper : List Nat) (sepByA : BST (BST Nat))
    (mask : Nat) : Option (List Nat) :=
  BandBitState.toOption
    (runBandBits (bandBitStep nG u uBand uPow2 band sepByA) bLoop9 (.cont 0 mask remUpper))

def checkBandsForU (nG u uBand uPow2 : Nat) (sepByA : BST (BST Nat))
    (bs0 : List (Nat × Nat)) : List Nat → Bool :=
  @List.rec (Nat × Nat) (fun _ => List Nat → Bool)
    (fun _ => true)
    (fun bm _ ih remUpper =>
      match checkBandBits nG u uBand uPow2 bm.1 remUpper sepByA bm.2 with
      | some remUpper' => ih remUpper'
      | none => false)
    bs0

inductive SymmRangeState where
  | ok
  | fail
  | cont (u : Nat)

instance : LoopState SymmRangeState where
  branchLoop s k := match s with
    | .ok => .ok
    | .fail => .fail
    | .cont u => forceNat u fun u' => k (.cont u')

def symmRangeStep (nG uEnd : Nat) (sepUpperPacked : BST Nat) (sepByA : BST (BST Nat))
    (pow2_256BST : BST Nat) : SymmRangeState → SymmRangeState
  | .ok => .ok
  | .fail => .fail
  | .cont u =>
      bcond (Nat.ble uEnd u) .ok
        (match unpackU16Opt (sepUpperPacked.getD 0 u) with
         | none => .fail
         | some upperVs =>
             bcond (Bool.not (Bool.and (isStrictAsc upperVs (Nat.add u 1)) (allLtBound nG upperVs)))
               .fail
               (match bstEntries (mkDepth 8) (sepByA.getD .empty u) [] with
                | none => .fail
                | some bandList =>
                    forceNat (Nat.div u 256) fun uBand =>
                    forceNat (pow2_256BST.getD 1 (Nat.mod u 256)) fun uPow2 =>
                    bcond (checkBandsForU nG u uBand uPow2 sepByA bandList upperVs)
                      (.cont (Nat.add u 1))
                      .fail))

def SymmRangeState.isOk : SymmRangeState → Bool
  | .ok => true
  | _ => false

/-- Verifies for `u ∈ [uLo, min(nG, uLo + uCnt))` that every `1`-bit `(u, v)` in `sepByA[u]`
has `v < nG`, `v ≠ u`, and is witnessed by `sepUpperPacked[u]` (if `u < v`) or symmetrically by
`sepByA[v]` (if `v < u`), and that `sepUpperPacked[u]` is strictly ascending in `(u, nG)`. -/
def checkBandsMatchUpperRange (nG uLo uCnt : Nat) (sepUpperPacked : BST Nat)
    (sepByA : BST (BST Nat)) : Bool :=
  seqBST pow256BST fun p256 =>
  SymmRangeState.isOk
    (iterateBLoop (symmRangeStep nG (capRangeEnd nG uLo uCnt) sepUpperPacked sepByA p256)
      bLoop12 (.cont uLo))

/-- Fast lower-triangular symmetry checker for tiled `product` shapes (which verify all upper
pairs `u < v` directly against `sepByA` without needing `sepUpperPacked`): checks for every
`u ∈ [uLo, min(nG, uLo + uCnt))` and `v < u` that `sepBit sepByA u v = true` implies
`sepBit sepByA v u = true`. -/
inductive LowerBitState where
  | ok
  | fail
  | cont (off remMask : Nat)

def LowerBitState.isOk : LowerBitState → Bool
  | .ok => true
  | _ => false

def lowerBitStep (u uBand uPow2 band : Nat) (sepByA : BST (BST Nat)) :
    LowerBitState → LowerBitState
  | .ok => .ok
  | .fail => .fail
  | .cont off remMask =>
      bcond (Bool.or (Nat.beq remMask 0) (Nat.ble 256 off)) .ok
        (forceNat (Nat.add (Nat.mul band 256) off) fun v =>
         bcond (Nat.ble u v) .ok
           (forceNat (Nat.mod remMask 2) fun bit =>
            forceNat (Nat.div remMask 2) fun nxtMask =>
            forceNat (Nat.add off 1) fun off' =>
            bcond (Nat.beq bit 0)
              (.cont off' nxtMask)
              (bcond (sepBitWithUPow sepByA v u uBand uPow2)
                (.cont off' nxtMask)
                .fail)))

def runLowerBits (step : LowerBitState → LowerBitState) (t : BLoop) :
    LowerBitState → LowerBitState :=
  @BLoop.rec (fun _ => LowerBitState → LowerBitState)
    step
    (fun _ _ ihL ihR st =>
      match ihL st with
      | .ok => .ok
      | .fail => .fail
      | .cont off remMask => ihR (.cont off remMask))
    t

def checkLowerBandBits (u uBand uPow2 band : Nat) (sepByA : BST (BST Nat)) (mask : Nat) : Bool :=
  bcond (Nat.ble u (Nat.mul band 256)) true
    (LowerBitState.isOk
      (runLowerBits (lowerBitStep u uBand uPow2 band sepByA) bLoop9 (.cont 0 mask)))

def checkLowerBandsForU (u uBand uPow2 : Nat) (sepByA : BST (BST Nat))
    (bs0 : List (Nat × Nat)) : Bool :=
  @List.rec (Nat × Nat) (fun _ => Bool)
    true
    (fun bm _ ih =>
      bcond (checkLowerBandBits u uBand uPow2 bm.1 sepByA bm.2) ih false)
    bs0

def lowerSymmStep (uEnd : Nat) (sepByA : BST (BST Nat)) (pow2_256BST : BST Nat) :
    SymmRangeState → SymmRangeState
  | .ok => .ok
  | .fail => .fail
  | .cont u =>
      bcond (Nat.ble uEnd u) .ok
        (match bstEntries (mkDepth 8) (sepByA.getD .empty u) [] with
         | none => .fail
         | some bandList =>
             forceNat (Nat.div u 256) fun uBand =>
             forceNat (pow2_256BST.getD 1 (Nat.mod u 256)) fun uPow2 =>
             bcond (checkLowerBandsForU u uBand uPow2 sepByA bandList)
               (.cont (Nat.add u 1))
               .fail)

def checkLowerSymmRange (nG uLo uCnt : Nat) (sepByA : BST (BST Nat)) : Bool :=
  seqBST pow256BST fun p256 =>
  SymmRangeState.isOk
    (iterateBLoop (lowerSymmStep (capRangeEnd nG uLo uCnt) sepByA p256)
      bLoop13 (.cont uLo))

/-- Check that contiguous `[uLo, uLo + uCnt)` chunks cover `[0, nG)`. -/
def checkRangeCovers (nG : Nat) : Nat → List (Nat × Nat) → Bool
  | cur, [] => Nat.ble nG cur
  | cur, (uLo, uCnt) :: rest =>
      if Nat.ble uLo cur then
        let nxt := Nat.add uLo uCnt
        checkRangeCovers nG (if Nat.ble cur nxt then nxt else cur) rest
      else false

/-! ## 1. Letter Shape Checker (`dim = 1`) -/

def allLetterSepFrom (x : Nat) : List Nat → Bool
  | [] => true
  | y :: ys => if sevenCycleSepBool x y then allLetterSepFrom x ys else false

def checkLetterRowIntra : List Nat → Bool
  | [] => false
  | [x] => Nat.ble (Nat.add x 1) 7
  | x :: y :: rest =>
      if Bool.and (Nat.ble (Nat.add x 1) y) (allLetterSepFrom x (y :: rest)) then
        checkLetterRowIntra (y :: rest)
      else false

def checkLetterCross (xs ys : List Nat) : Bool :=
  let rec go : List Nat → Bool
    | [] => true
    | x :: rxs => if allLetterSepFrom x ys then go rxs else false
  go xs

def checkLetterUpper (nG : Nat) (rowsBST : BST (List Nat)) (sepUpperPacked : BST Nat) :
    Nat → Nat → Bool
  | 0, _ => true
  | k + 1, u =>
      if Nat.ble nG u then true
      else
        match unpackU16Opt (sepUpperPacked.getD 0 u) with
        | none => false
        | some vs =>
            if Bool.not (Bool.and (isStrictAsc vs (Nat.add u 1)) (allLtBound nG vs)) then false
            else
              let ru := rowsBST.getD [] u
              let rec checkVs : List Nat → Bool
                | [] => true
                | v :: rvs =>
                    if checkLetterCross ru (rowsBST.getD [] v) then checkVs rvs else false
              if checkVs vs then checkLetterUpper nG rowsBST sepUpperPacked k (Nat.add u 1)
              else false

def checkLetterRowsAndSizes : List (List Nat) → List Nat → Nat → List (Nat × List Nat) →
    Option (BST (List Nat))
  | [], [], _, acc => some (BST.ofSorted (revList acc []))
  | r :: rrs, sz :: rszs, u, acc =>
      if Bool.and (checkLetterRowIntra r) (Nat.beq (lenList r 0) sz) then
        checkLetterRowsAndSizes rrs rszs (Nat.add u 1) ((u, r) :: acc)
      else none
  | _, _, _, _ => none

def checkLetterShape (nG : Nat) (rows : List (List Nat)) (sizes : List Nat)
    (sepUpperPacked : BST Nat) (sepByA : BST (BST Nat)) : Bool :=
  if Bool.not (Nat.beq (lenList rows 0) nG) then false
  else
    match checkLetterRowsAndSizes rows sizes 0 [] with
    | none => false
    | some rowsBST =>
        Bool.and (checkLetterUpper nG rowsBST sepUpperPacked nG 0)
          (checkBandsMatchUpperRange nG 0 nG sepUpperPacked sepByA)

/-! ## 2. Mixed Shape Checker (Disjoint Union Over Equal-Dimension Source Shapes) -/

def mixedTermPairSep (srcSeps : List (BST (BST Nat))) (pow2_256BST : BST Nat)
    (t1 t2 : Nat × Nat) : Bool :=
  let (s1, i1) := t1
  let (s2, i2) := t2
  if Nat.beq s1 s2 then
    sepBitFast (listGetD .empty srcSeps s1) pow2_256BST i1 i2
  else false

def allMixedSepFrom (srcSeps : List (BST (BST Nat))) (pow2_256BST : BST Nat)
    (t : Nat × Nat) : List (Nat × Nat) → Bool
  | [] => true
  | t' :: rest =>
      if mixedTermPairSep srcSeps pow2_256BST t t' then
        allMixedSepFrom srcSeps pow2_256BST t rest
      else false

def checkMixedRowIntra (srcCounts : List Nat) (srcSizes : List (BST Nat))
    (srcSeps : List (BST (BST Nat))) (pow2_256BST : BST Nat) :
    List (Nat × Nat) → Nat → Option Nat
  | [], _ => none
  | [(s, i)], acc =>
      let nS := listGetD 0 srcCounts s
      if Nat.ble (Nat.add i 1) nS then
        let sz := (listGetD .empty srcSizes s).getD 0 i
        some (Nat.add acc sz)
      else none
  | (s1, i1) :: (s2, i2) :: rest, acc =>
      let nS := listGetD 0 srcCounts s1
      let ordOk := if Nat.beq s1 s2 then Nat.ble (Nat.add i1 1) i2 else Nat.ble (Nat.add s1 1) s2
      if Bool.and (Nat.ble (Nat.add i1 1) nS)
          (Bool.and ordOk (allMixedSepFrom srcSeps pow2_256BST (s1, i1) ((s2, i2) :: rest))) then
        let sz := (listGetD .empty srcSizes s1).getD 0 i1
        checkMixedRowIntra srcCounts srcSizes srcSeps pow2_256BST ((s2, i2) :: rest) (Nat.add acc sz)
      else none

def checkMixedCross (srcSeps : List (BST (BST Nat))) (pow2_256BST : BST Nat)
    (ru rv : List (Nat × Nat)) : Bool :=
  let rec go : List (Nat × Nat) → Bool
    | [] => true
    | t :: rts => if allMixedSepFrom srcSeps pow2_256BST t rv then go rts else false
  go ru

def checkMixedRowsAndSizes (srcCounts : List Nat) (srcSizes : List (BST Nat))
    (srcSeps : List (BST (BST Nat))) (pow2_256BST : BST Nat) :
    List (List (Nat × Nat)) → List Nat → Nat → List (Nat × List (Nat × Nat)) →
    Option (BST (List (Nat × Nat)))
  | [], [], _, acc => some (BST.ofSorted (revList acc []))
  | r :: rrs, sz :: rszs, u, acc =>
      match checkMixedRowIntra srcCounts srcSizes srcSeps pow2_256BST r 0 with
      | some calcSz =>
          if Nat.beq calcSz sz then
            checkMixedRowsAndSizes srcCounts srcSizes srcSeps pow2_256BST rrs rszs
              (Nat.add u 1) ((u, r) :: acc)
          else none
      | none => none
  | _, _, _, _ => none

def checkMixedUpper (nG : Nat) (srcSeps : List (BST (BST Nat))) (pow2_256BST : BST Nat)
    (rowsBST : BST (List (Nat × Nat))) (sepUpperPacked : BST Nat) : Nat → Nat → Bool
  | 0, _ => true
  | k + 1, u =>
      if Nat.ble nG u then true
      else
        match unpackU16Opt (sepUpperPacked.getD 0 u) with
        | none => false
        | some vs =>
            if Bool.not (Bool.and (isStrictAsc vs (Nat.add u 1)) (allLtBound nG vs)) then false
            else
              let ru := rowsBST.getD [] u
              let rec checkVs : List Nat → Bool
                | [] => true
                | v :: rvs =>
                    if checkMixedCross srcSeps pow2_256BST ru (rowsBST.getD [] v) then checkVs rvs
                    else false
              if checkVs vs then checkMixedUpper nG srcSeps pow2_256BST rowsBST sepUpperPacked k (Nat.add u 1)
              else false

def checkMixedShape (nG : Nat) (srcCounts : List Nat) (srcSizes : List (BST Nat))
    (srcSeps : List (BST (BST Nat))) (rows : List (List (Nat × Nat))) (sizes : List Nat)
    (sepUpperPacked : BST Nat) (sepByA : BST (BST Nat)) : Bool :=
  if Bool.not (Bool.and (Nat.beq (lenList rows 0) nG)
      (Bool.and (Nat.beq (lenList srcCounts 0) (lenList srcSizes 0))
        (Nat.beq (lenList srcCounts 0) (lenList srcSeps 0)))) then false
  else
    seqBST pow256BST fun p256 =>
    match checkMixedRowsAndSizes srcCounts srcSizes srcSeps p256 rows sizes 0 [] with
    | none => false
    | some rowsBST =>
        seqBST rowsBST fun rowsF =>
        Bool.and (checkMixedUpper nG srcSeps p256 rowsF sepUpperPacked nG 0)
          (checkBandsMatchUpperRange nG 0 nG sepUpperPacked sepByA)

/-! ## 3a. Product Cardinality Checker & Direct Small-Product Checker -/

def evalProdRowSize (sizesL sizesR : BST Nat) (row0 : List (Nat × Nat)) : Nat → Nat :=
  @List.rec (Nat × Nat) (fun _ => Nat → Nat)
    (fun acc => acc)
    (fun p _ ih acc =>
      let termSz := Nat.mul (sizesL.getD 0 p.1) (sizesR.getD 0 p.2)
      forceNat (Nat.add acc termSz) fun acc' =>
      ih acc')
    row0

inductive ProdSizeState where
  | ok
  | fail
  | cont (u : Nat)

instance : LoopState ProdSizeState where
  branchLoop s k := match s with
    | .ok => .ok
    | .fail => .fail
    | .cont u => forceNat u fun u' => k (.cont u')

def ProdSizeState.isOk : ProdSizeState → Bool
  | .ok => true
  | _ => false

def prodSizeStep (nL nR uEnd : Nat) (sizesL sizesR sizesG rowsPacked : BST Nat) :
    ProdSizeState → ProdSizeState
  | .ok => .ok
  | .fail => .fail
  | .cont u =>
      if Nat.ble uEnd u then .ok
      else
        let row := unpackPairsFO (rowsPacked.getD 0 u)
        if Bool.or row.isEmpty (Bool.or (Bool.not (isStrictPairs row)) (Bool.not (allPairsBound nL nR row))) then
          .fail
        else
          let calcSz := evalProdRowSize sizesL sizesR row 0
          if Nat.beq calcSz (sizesG.getD 0 u) then .cont (Nat.add u 1) else .fail

/-- Verifies for `u ∈ [uLo, min(nG, uLo + uCnt))` that `row[u]` is non-empty, strictly sorted,
within `[0, nL) × [0, nR)`, and `sizesG[u] = ∑ (a, b) ∈ row[u], sizesL[a] * sizesR[b]`. -/
def checkProductSizesRange (nL nR nG uLo uCnt : Nat) (sizesL sizesR sizesG rowsPacked : BST Nat) : Bool :=
  ProdSizeState.isOk
    (iterateBLoop (prodSizeStep nL nR (capRangeEnd nG uLo uCnt) sizesL sizesR sizesG rowsPacked)
      bLoop13 (.cont uLo))

def prodTermPairSep (sepLByA sepRByA : BST (BST Nat)) (pow2_256BST : BST Nat)
    (t1 t2 : Nat × Nat) : Bool :=
  Bool.or (sepBitFast sepLByA pow2_256BST t1.1 t2.1)
          (sepBitFast sepRByA pow2_256BST t1.2 t2.2)

def allProdSepFrom (sepLByA sepRByA : BST (BST Nat)) (pow2_256BST : BST Nat)
    (t : Nat × Nat) : List (Nat × Nat) → Bool
  | [] => true
  | t' :: rest =>
      if prodTermPairSep sepLByA sepRByA pow2_256BST t t' then
        allProdSepFrom sepLByA sepRByA pow2_256BST t rest
      else false

def checkProdRowIntraDirect (sepLByA sepRByA : BST (BST Nat)) (pow2_256BST : BST Nat) :
    List (Nat × Nat) → Bool
  | [] => true
  | t :: rest =>
      if allProdSepFrom sepLByA sepRByA pow2_256BST t rest then
        checkProdRowIntraDirect sepLByA sepRByA pow2_256BST rest
      else false

def checkProdCrossDirect (sepLByA sepRByA : BST (BST Nat)) (pow2_256BST : BST Nat)
    (ru rv : List (Nat × Nat)) : Bool :=
  let rec go : List (Nat × Nat) → Bool
    | [] => true
    | t :: rts =>
        if allProdSepFrom sepLByA sepRByA pow2_256BST t rv then go rts else false
  go ru

inductive DirectProdState where
  | ok
  | fail
  | cont (u : Nat)

instance : LoopState DirectProdState where
  branchLoop s k := match s with
    | .ok => .ok
    | .fail => .fail
    | .cont u => forceNat u fun u' => k (.cont u')

def DirectProdState.isOk : DirectProdState → Bool
  | .ok => true
  | _ => false

def directProdStep (nG uEnd : Nat) (sepLByA sepRByA : BST (BST Nat)) (pow2_256BST : BST Nat)
    (rowsPacked sepUpperPacked : BST Nat) : DirectProdState → DirectProdState
  | .ok => .ok
  | .fail => .fail
  | .cont u =>
      if Nat.ble uEnd u then .ok
      else
        let ru := unpackPairsFO (rowsPacked.getD 0 u)
        if Bool.not (checkProdRowIntraDirect sepLByA sepRByA pow2_256BST ru) then .fail
        else
          match unpackU16Opt (sepUpperPacked.getD 0 u) with
          | none => .fail
          | some vs =>
              if Bool.not (Bool.and (isStrictAsc vs (Nat.add u 1)) (allLtBound nG vs)) then .fail
              else
                let rec checkVs : List Nat → Bool
                  | [] => true
                  | v :: rvs =>
                      let rv := unpackPairsFO (rowsPacked.getD 0 v)
                      if checkProdCrossDirect sepLByA sepRByA pow2_256BST ru rv then checkVs rvs
                      else false
                if checkVs vs then .cont (Nat.add u 1) else .fail

/-- Direct zero-hint product checker for small product shapes over `u ∈ [uLo, min(nG, uLo + uCnt))`. -/
def checkDirectProductRange (nG uLo uCnt : Nat) (sepLByA sepRByA : BST (BST Nat))
    (rowsPacked sepUpperPacked : BST Nat) : Bool :=
  seqBST pow256BST fun p256 =>
  DirectProdState.isOk
    (iterateBLoop (directProdStep nG (capRangeEnd nG uLo uCnt) sepLByA sepRByA p256 rowsPacked sepUpperPacked)
      bLoop11 (.cont uLo))

/-! ## 3b. Hinted 2D Horner-Kronecker Tile Checker (`Q = 64, P = 4`) & Tile Coverage -/

/-- Verify that every entry `b1` unpacked from `sepRPacked[b]` satisfies `sepBit sepRByA b b1 = true`
so `sepRPacked` is a sound subset of `sepRByA`. -/
inductive CheckRPackedState where
  | ok
  | fail
  | cont (b : Nat)

instance : LoopState CheckRPackedState where
  branchLoop s k := match s with
    | .ok => .ok
    | .fail => .fail
    | .cont b => forceNat b fun b' => k (.cont b')

def CheckRPackedState.isOk : CheckRPackedState → Bool
  | .ok => true
  | _ => false

def checkRPackedStep (nR : Nat) (sepRPacked : BST Nat) (sepRByA : BST (BST Nat))
    (pow2_256BST : BST Nat) : CheckRPackedState → CheckRPackedState
  | .ok => .ok
  | .fail => .fail
  | .cont b =>
      if Nat.ble nR b then .ok
      else
        match unpackU16Opt (sepRPacked.getD 0 b) with
        | none => .fail
        | some bs =>
            if Bool.not (Bool.and (isStrictAsc bs 0) (allLtBound nR bs)) then .fail
            else
              let rec allSep : List Nat → Bool
                | [] => true
                | b1 :: rbs =>
                    if sepBitFast sepRByA pow2_256BST b b1 then allSep rbs else false
              if allSep bs then .cont (Nat.add b 1) else .fail

def checkRPackedSound (nR : Nat) (sepRPacked : BST Nat) (sepRByA : BST (BST Nat)) : Bool :=
  seqBST pow256BST fun p256 =>
  CheckRPackedState.isOk
    (iterateBLoop (checkRPackedStep nR sepRPacked sepRByA p256) bLoop13 (.cont 0))

def finishZeroPad (k0 : Nat) : List Nat → List Nat :=
  @Nat.rec (fun _ => List Nat → List Nat)
    (fun revAcc => revList revAcc [])
    (fun _ ih revAcc => ih (0 :: revAcc))
    k0

inductive EvalKJ64State where
  | fail
  | done (wChunks : List Nat) (cnt : Nat)
  | cont (n minCode curC curW cntAcc : Nat) (revChunks : List Nat)

instance : LoopState EvalKJ64State where
  branchLoop s k := match s with
    | .fail => .fail
    | .done wc c => .done wc c
    | .cont n minCode curC curW cntAcc revChunks =>
        forceNat cntAcc fun cnt' => k (.cont n minCode curC curW cnt' revChunks)

def EvalKJ64State.toOption : EvalKJ64State → Option (List Nat × Nat)
  | .done wc c => some (wc, c)
  | _ => none

def evalKJ64Step (b1 nCols nChunks vCnt : Nat) (avBST powBBST powX64BST : BST Nat)
    (vRowsBST : BST (List (Nat × Nat))) : EvalKJ64State → EvalKJ64State
  | .fail => .fail
  | .done wc c => .done wc c
  | .cont n minCode curC curW cntAcc revChunks =>
      bcond (Nat.beq n 0)
        (let remPad := Nat.sub nChunks (Nat.add curC 1)
         .done (finishZeroPad remPad (curW :: revChunks)) cntAcc)
        (let rem := Nat.mod n 16777216
         bcond (Nat.beq rem 0)
           (let remPad := Nat.sub nChunks (Nat.add curC 1)
            .done (finishZeroPad remPad (curW :: revChunks)) cntAcc)
           (let code := Nat.sub rem 1
            bcond (Bool.not (Nat.ble minCode code)) .fail
              (let k := Nat.div code 256
               let j := Nat.mod code 256
               let kChunk := Nat.div k 64
               bcond (Nat.ble (Nat.add curC 1) kChunk)
                 (forceNat (Nat.add curC 1) fun curC' =>
                  .cont n minCode curC' 0 cntAcc (curW :: revChunks))
                 (bcond (Bool.not (Bool.and (Nat.ble (Nat.add k 1) nCols) (Nat.ble (Nat.add j 1) vCnt))) .fail
                   (let a1 := avBST.getD 65537 k
                    bcond (Bool.not (memPair a1 b1 (vRowsBST.getD [] j))) .fail
                      (let term := Nat.mul (powBBST.getD 0 j) (powX64BST.getD 0 (Nat.mod k 64))
                       forceNat (Nat.add curW term) fun w' =>
                       forceNat (Nat.div n 16777216) fun n' =>
                       forceNat (Nat.add code 1) fun minCode' =>
                       forceNat (Nat.add cntAcc 1) fun cnt' =>
                       .cont n' minCode' curC w' cnt' revChunks))))))

def buildWPolyChunks64 (tLoop : BLoop) (nCols nChunks vCnt : Nat)
    (avBST powBBST powX64BST : BST Nat)
    (vRowsBST : BST (List (Nat × Nat))) (bvs0 : List (Nat × Nat)) :
    Nat → List Nat → Nat → List (Nat × List Nat) →
    Option (BST (List Nat) × List Nat × Nat) :=
  @List.rec (Nat × Nat)
    (fun _ => Nat → List Nat → Nat → List (Nat × List Nat) → Option (BST (List Nat) × List Nat × Nat))
    (fun _ wTot cnt acc => some (BST.ofSorted (revList acc []), wTot, cnt))
    (fun p _ ih minB wTot cnt acc =>
      let b1 := p.1; let kjPacked := p.2
      if Bool.or (Bool.not (Nat.ble minB b1)) (Nat.beq kjPacked 0) then none
      else
        match EvalKJ64State.toOption
            (iterateBLoop (evalKJ64Step b1 nCols nChunks vCnt avBST powBBST powX64BST vRowsBST)
              tLoop (.cont kjPacked 0 0 0 cnt [])) with
        | some (wChunks, cnt') =>
            seqList wChunks fun wcF =>
            seqList (zipAddList wTot wcF) fun wTot' =>
            ih (Nat.add b1 1) wTot' cnt' ((b1, wcF) :: acc)
        | none => none)
    bvs0

inductive SubRState where
  | fail
  | done (res : List Nat)
  | cont (n : Nat) (acc : List Nat)

instance : LoopState SubRState where
  branchLoop s k := match s with
    | .fail => .fail
    | .done r => .done r
    | .cont n acc => seqList acc fun accF => forceNat n fun n' => k (.cont n' accF)

def SubRState.toOption : SubRState → Option (List Nat)
  | .done r => some r
  | _ => none

def subRStep (selfB : Nat) (wPolyBST : BST (List Nat)) : SubRState → SubRState
  | .fail => .fail
  | .done r => .done r
  | .cont n acc =>
      bcond (Nat.beq n 0) (.done acc)
        (let rem := Nat.mod n 65536
         bcond (Nat.beq rem 0) (.done acc)
           (let b1 := Nat.sub rem 1
            forceNat (Nat.div n 65536) fun n' =>
            bcond (Nat.beq b1 selfB) .fail
              (let wp := wPolyBST.getD [] b1
               bcond wp.isEmpty (.cont n' acc)
                 (seqList (zipSubList acc wp) fun acc' => .cont n' acc'))))

inductive SubLMaskState where
  | fail
  | done (res : List Nat)
  | cont (ksN minK curBand bandMask curC curP : Nat) (remBase revChunks : List Nat)

instance : LoopState SubLMaskState where
  branchLoop s k := match s with
    | .fail => .fail
    | .done r => .done r
    | .cont ksN minK curBand bandMask curC curP remBase revChunks =>
        forceNat curP fun curP' =>
        k (.cont ksN minK curBand bandMask curC curP' remBase revChunks)

def SubLMaskState.toOption : SubLMaskState → Option (List Nat)
  | .done r => some r
  | _ => none

def finishBaseTail (bs0 : List Nat) : List Nat → List Nat :=
  @List.rec Nat (fun _ => List Nat → List Nat)
    (fun revAcc => revList revAcc [])
    (fun b _ ih revAcc => ih (b :: revAcc))
    bs0

def subLMaskStep (selfA nCols : Nat) (avBST pow2_256BST powX64BST aBands : BST Nat) :
    SubLMaskState → SubLMaskState
  | .fail => .fail
  | .done r => .done r
  | .cont ksN minK curBand bandMask curC curP remBase revChunks =>
      bcond (Nat.beq ksN 0) (.done (finishBaseTail remBase (curP :: revChunks)))
        (let rem := Nat.mod ksN 65536
         bcond (Nat.beq rem 0) (.done (finishBaseTail remBase (curP :: revChunks)))
           (let k := Nat.sub rem 1
            bcond (Bool.not (Bool.and (Nat.ble minK k) (Nat.ble (Nat.add k 1) nCols))) .fail
              (let kChunk := Nat.div k 64
               bcond (Nat.ble (Nat.add curC 1) kChunk)
                 (match remBase with
                  | [] => .fail
                  | nxtB :: rBase =>
                      forceNat (Nat.add curC 1) fun curC' =>
                      .cont ksN minK curBand bandMask curC' nxtB rBase (curP :: revChunks))
                 (let a1 := avBST.getD 65537 k
                  bcond (Bool.or (Nat.beq a1 65537) (Nat.beq a1 selfA)) .fail
                    (forceNat (Nat.div a1 256) fun band =>
                     forceNat (bcond (Nat.beq band curBand) bandMask (aBands.getD 0 band)) fun bMask =>
                     let p2 := pow2_256BST.getD 1 (Nat.mod a1 256)
                     bcond (Bool.not (Nat.beq (Nat.mod (Nat.div bMask p2) 2) 1)) .fail
                       (let xk := powX64BST.getD 0 (Nat.sub 63 (Nat.mod k 64))
                        forceNat (Nat.sub curP xk) fun curP' =>
                        forceNat (Nat.div ksN 65536) fun ksN' =>
                        forceNat (Nat.add k 1) fun minK' =>
                        .cont ksN' minK' band bMask curC curP' remBase revChunks))))))

def buildPreL64 (tLoop : BLoop) (nCols : Nat) (baseChunks : List Nat)
    (avBST pow2_256BST powX64BST : BST Nat)
    (sepLByA : BST (BST Nat)) (aus0 : List (Nat × Nat)) :
    Nat → List (Nat × List Nat) → Option (BST (List Nat)) :=
  @List.rec (Nat × Nat)
    (fun _ => Nat → List (Nat × List Nat) → Option (BST (List Nat)))
    (fun _ acc => some (BST.ofSorted (revList acc [])))
    (fun p _ ih minA acc =>
      let a := p.1; let ksPacked := p.2
      bcond (Bool.not (Nat.ble minA a)) none
        (bcond (Nat.beq ksPacked 0)
          (ih (Nat.add a 1) ((a, baseChunks) :: acc))
          (match baseChunks with
           | [] => none
           | b0 :: rBase =>
               seqBST (sepLByA.getD .empty a) fun aBands =>
               match SubLMaskState.toOption
                   (iterateBLoop (subLMaskStep a nCols avBST pow2_256BST powX64BST aBands)
                     tLoop (.cont ksPacked 0 65536 0 0 b0 rBase [])) with
               | some chunks =>
                   seqList chunks fun chF =>
                   ih (Nat.add a 1) ((a, chF) :: acc)
               | none => none)))
    aus0

def popPackRows (rs0 : List (List Nat)) : List Nat × List (List Nat) :=
  @List.rec (List Nat) (fun _ => List Nat × List (List Nat))
    ([], [])
    (fun r _ ih =>
      seqProd (match r with | [] => (0, []) | x :: rxs => (x, rxs)) fun h t =>
      seqProd ih fun hs ts =>
      (h :: hs, t :: ts))
    rs0

def packFourRowsZ (Z : Nat) : List Nat → Nat
  | [] => 0
  | [r0] => r0
  | [r0, r1] => Nat.add r0 (Nat.mul Z r1)
  | [r0, r1, r2] => Nat.add r0 (Nat.mul Z (Nat.add r1 (Nat.mul Z r2)))
  | r0 :: r1 :: r2 :: r3 :: _ =>
      Nat.add r0 (Nat.mul Z (Nat.add r1 (Nat.mul Z (Nat.add r2 (Nat.mul Z r3)))))

def extractAddDots (Xprev X Z : Nat) (as0 : List Nat) : Nat → List Nat :=
  @List.rec Nat (fun _ => Nat → List Nat)
    (fun _ => [])
    (fun a0 _ ih cur =>
      let chunk := Nat.mod cur Z
      let dot := Nat.mod (Nat.div chunk Xprev) X
      forceNat (Nat.add a0 dot) fun s =>
      seqList (ih (Nat.div cur Z)) fun tl =>
      s :: tl)
    as0

def dotBatch64 (Xprev X Z : Nat) (curRows0 : List (List Nat)) (bs0 : List Nat) (acc0 : List Nat) :
    List Nat :=
  @List.rec Nat (fun _ => List (List Nat) → List Nat → List Nat)
    (fun _ acc => acc)
    (fun b _ ih curRows acc =>
      seqProd (popPackRows curRows) fun rps remRows =>
      forceNat (packFourRowsZ Z rps) fun mA =>
      forceNat (Nat.mul mA b) fun prod =>
      seqList (extractAddDots Xprev X Z acc prod) fun acc' =>
      ih remRows acc')
    bs0 curRows0 acc0

def takeDrop4 {α : Type} : List α → List α × List α
  | a0 :: a1 :: a2 :: a3 :: rest => ([a0, a1, a2, a3], rest)
  | xs => (xs, [])

def pushBatchPairs (as0 : List Nat) : List Nat → List (Nat × Nat) → List (Nat × Nat) :=
  @List.rec Nat (fun _ => List Nat → List (Nat × Nat) → List (Nat × Nat))
    (fun _ acc => acc)
    (fun a _ ih zs acc =>
      match zs with
      | [] => acc
      | z :: rzs =>
          forceNat (Nat.add z 1) fun z1 =>
          ih rzs ((a, z1) :: acc))
    as0

def lookupBatchRows (preLBST : BST (List Nat)) (as0 : List Nat) : Option (List (List Nat)) :=
  @List.rec Nat (fun _ => Option (List (List Nat)))
    (some [])
    (fun a _ ih =>
      let r := preLBST.getD [] a
      bcond r.isEmpty none
        (match ih with
         | none => none
         | some rs => some (r :: rs)))
    as0

inductive Mul4State where
  | fail
  | done (pairs : List (Nat × Nat))
  | cont (qAs : List Nat) (revPairs : List (Nat × Nat))

instance : LoopState Mul4State where
  branchLoop s k := match s with
    | .fail => .fail
    | .done p => .done p
    | .cont qAs revPairs => k (.cont qAs revPairs)

def Mul4State.toOption : Mul4State → Option (List (Nat × Nat))
  | .done p => some p
  | _ => none

def mul4Step (Xprev X Z : Nat) (preB : List Nat) (preLBST : BST (List Nat)) : Mul4State → Mul4State
  | .fail => .fail
  | .done p => .done p
  | .cont [] revPairs => .done (revList revPairs [])
  | .cont qAs revPairs =>
      seqProd (takeDrop4 qAs) fun batchAs restAs =>
      match lookupBatchRows preLBST batchAs with
      | none => .fail
      | some batchRows =>
          seqList (repVal (lenList batchAs 0) 0) fun initAcc =>
          seqList (dotBatch64 Xprev X Z batchRows preB initAcc) fun zs =>
          seqList (pushBatchPairs batchAs zs revPairs) fun revPairs' =>
          bcond restAs.isEmpty (.done (revList revPairs' [])) (.cont restAs revPairs')

def evalAllBu64 (tUnpack tLoop : BLoop) (Xprev X Z : Nat) (wTot : List Nat)
    (wPolyBST : BST (List Nat)) (sepRPacked : BST Nat) (preLBST : BST (List Nat))
    (bus0 : List (Nat × Nat)) : Nat → List (Nat × BST Nat) → Option (BST (BST Nat)) :=
  @List.rec (Nat × Nat)
    (fun _ => Nat → List (Nat × BST Nat) → Option (BST (BST Nat)))
    (fun _ acc => some (BST.ofSorted (revList acc [])))
    (fun p _ ih minB acc =>
      let b := p.1; let qAsPacked := p.2
      bcond (Bool.not (Nat.ble minB b)) none
        (match unpackU16With tUnpack qAsPacked with
         | none => none
         | some qAs =>
             bcond (Bool.or qAs.isEmpty
                 (Bool.or (Bool.not (isStrictAsc qAs 0)) (Bool.not (Nat.ble (lenList qAs 0) 8191))))
               none
               (match SubRState.toOption
                   (iterateBLoop (subRStep b wPolyBST) tLoop (.cont (sepRPacked.getD 0 b) wTot)) with
                | some preB =>
                    seqList preB fun preB =>
                    match Mul4State.toOption
                        (iterateBLoop (mul4Step Xprev X Z preB preLBST) tLoop (.cont qAs [])) with
                    | some azPairs =>
                        let inner := BST.ofSorted azPairs
                        seqBST inner fun inF =>
                        ih (Nat.add b 1) ((b, inF) :: acc)
                    | none => none
                | none => none)))
    bus0

inductive BuildVRState where
  | fail
  | done (pairs : List (Nat × List (Nat × Nat))) (tot maxLen : Nat)
  | cont (j tot maxLen : Nat) (acc : List (Nat × List (Nat × Nat)))

instance : LoopState BuildVRState where
  branchLoop s k := match s with
    | .fail => .fail
    | .done p t m => .done p t m
    | .cont j tot maxLen acc => forceNat tot fun tot' => k (.cont j tot' maxLen acc)

def BuildVRState.toOption : BuildVRState → Option (List (Nat × List (Nat × Nat)) × Nat × Nat)
  | .done p t m => some (p, t, m)
  | _ => none

def buildVRStep (vCnt vLo : Nat) (rowsPacked : BST Nat) : BuildVRState → BuildVRState
  | .fail => .fail
  | .done p t m => .done p t m
  | .cont j tot maxLen acc =>
      bcond (Nat.ble vCnt j) (.done (revList acc []) tot maxLen)
        (seqList (unpackPairsFO (rowsPacked.getD 0 (Nat.add vLo j))) fun row =>
         bcond (Bool.not (isStrictPairs row)) .fail
           (forceNat (lenList row 0) fun len =>
            forceNat (bcond (Nat.ble maxLen len) len maxLen) fun maxLen' =>
            forceNat (Nat.add j 1) fun j' =>
            forceNat (Nat.add tot len) fun tot' =>
            .cont j' tot' maxLen' ((j, row) :: acc)))

def sumRowZ (zByBBST : BST (BST Nat)) (row0 : List (Nat × Nat)) : Nat → Option Nat :=
  @List.rec (Nat × Nat) (fun _ => Nat → Option Nat)
    (fun acc => some acc)
    (fun p _ ih acc =>
      let zv1 := (zByBBST.getD .empty p.2).getD 0 p.1
      bcond (Nat.beq zv1 0) none
        (forceNat (Nat.add acc (Nat.sub zv1 1)) fun acc' =>
         ih acc'))
    row0

def checkSliceMaskLanes (fuel : Nat) (Yu uIdx vLo B : Nat) (powBBST : BST Nat) :
    Nat → Nat → Bool :=
  @Nat.rec (fun _ => Nat → Nat → Bool)
    (fun _ remMask => Nat.beq remMask 0)
    (fun _ ih j remMask =>
      bcond (Nat.beq remMask 0) true
        (forceNat (Nat.mod remMask 2) fun bit =>
         forceNat (Nat.div remMask 2) fun nxtMask =>
         forceNat (Nat.add j 1) fun j' =>
         bcond (Bool.or (Nat.beq bit 0) (Nat.ble (Nat.add vLo j) uIdx))
           (ih j' nxtMask)
           (let pV := powBBST.getD 0 j
            bcond (Nat.beq (Nat.mod (Nat.div Yu pV) B) 0) (ih j' nxtMask) false)))
    fuel

inductive VerifyUState where
  | ok
  | fail
  | cont (uIdx : Nat)

instance : LoopState VerifyUState where
  branchLoop s k := match s with
    | .ok => .ok
    | .fail => .fail
    | .cont uIdx => forceNat uIdx fun u' => k (.cont u')

def VerifyUState.isOk : VerifyUState → Bool
  | .ok => true
  | _ => false

def verifyUStep (uEnd vLo vHi vCnt vBand vShift vMaskMod B maxVRowLen : Nat)
    (rowsPacked : BST Nat) (sepGByA : BST (BST Nat)) (powBBST : BST Nat)
    (zByBBST : BST (BST Nat)) : VerifyUState → VerifyUState
  | .ok => .ok
  | .fail => .fail
  | .cont uIdx =>
      bcond (Nat.ble uEnd uIdx) .ok
        (let bandMask := (sepGByA.getD .empty uIdx).getD 0 vBand
         forceNat (Nat.mod (Nat.div bandMask vShift) vMaskMod) fun sliceMask =>
         let isDiag := Bool.and (Nat.ble vLo uIdx) (Nat.ble (Nat.add uIdx 1) vHi)
         bcond (Bool.and (Bool.not isDiag) (Nat.beq sliceMask 0))
           (.cont (Nat.add uIdx 1))
           (let row := unpackPairsFO (rowsPacked.getD 0 uIdx)
            forceNat (lenList row 0) fun rowLen =>
            -- Runtime non-overflow guard: rowLen * maxVRowLen < B!
            bcond (Bool.or (Bool.not (isStrictPairs row))
                (Bool.not (Nat.ble (Nat.add (Nat.mul rowLen maxVRowLen) 1) B)))
              .fail
              (match sumRowZ zByBBST row 0 with
               | none => .fail
               | some Yu =>
                   let diagOk :=
                     bcond isDiag
                       (let pU := powBBST.getD 0 (Nat.sub uIdx vLo)
                        Nat.beq (Nat.mod (Nat.div Yu pU) B) rowLen)
                       true
                   let sepOk := checkSliceMaskLanes vCnt Yu uIdx vLo B powBBST 0 sliceMask
                   bcond (Bool.and diagOk sepOk) (.cont (Nat.add uIdx 1)) .fail)))

def checkProductTileAux (loop8 loop11 loop12 loop13 : BLoop) (p256 : BST Nat)
    (sepLByA : BST (BST Nat)) (sepRPacked rowsPacked : BST Nat) (sepGByA : BST (BST Nat))
    (nG uLo uCnt vLo V wBits : Nat)
    (actAvPacked : Nat)
    (bvGroups : List (Nat × Nat))
    (auHints : List (Nat × Nat))
    (buGroups : List (Nat × Nat)) : Bool :=
  let vHi := capRangeEnd nG vLo V
  let uEnd := capRangeEnd vHi uLo uCnt
  bcond (Bool.or (Nat.ble vHi vLo) (Nat.ble uEnd uLo)) true
    (bcond (Bool.or (Bool.not (Nat.ble V 64))
        (Bool.or (Nat.beq wBits 0)
          (Bool.not (Nat.beq (Nat.div vLo 256) (Nat.div (Nat.sub vHi 1) 256))))) false
      (let vCnt := Nat.sub vHi vLo
       forceNat (Nat.div vLo 256) fun vBand =>
       forceNat (p256.getD 1 (Nat.mod vLo 256)) fun vShift =>
       forceNat (Nat.pow 2 vCnt) fun vMaskMod =>
       forceNat (Nat.pow 2 wBits) fun B =>
       forceNat (Nat.pow B V) fun bPowV =>
       forceNat (Nat.pow 2 (Nat.add (Nat.mul V wBits) 18)) fun X =>
       seqBST (buildSmallPowBST V B) fun powBBST =>
       match BuildVRState.toOption (iterateBLoop (buildVRStep vCnt vLo rowsPacked) loop8 (.cont 0 0 0 [])) with
       | some (vRowsPairs, expectedVTerms, maxVRowLen) =>
           bcond (Nat.beq expectedVTerms 0) true
             -- Runtime non-overflow guard: expectedVTerms * B^V < X!
             (bcond (Bool.not (Nat.ble (Nat.add (Nat.mul expectedVTerms bPowV) 1) X)) false
               (match unpackU16With loop13 actAvPacked with
                | none => false
                | some activeAv =>
                    let nCols := lenList activeAv 0
                    bcond (Bool.or (Nat.beq nCols 0)
                        (Bool.or (Bool.not (Nat.ble nCols 8191)) (Bool.not (isStrictAsc activeAv 0))))
                      false
                      (forceNat (Nat.div (Nat.add nCols 63) 64) fun nChunks =>
                       seqBST (BST.ofSorted (numberList activeAv 0 [])) fun avBST =>
                       seqBST (buildSmallPowBST 65 X) fun powX64BST =>
                       seqBST (BST.ofSorted vRowsPairs) fun vRowsBST =>
                       seqList (repVal nChunks 0) fun initWTot =>
                       bcond (Bool.not (Nat.ble (lenList bvGroups 0) 8191)) false
                         (match buildWPolyChunks64 loop12 nCols nChunks vCnt avBST powBBST powX64BST vRowsBST
                             bvGroups 0 initWTot 0 [] with
                          | none => false
                          | some (wPolyBST, wTot, verifiedVTerms) =>
                              seqBST wPolyBST fun wPolyBST =>
                              seqList wTot fun wTot =>
                              bcond (Bool.or (Bool.not (Nat.beq verifiedVTerms expectedVTerms))
                                  (Bool.not (Nat.ble (lenList auHints 0) 8191)))
                                false
                                (forceNat (powX64BST.getD 0 64) fun x64 =>
                                 forceNat (Nat.div (Nat.sub x64 1) (Nat.sub X 1)) fun allOnes64 =>
                                 seqList (repVal nChunks allOnes64) fun baseChunks =>
                                 match buildPreL64 loop11 nCols baseChunks avBST p256 powX64BST sepLByA
                                     auHints 0 [] with
                                 | none => false
                                 | some preLBST =>
                                     seqBST preLBST fun preLBST =>
                                     bcond (Bool.not (Nat.ble (lenList buGroups 0) 8191)) false
                                       (forceNat (powX64BST.getD 0 63) fun Xprev =>
                                        forceNat (Nat.mul x64 x64) fun Z =>
                                        match evalAllBu64 loop13 loop11 Xprev X Z wTot wPolyBST sepRPacked preLBST
                                            buGroups 0 [] with
                                        | none => false
                                        | some zByBBST =>
                                            seqBST zByBBST fun zByBBST =>
                                            VerifyUState.isOk
                                              (iterateBLoop
                                                (verifyUStep uEnd vLo vHi vCnt vBand vShift vMaskMod B maxVRowLen
                                                  rowsPacked sepGByA powBBST zByBBST)
                                                loop13 (.cont uLo))))))))
       | none => false))

/-- Hinted `2D` Horner-Kronecker tile verifier for `u ∈ [uLo, min(uLo + uCnt, vHi))` against
`v ∈ [vLo, min(vLo + V, nG))` directly against `sepGByA`'s `256`-bit band masks, guarded by
runtime non-overflow checks `expectedVTerms * B^V < X` and `|row[u]| * max_{v ∈ slice} |row[v]| < B`. -/
def checkProductTile (sepLByA : BST (BST Nat)) (sepRPacked rowsPacked : BST Nat)
    (sepGByA : BST (BST Nat))
    (nG uLo uCnt vLo V wBits : Nat)
    (actAvPacked : Nat)
    (bvGroups : List (Nat × Nat))
    (auHints : List (Nat × Nat))
    (buGroups : List (Nat × Nat)) : Bool :=
  seqBST pow256BST fun p256 =>
  checkProductTileAux bLoop8 bLoop14 bLoop14 bLoop13 p256
    sepLByA sepRPacked rowsPacked sepGByA nG uLo uCnt vLo V wBits actAvPacked
    bvGroups auHints buGroups

/-- Verifies that a list of `(uLo, uCnt, vLo, V)` tiles covers every upper-triangular pair
`0 ≤ u ≤ v < nG`. -/
def checkTileListCovers (nG : Nat) (tiles : List (Nat × Nat × Nat × Nat)) : Bool :=
  let rec goBand (curV curVWidth curU : Nat) : List (Nat × Nat × Nat × Nat) → Bool
    | [] =>
        let vHi := let h := Nat.add curV curVWidth; if Nat.ble nG h then nG else h
        Bool.and (Nat.ble vHi curU) (Nat.ble nG vHi)
    | (uLo, uCnt, vLo, V) :: rest =>
        if Bool.and (Nat.beq vLo curV) (Nat.beq V curVWidth) then
          if Nat.ble uLo curU then
            let nxtU := Nat.add uLo uCnt
            goBand curV curVWidth (if Nat.ble curU nxtU then nxtU else curU) rest
          else false
        else
          let prevVHi := let h := Nat.add curV curVWidth; if Nat.ble nG h then nG else h
          if Bool.and (Nat.ble prevVHi curU)
              (Bool.and (Nat.ble vLo prevVHi) (Bool.and (Nat.ble 1 V) (Nat.beq uLo 0))) then
            goBand vLo V uCnt rest
          else false
  if Nat.beq nG 0 then true
  else match tiles with
    | [] => false
    | (uLo, uCnt, vLo, V) :: rest =>
        if Bool.and (Nat.beq vLo 0) (Bool.and (Nat.ble 1 V) (Nat.beq uLo 0)) then
          goBand 0 V uCnt rest
        else false

/-! ## 4. Pure-Kernel Batch and Shape-Level Verifiers (Zero-Mathlib Entry Points) -/

/-- Computable verifier that `t.getD 0 (idx + k) = xs[k]` for every element of `xs`. -/
def checkListMatchesBST : List Nat → BST Nat → Nat → Bool
  | [], _, _ => true
  | x :: rxs, t, idx =>
      if Nat.beq (t.getD 0 idx) x then
        checkListMatchesBST rxs t (Nat.add idx 1)
      else false

def checkProductSizesBatch (nL nR nG : Nat) (sizesL sizesR sizesG rowsPacked : BST Nat) :
    List (Nat × Nat) → Bool
  | [] => true
  | (uLo, uCnt) :: rest =>
      bcond (checkProductSizesRange nL nR nG uLo uCnt sizesL sizesR sizesG rowsPacked)
        (checkProductSizesBatch nL nR nG sizesL sizesR sizesG rowsPacked rest)
        false

def checkBandsMatchUpperBatch (nG : Nat) (sepUpperPacked : BST Nat)
    (sepByA : BST (BST Nat)) : List (Nat × Nat) → Bool
  | [] => true
  | (uLo, uCnt) :: rest =>
      bcond (checkBandsMatchUpperRange nG uLo uCnt sepUpperPacked sepByA)
        (checkBandsMatchUpperBatch nG sepUpperPacked sepByA rest)
        false

def checkLowerSymmBatch (nG : Nat) (sepByA : BST (BST Nat)) : List (Nat × Nat) → Bool
  | [] => true
  | (uLo, uCnt) :: rest =>
      bcond (checkLowerSymmRange nG uLo uCnt sepByA)
        (checkLowerSymmBatch nG sepByA rest)
        false

/-- Single combined pure-kernel verifier for small `product` shapes (`nG ≤ 2048`). -/
def checkDirectProductShape (nL nR nG : Nat) (sizesL sizesR sizesG : BST Nat)
    (sepLByA sepRByA : BST (BST Nat)) (rowsPacked sepUpperPacked : BST Nat)
    (sepGByA : BST (BST Nat)) : Bool :=
  Bool.and (checkProductSizesRange nL nR nG 0 nG sizesL sizesR sizesG rowsPacked)
    (Bool.and (checkDirectProductRange nG 0 nG sepLByA sepRByA rowsPacked sepUpperPacked)
      (checkBandsMatchUpperRange nG 0 nG sepUpperPacked sepGByA))

/-- Specification of a single `2D` Horner-Kronecker tile certificate. -/
structure TileSpec where
  uLo : Nat
  uCnt : Nat
  vLo : Nat
  V : Nat
  wBits : Nat
  actAvPacked : Nat
  bvGroups : List (Nat × Nat)
  auHints : List (Nat × Nat)
  buGroups : List (Nat × Nat)

def tileSpecRects (ts0 : List TileSpec) : List (Nat × Nat × Nat × Nat) :=
  @List.rec TileSpec (fun _ => List (Nat × Nat × Nat × Nat))
    []
    (fun t _ ih => (t.uLo, t.uCnt, t.vLo, t.V) :: ih)
    ts0

def checkProductTileBatch (sepLByA : BST (BST Nat))
    (sepRPacked rowsPacked : BST Nat) (sepGByA : BST (BST Nat))
    (nG : Nat) (ts0 : List TileSpec) : Bool :=
  @List.rec TileSpec (fun _ => Bool)
    true
    (fun t _ ih =>
      bcond (checkProductTile sepLByA sepRPacked rowsPacked sepGByA nG
          t.uLo t.uCnt t.vLo t.V t.wBits t.actAvPacked t.bvGroups t.auHints t.buGroups)
        ih false)
    ts0

/-- Combined pure-kernel metadata verifier for a tiled `product` shape (no `sepUpperPacked`
needed: checks row sizes, lower-to-upper symmetry of `sepGByA`, and `sepRPacked` soundness). -/
def checkTiledProductMeta (nL nR nG : Nat) (sizesL sizesR sizesG : BST Nat)
    (sepRPacked : BST Nat) (sepRByA : BST (BST Nat))
    (rowsPacked : BST Nat) (sepGByA : BST (BST Nat))
    (sizeChunks symmChunks : List (Nat × Nat)) : Bool :=
  Bool.and (checkRangeCovers nG 0 sizeChunks)
    (Bool.and (checkProductSizesBatch nL nR nG sizesL sizesR sizesG rowsPacked sizeChunks)
      (Bool.and (checkRangeCovers nG 0 symmChunks)
        (Bool.and (checkLowerSymmBatch nG sepGByA symmChunks)
          (checkRPackedSound nR sepRPacked sepRByA))))

end

end TruthMines.ShannonCapacitySevenCycle
