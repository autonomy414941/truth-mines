import TruthMines.ShannonCapacitySevenCycle.StrongProductCapacity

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

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

/-- Zero-copy Nat evaluation Sequencing helper for kernel WHNF evaluation. -/
@[inline] def forceNat {α : Type} (n : Nat) (k : Nat → α) : α :=
  if Nat.beq n 0 then k 0 else k n

/-- Shared binary DAG fuel tree (`2^k` leaves with `k + 1` DAG nodes). -/
inductive BLoop where
  | leaf
  | node (l r : BLoop)

def mkBLoop : Nat → BLoop
  | 0 => .leaf
  | k + 1 => let t := mkBLoop k; .node t t

def bLoop8 : BLoop := mkBLoop 8   -- 256
def bLoop9 : BLoop := mkBLoop 9   -- 512
def bLoop10 : BLoop := mkBLoop 10 -- 1,024
def bLoop11 : BLoop := mkBLoop 11 -- 2,048
def bLoop12 : BLoop := mkBLoop 12 -- 4,096
def bLoop13 : BLoop := mkBLoop 13 -- 8,192

/-- Generic execution of an idempotent-terminal state machine over a `BLoop` tree. -/
def iterateBLoop {S : Type} (step : S → S) : BLoop → S → S
  | .leaf, s => step s
  | .node l r, s => iterateBLoop step r (iterateBLoop step l s)

def revList {α : Type} : List α → List α → List α
  | [], acc => acc
  | x :: xs, acc => revList xs (x :: acc)

def lenList {α : Type} : List α → Nat → Nat
  | [], acc => acc
  | _ :: xs, acc =>
      let acc' := Nat.add acc 1
      if Nat.beq acc' 0 then lenList xs 0 else lenList xs acc'

def listGetD {α : Type} (d : α) : List α → Nat → α
  | [], _ => d
  | x :: _, 0 => x
  | _ :: xs, i + 1 => listGetD d xs i

def repVal {α : Type} : Nat → α → List α
  | 0, _ => []
  | k + 1, v => v :: repVal k v

def zipAddList : List Nat → List Nat → List Nat
  | [], ys => ys
  | xs, [] => xs
  | x :: rxs, y :: rys =>
      let s := Nat.add x y
      if Nat.beq s 0 then 0 :: zipAddList rxs rys else s :: zipAddList rxs rys

def zipSubList : List Nat → List Nat → List Nat
  | [], _ => []
  | xs, [] => xs
  | x :: rxs, y :: rys =>
      let d := Nat.sub x y
      if Nat.beq d 0 then 0 :: zipSubList rxs rys else d :: zipSubList rxs rys

/-- Read-only balanced binary search tree keyed by `Nat`. -/
inductive BST (α : Type) where
  | empty
  | node (key : Nat) (val : α) (left right : BST α)

@[inline] def seqBST {α β : Type} (t : BST α) (k : BST α → β) : β :=
  match t with
  | .empty => k .empty
  | .node key val l r => k (.node key val l r)

def BST.getD {α : Type} (d : α) : BST α → Nat → α
  | .empty, _ => d
  | .node k v l r, idx =>
      if Nat.beq idx k then v
      else if Nat.ble idx k then l.getD d idx
      else r.getD d idx

inductive Depth where
  | z
  | s (d : Depth)

def mkDepth : Nat → Depth
  | 0 => .z
  | k + 1 => .s (mkDepth k)

def depth13 : Depth := mkDepth 13

def BST.ofSortedAux {α : Type} : Depth → Nat → List (Nat × α) → BST α × List (Nat × α)
  | _, 0, xs => (.empty, xs)
  | .z, _, xs => match xs with
    | [] => (.empty, [])
    | (k, v) :: rxs => (.node k v .empty .empty, rxs)
  | .s d, n, xs =>
      let leftN := Nat.div n 2
      let rightN := Nat.sub (Nat.sub n 1) leftN
      let (lTree, rem1) := BST.ofSortedAux d leftN xs
      match rem1 with
      | [] => (lTree, [])
      | (k, v) :: rem2 =>
          let (rTree, rem3) := BST.ofSortedAux d rightN rem2
          seqBST lTree fun lF =>
          seqBST rTree fun rF =>
          (.node k v lF rF, rem3)

@[inline] def BST.ofSorted {α : Type} (xs : List (Nat × α)) : BST α :=
  (BST.ofSortedAux depth13 (lenList xs 0) xs).1

/-! ## Packed Row and Index Unpackers -/

inductive UnpackPState where
  | done (res : List (Nat × Nat))
  | cont (n : Nat) (revAcc : List (Nat × Nat))

def unpackPStep : UnpackPState → UnpackPState
  | .done r => .done r
  | .cont n acc =>
      if Nat.beq n 0 then .done (revList acc [])
      else
        let rem := Nat.mod n 4294967296
        if Nat.beq rem 0 then .done (revList acc [])
        else
          let v := Nat.sub rem 1
          let n' := Nat.div n 4294967296
          let a := Nat.div v 32768
          let b := Nat.mod v 32768
          if Nat.beq n' 0 then .done (revList ((a, b) :: acc) [])
          else .cont n' ((a, b) :: acc)

def runUnpackP : BLoop → UnpackPState → UnpackPState
  | .leaf, st => unpackPStep st
  | .node l r, st =>
      match runUnpackP l st with
      | .done res => .done res
      | .cont n acc => runUnpackP r (.cont n acc)

/-- Unpacks a base-`2^32` encoded list of `(a, b)` state-index pairs (up to `2048` terms). -/
def unpackPairsFO (n0 : Nat) : List (Nat × Nat) :=
  match runUnpackP bLoop11 (.cont n0 []) with
  | .done res => res
  | .cont _ _ => []

inductive UnpackUState where
  | done (res : List Nat)
  | cont (n : Nat) (revAcc : List Nat)

def unpackUStep : UnpackUState → UnpackUState
  | .done r => .done r
  | .cont n acc =>
      if Nat.beq n 0 then .done (revList acc [])
      else
        let rem := Nat.mod n 65536
        if Nat.beq rem 0 then .done (revList acc [])
        else
          let v := Nat.sub rem 1
          let n' := Nat.div n 65536
          if Nat.beq n' 0 then .done (revList (v :: acc) [])
          else .cont n' (v :: acc)

def runUnpackU : BLoop → UnpackUState → UnpackUState
  | .leaf, st => unpackUStep st
  | .node l r, st =>
      match runUnpackU l st with
      | .done res => .done res
      | .cont n acc => runUnpackU r (.cont n acc)

def unpackU16With (t : BLoop) (n0 : Nat) : Option (List Nat) :=
  match runUnpackU t (.cont n0 []) with
  | .done res => some res
  | .cont _ _ => none

/-- Unpacks a base-`2^16` encoded list of state indices; returns `none` if fuel is exhausted. -/
def unpackU16Opt (n0 : Nat) : Option (List Nat) :=
  unpackU16With bLoop13 n0

def unpackU16FO (n0 : Nat) : List Nat :=
  match unpackU16Opt n0 with
  | some res => res
  | none => []

def isStrictAsc : List Nat → Nat → Bool
  | [], _ => true
  | x :: xs, minX => if Nat.ble minX x then isStrictAsc xs (Nat.add x 1) else false

def allLtBound (hi : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => if Nat.ble (Nat.add x 1) hi then allLtBound hi xs else false

def isStrictPairs : List (Nat × Nat) → Bool
  | [] => true
  | [_] => true
  | (a1, b1) :: (a2, b2) :: rest =>
      let ok := if Nat.beq a1 a2 then Nat.ble (Nat.add b1 1) b2 else Nat.ble (Nat.add a1 1) a2
      if ok then isStrictPairs ((a2, b2) :: rest) else false

def allPairsBound (nL nR : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (a, b) :: rest =>
      if Bool.and (Nat.ble (Nat.add a 1) nL) (Nat.ble (Nat.add b 1) nR) then
        allPairsBound nL nR rest
      else false

def memPair (a b : Nat) : List (Nat × Nat) → Bool
  | [] => false
  | (a0, b0) :: rest =>
      if Bool.and (Nat.beq a a0) (Nat.beq b b0) then true else memPair a b rest

def numberList : List Nat → Nat → List (Nat × Nat) → List (Nat × Nat)
  | [], _, acc => revList acc []
  | x :: rxs, i, acc => numberList rxs (Nat.add i 1) ((i, x) :: acc)

def buildSmallPowList : Nat → Nat → Nat → Nat → List (Nat × Nat) → List (Nat × Nat)
  | 0, _, _, _, acc => revList acc []
  | k + 1, i, cur, Base, acc =>
      forceNat (Nat.mul cur Base) fun nxt =>
      buildSmallPowList k (Nat.add i 1) nxt Base ((i, cur) :: acc)

def buildSmallPowBST (N Base : Nat) : BST Nat :=
  BST.ofSorted (buildSmallPowList N 0 1 Base [])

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
def bstEntries : Depth → BST Nat → List (Nat × Nat) → Option (List (Nat × Nat))
  | _, .empty, acc => some acc
  | .z, .node _ _ _ _, _ => none
  | .s d, .node k v l r, acc =>
      match bstEntries d r acc with
      | none => none
      | some accR => bstEntries d l ((k, v) :: accR)

def memSortedNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys =>
      if Nat.beq x y then true
      else if Nat.ble (Nat.add x 1) y then false
      else memSortedNat x ys

/-- Check every set bit `off ∈ [0, 256)` of `mask` (requiring `mask < 2^256`):
`v = band * 256 + off < nG`, `v ≠ u`, if `u < v` then `v ∈ upperVs`, and if `v < u` then
`sepBitFast sepByA pow2_256BST v u = true`. -/
def checkBandBits (nG u band : Nat) (upperVs : List Nat) (sepByA : BST (BST Nat))
    (pow2_256BST : BST Nat) : Nat → Nat → Nat → Bool
  | 0, _, remMask => Nat.beq remMask 0
  | k + 1, off, remMask =>
      if Nat.beq remMask 0 then true
      else
        let bit := Nat.mod remMask 2
        let nxtMask := Nat.div remMask 2
        if Nat.beq bit 0 then
          checkBandBits nG u band upperVs sepByA pow2_256BST k (Nat.add off 1) nxtMask
        else
          let v := Nat.add (Nat.mul band 256) off
          let okV :=
            if Bool.or (Bool.not (Nat.ble (Nat.add v 1) nG)) (Nat.beq u v) then false
            else if Nat.ble (Nat.add u 1) v then memSortedNat v upperVs
            else sepBitFast sepByA pow2_256BST v u
          if okV then
            checkBandBits nG u band upperVs sepByA pow2_256BST k (Nat.add off 1) nxtMask
          else false

def checkBandsForU (nG u : Nat) (upperVs : List Nat) (sepByA : BST (BST Nat))
    (pow2_256BST : BST Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (band, mask) :: rest =>
      if checkBandBits nG u band upperVs sepByA pow2_256BST 256 0 mask then
        checkBandsForU nG u upperVs sepByA pow2_256BST rest
      else false

inductive SymmRangeState where
  | ok
  | fail
  | cont (u : Nat)

def symmRangeStep (nG uEnd : Nat) (sepUpperPacked : BST Nat) (sepByA : BST (BST Nat))
    (pow2_256BST : BST Nat) : SymmRangeState → SymmRangeState
  | .ok => .ok
  | .fail => .fail
  | .cont u =>
      if Nat.ble uEnd u then .ok
      else
        match unpackU16Opt (sepUpperPacked.getD 0 u) with
        | none => .fail
        | some upperVs =>
            if Bool.not (Bool.and (isStrictAsc upperVs (Nat.add u 1)) (allLtBound nG upperVs)) then
              .fail
            else
              match bstEntries (mkDepth 8) (sepByA.getD .empty u) [] with
              | none => .fail
              | some bandList =>
                  if checkBandsForU nG u upperVs sepByA pow2_256BST bandList then
                    .cont (Nat.add u 1)
                  else .fail

def SymmRangeState.isOk : SymmRangeState → Bool
  | .ok => true
  | _ => false

/-- Verifies for `u ∈ [uLo, min(nG, uLo + uCnt))` that every `1`-bit `(u, v)` in `sepByA[u]`
has `v < nG`, `v ≠ u`, and is witnessed by `sepUpperPacked[u]` (if `u < v`) or symmetrically by
`sepByA[v]` (if `v < u`), and that `sepUpperPacked[u]` is strictly ascending in `(u, nG)`. -/
def checkBandsMatchUpperRange (nG uLo uCnt : Nat) (sepUpperPacked : BST Nat)
    (sepByA : BST (BST Nat)) : Bool :=
  SymmRangeState.isOk
    (iterateBLoop (symmRangeStep nG (capRangeEnd nG uLo uCnt) sepUpperPacked sepByA pow256BST)
      bLoop12 (.cont uLo))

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
    match checkMixedRowsAndSizes srcCounts srcSizes srcSeps pow256BST rows sizes 0 [] with
    | none => false
    | some rowsBST =>
        Bool.and (checkMixedUpper nG srcSeps pow256BST rowsBST sepUpperPacked nG 0)
          (checkBandsMatchUpperRange nG 0 nG sepUpperPacked sepByA)

/-! ## 3a. Product Cardinality Checker & Direct Small-Product Checker -/

def evalProdRowSize (sizesL sizesR : BST Nat) : List (Nat × Nat) → Nat → Nat
  | [], acc => acc
  | (a, b) :: rest, acc =>
      let termSz := Nat.mul (sizesL.getD 0 a) (sizesR.getD 0 b)
      forceNat (Nat.add acc termSz) fun acc' =>
      evalProdRowSize sizesL sizesR rest acc'

inductive ProdSizeState where
  | ok
  | fail
  | cont (u : Nat)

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
  DirectProdState.isOk
    (iterateBLoop (directProdStep nG (capRangeEnd nG uLo uCnt) sepLByA sepRByA pow256BST rowsPacked sepUpperPacked)
      bLoop11 (.cont uLo))

/-! ## 3b. Hinted 2D Horner-Kronecker Tile Checker (`Q = 64, P = 4`) & Tile Coverage -/

/-- Verify that every entry `b1` unpacked from `sepRPacked[b]` satisfies `sepBit sepRByA b b1 = true`
so `sepRPacked` is a sound subset of `sepRByA`. -/
inductive CheckRPackedState where
  | ok
  | fail
  | cont (b : Nat)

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
  CheckRPackedState.isOk
    (iterateBLoop (checkRPackedStep nR sepRPacked sepRByA pow256BST) bLoop13 (.cont 0))

def finishZeroPad : Nat → List Nat → List Nat
  | 0, revAcc => revList revAcc []
  | k + 1, revAcc => finishZeroPad k (0 :: revAcc)

inductive EvalKJ64State where
  | fail
  | done (wChunks : List Nat) (cnt : Nat)
  | cont (n minCode curC curW cntAcc : Nat) (revChunks : List Nat)

def EvalKJ64State.toOption : EvalKJ64State → Option (List Nat × Nat)
  | .done wc c => some (wc, c)
  | _ => none

def evalKJ64Step (b1 nCols nChunks vCnt : Nat) (avBST powBBST powX64BST : BST Nat)
    (vRowsBST : BST (List (Nat × Nat))) : EvalKJ64State → EvalKJ64State
  | .fail => .fail
  | .done wc c => .done wc c
  | .cont n minCode curC curW cntAcc revChunks =>
      if Nat.beq n 0 then
        let remPad := Nat.sub nChunks (Nat.add curC 1)
        .done (finishZeroPad remPad (curW :: revChunks)) cntAcc
      else
        let rem := Nat.mod n 16777216
        if Nat.beq rem 0 then
          let remPad := Nat.sub nChunks (Nat.add curC 1)
          .done (finishZeroPad remPad (curW :: revChunks)) cntAcc
        else
          let code := Nat.sub rem 1
          if Bool.not (Nat.ble minCode code) then .fail
          else
            let k := Nat.div code 256
            let j := Nat.mod code 256
            let kChunk := Nat.div k 64
            if Nat.ble (Nat.add curC 1) kChunk then
              .cont n minCode (Nat.add curC 1) 0 cntAcc (curW :: revChunks)
            else if Bool.not (Bool.and (Nat.ble (Nat.add k 1) nCols) (Nat.ble (Nat.add j 1) vCnt)) then .fail
            else
              let a1 := avBST.getD 65537 k
              if Bool.not (memPair a1 b1 (vRowsBST.getD [] j)) then .fail
              else
                let term := Nat.mul (powBBST.getD 0 j) (powX64BST.getD 0 (Nat.mod k 64))
                forceNat (Nat.add curW term) fun w' =>
                forceNat (Nat.div n 16777216) fun n' =>
                .cont n' (Nat.add code 1) curC w' (Nat.add cntAcc 1) revChunks

def buildWPolyChunks64 (tLoop : BLoop) (nCols nChunks vCnt : Nat)
    (avBST powBBST powX64BST : BST Nat)
    (vRowsBST : BST (List (Nat × Nat))) :
    List (Nat × Nat) → Nat → List Nat → Nat → List (Nat × List Nat) →
    Option (BST (List Nat) × List Nat × Nat)
  | [], _, wTot, cnt, acc => some (BST.ofSorted (revList acc []), wTot, cnt)
  | (b1, kjPacked) :: rest, minB, wTot, cnt, acc =>
      if Bool.or (Bool.not (Nat.ble minB b1)) (Nat.beq kjPacked 0) then none
      else
        match EvalKJ64State.toOption
            (iterateBLoop (evalKJ64Step b1 nCols nChunks vCnt avBST powBBST powX64BST vRowsBST)
              tLoop (.cont kjPacked 0 0 0 cnt [])) with
        | some (wChunks, cnt') =>
            let wTot' := zipAddList wTot wChunks
            buildWPolyChunks64 tLoop nCols nChunks vCnt avBST powBBST powX64BST vRowsBST
              rest (Nat.add b1 1) wTot' cnt' ((b1, wChunks) :: acc)
        | none => none

inductive SubRState where
  | fail
  | done (res : List Nat)
  | cont (n : Nat) (acc : List Nat)

def SubRState.toOption : SubRState → Option (List Nat)
  | .done r => some r
  | _ => none

def subRStep (selfB : Nat) (wPolyBST : BST (List Nat)) : SubRState → SubRState
  | .fail => .fail
  | .done r => .done r
  | .cont n acc =>
      if Nat.beq n 0 then .done acc
      else
        let rem := Nat.mod n 65536
        if Nat.beq rem 0 then .done acc
        else
          let b1 := Nat.sub rem 1
          forceNat (Nat.div n 65536) fun n' =>
          if Nat.beq b1 selfB then .fail
          else
            let wp := wPolyBST.getD [] b1
            if wp.isEmpty then .cont n' acc
            else .cont n' (zipSubList acc wp)

inductive SubLMaskState where
  | fail
  | done (res : List Nat)
  | cont (ksN minK curBand bandMask curC curP : Nat) (remBase revChunks : List Nat)

def SubLMaskState.toOption : SubLMaskState → Option (List Nat)
  | .done r => some r
  | _ => none

def finishBaseTail : List Nat → List Nat → List Nat
  | [], revAcc => revList revAcc []
  | b :: rbs, revAcc => finishBaseTail rbs (b :: revAcc)

def subLMaskStep (selfA nCols : Nat) (avBST pow2_256BST powX64BST aBands : BST Nat) :
    SubLMaskState → SubLMaskState
  | .fail => .fail
  | .done r => .done r
  | .cont ksN minK curBand bandMask curC curP remBase revChunks =>
      if Nat.beq ksN 0 then .done (finishBaseTail remBase (curP :: revChunks))
      else
        let rem := Nat.mod ksN 65536
        if Nat.beq rem 0 then .done (finishBaseTail remBase (curP :: revChunks))
        else
          let k := Nat.sub rem 1
          if Bool.not (Bool.and (Nat.ble minK k) (Nat.ble (Nat.add k 1) nCols)) then .fail
          else
            let kChunk := Nat.div k 64
            if Nat.ble (Nat.add curC 1) kChunk then
              match remBase with
              | [] => .fail
              | nxtB :: rBase =>
                  .cont ksN minK curBand bandMask (Nat.add curC 1) nxtB rBase (curP :: revChunks)
            else
              let a1 := avBST.getD 65537 k
              if Bool.or (Nat.beq a1 65537) (Nat.beq a1 selfA) then .fail
              else
                let band := Nat.div a1 256
                let bMask := if Nat.beq band curBand then bandMask else aBands.getD 0 band
                let p2 := pow2_256BST.getD 1 (Nat.mod a1 256)
                if Bool.not (Nat.beq (Nat.mod (Nat.div bMask p2) 2) 1) then .fail
                else
                  let xk := powX64BST.getD 0 (Nat.sub 63 (Nat.mod k 64))
                  let curP' := Nat.sub curP xk
                  .cont (Nat.div ksN 65536) (Nat.add k 1) band bMask curC curP' remBase revChunks

def buildPreL64 (tLoop : BLoop) (nCols : Nat) (baseChunks : List Nat)
    (avBST pow2_256BST powX64BST : BST Nat)
    (sepLByA : BST (BST Nat)) :
    List (Nat × Nat) → Nat → List (Nat × List Nat) → Option (BST (List Nat))
  | [], _, acc => some (BST.ofSorted (revList acc []))
  | (a, ksPacked) :: rest, minA, acc =>
      if Bool.not (Nat.ble minA a) then none
      else if Nat.beq ksPacked 0 then
        buildPreL64 tLoop nCols baseChunks avBST pow2_256BST powX64BST sepLByA rest
          (Nat.add a 1) ((a, baseChunks) :: acc)
      else
        match baseChunks with
        | [] => none
        | b0 :: rBase =>
            let aBands := sepLByA.getD .empty a
            match SubLMaskState.toOption
                (iterateBLoop (subLMaskStep a nCols avBST pow2_256BST powX64BST aBands)
                  tLoop (.cont ksPacked 0 65536 0 0 b0 rBase [])) with
            | some chunks =>
                buildPreL64 tLoop nCols baseChunks avBST pow2_256BST powX64BST sepLByA rest
                  (Nat.add a 1) ((a, chunks) :: acc)
            | none => none

def popPackRows : List (List Nat) → List Nat × List (List Nat)
  | [] => ([], [])
  | r :: rs =>
      let (h, t) := match r with | [] => (0, []) | x :: rxs => (x, rxs)
      let (hs, ts) := popPackRows rs
      (h :: hs, t :: ts)

def packFourRowsZ (Z : Nat) : List Nat → Nat
  | [] => 0
  | [r0] => r0
  | [r0, r1] => Nat.add r0 (Nat.mul Z r1)
  | [r0, r1, r2] => Nat.add r0 (Nat.mul Z (Nat.add r1 (Nat.mul Z r2)))
  | r0 :: r1 :: r2 :: r3 :: _ =>
      Nat.add r0 (Nat.mul Z (Nat.add r1 (Nat.mul Z (Nat.add r2 (Nat.mul Z r3)))))

def extractAddDots (Xprev X Z : Nat) : List Nat → Nat → List Nat
  | [], _ => []
  | a0 :: ras, cur =>
      let chunk := Nat.mod cur Z
      let dot := Nat.mod (Nat.div chunk Xprev) X
      Nat.add a0 dot :: extractAddDots Xprev X Z ras (Nat.div cur Z)

def dotBatch64 (Xprev X Z : Nat) : List (List Nat) → List Nat → List Nat → List Nat
  | _, [], acc => acc
  | curRows, b :: rbs, acc =>
      let (rps, remRows) := popPackRows curRows
      let mA := packFourRowsZ Z rps
      let prod := Nat.mul mA b
      dotBatch64 Xprev X Z remRows rbs (extractAddDots Xprev X Z acc prod)

def takeDrop4 {α : Type} : List α → List α × List α
  | a0 :: a1 :: a2 :: a3 :: rest => ([a0, a1, a2, a3], rest)
  | xs => (xs, [])

def pushBatchPairs : List Nat → List Nat → List (Nat × Nat) → List (Nat × Nat)
  | [], _, acc => acc
  | _, [], acc => acc
  | a :: ras, z :: rzs, acc => pushBatchPairs ras rzs ((a, Nat.add z 1) :: acc)

def lookupBatchRows (preLBST : BST (List Nat)) : List Nat → Option (List (List Nat))
  | [] => some []
  | a :: ras =>
      let r := preLBST.getD [] a
      if r.isEmpty then none
      else match lookupBatchRows preLBST ras with
        | none => none
        | some rs => some (r :: rs)

inductive Mul4State where
  | fail
  | done (pairs : List (Nat × Nat))
  | cont (qAs : List Nat) (revPairs : List (Nat × Nat))

def Mul4State.toOption : Mul4State → Option (List (Nat × Nat))
  | .done p => some p
  | _ => none

def mul4Step (Xprev X Z : Nat) (preB : List Nat) (preLBST : BST (List Nat)) : Mul4State → Mul4State
  | .fail => .fail
  | .done p => .done p
  | .cont [] revPairs => .done (revList revPairs [])
  | .cont qAs revPairs =>
      let (batchAs, restAs) := takeDrop4 qAs
      match lookupBatchRows preLBST batchAs with
      | none => .fail
      | some batchRows =>
          let initAcc := repVal (lenList batchAs 0) 0
          let zs := dotBatch64 Xprev X Z batchRows preB initAcc
          let revPairs' := pushBatchPairs batchAs zs revPairs
          if restAs.isEmpty then .done (revList revPairs' [])
          else .cont restAs revPairs'

def evalAllBu64 (tUnpack tLoop : BLoop) (Xprev X Z : Nat) (wTot : List Nat)
    (wPolyBST : BST (List Nat)) (sepRPacked : BST Nat) (preLBST : BST (List Nat)) :
    List (Nat × Nat) → Nat → List (Nat × BST Nat) → Option (BST (BST Nat))
  | [], _, acc => some (BST.ofSorted (revList acc []))
  | (b, qAsPacked) :: rest, minB, acc =>
      if Bool.not (Nat.ble minB b) then none
      else
        match unpackU16With tUnpack qAsPacked with
        | none => none
        | some qAs =>
            if Bool.or qAs.isEmpty
                (Bool.or (Bool.not (isStrictAsc qAs 0)) (Bool.not (Nat.ble (lenList qAs 0) 8191))) then
              none
            else
              match SubRState.toOption
                  (iterateBLoop (subRStep b wPolyBST) tLoop (.cont (sepRPacked.getD 0 b) wTot)) with
              | some preB =>
                  match Mul4State.toOption
                      (iterateBLoop (mul4Step Xprev X Z preB preLBST) tLoop (.cont qAs [])) with
                  | some azPairs =>
                      let inner := BST.ofSorted azPairs
                      seqBST inner fun inF =>
                      evalAllBu64 tUnpack tLoop Xprev X Z wTot wPolyBST sepRPacked preLBST rest
                        (Nat.add b 1) ((b, inF) :: acc)
                  | none => none
              | none => none

inductive BuildVRState where
  | fail
  | done (pairs : List (Nat × List (Nat × Nat))) (tot maxLen : Nat)
  | cont (j tot maxLen : Nat) (acc : List (Nat × List (Nat × Nat)))

def BuildVRState.toOption : BuildVRState → Option (List (Nat × List (Nat × Nat)) × Nat × Nat)
  | .done p t m => some (p, t, m)
  | _ => none

def buildVRStep (vCnt vLo : Nat) (rowsPacked : BST Nat) : BuildVRState → BuildVRState
  | .fail => .fail
  | .done p t m => .done p t m
  | .cont j tot maxLen acc =>
      if Nat.ble vCnt j then .done (revList acc []) tot maxLen
      else
        let row := unpackPairsFO (rowsPacked.getD 0 (Nat.add vLo j))
        if Bool.not (isStrictPairs row) then .fail
        else
          let len := lenList row 0
          let maxLen' := if Nat.ble maxLen len then len else maxLen
          .cont (Nat.add j 1) (Nat.add tot len) maxLen' ((j, row) :: acc)

def filterSliceSep (vLo vHi : Nat) : List Nat → List Nat → List Nat
  | [], acc => revList acc []
  | v :: vs, acc =>
      if Nat.ble vHi v then revList acc []
      else if Nat.ble vLo v then filterSliceSep vLo vHi vs (v :: acc)
      else filterSliceSep vLo vHi vs acc

def sumRowZ (zByBBST : BST (BST Nat)) : List (Nat × Nat) → Nat → Option Nat
  | [], acc => some acc
  | (a, b) :: rest, acc =>
      let zv1 := (zByBBST.getD .empty b).getD 0 a
      if Nat.beq zv1 0 then none
      else sumRowZ zByBBST rest (Nat.add acc (Nat.sub zv1 1))

def allLanesZero (Yu vLo B : Nat) (powBBST : BST Nat) : List Nat → Bool
  | [] => true
  | v :: rvs =>
      let pV := powBBST.getD 0 (Nat.sub v vLo)
      if Nat.beq (Nat.mod (Nat.div Yu pV) B) 0 then
        allLanesZero Yu vLo B powBBST rvs
      else false

inductive VerifyUState where
  | ok
  | fail
  | cont (uIdx : Nat)

def VerifyUState.isOk : VerifyUState → Bool
  | .ok => true
  | _ => false

def verifyUStep (tUnpack : BLoop) (nG uEnd vLo vHi B maxVRowLen : Nat)
    (rowsPacked sepGPacked powBBST : BST Nat)
    (zByBBST : BST (BST Nat)) : VerifyUState → VerifyUState
  | .ok => .ok
  | .fail => .fail
  | .cont uIdx =>
      if Nat.ble uEnd uIdx then .ok
      else
        match unpackU16With tUnpack (sepGPacked.getD 0 uIdx) with
        | none => .fail
        | some allVs =>
            if Bool.not (Bool.and (isStrictAsc allVs (Nat.add uIdx 1)) (allLtBound nG allVs)) then
              .fail
            else
              let vs := filterSliceSep vLo vHi allVs []
              let isDiag := Bool.and (Nat.ble vLo uIdx) (Nat.ble (Nat.add uIdx 1) vHi)
              if Bool.and (Bool.not isDiag) vs.isEmpty then
                .cont (Nat.add uIdx 1)
              else
                let row := unpackPairsFO (rowsPacked.getD 0 uIdx)
                let rowLen := lenList row 0
                -- Runtime non-overflow guard: rowLen * maxVRowLen < B!
                if Bool.or (Bool.not (isStrictPairs row))
                    (Bool.not (Nat.ble (Nat.add (Nat.mul rowLen maxVRowLen) 1) B)) then
                  .fail
                else
                  match sumRowZ zByBBST row 0 with
                  | none => .fail
                  | some Yu =>
                      let diagOk :=
                        if isDiag then
                          let pU := powBBST.getD 0 (Nat.sub uIdx vLo)
                          Nat.beq (Nat.mod (Nat.div Yu pU) B) rowLen
                        else true
                      let sepOk := allLanesZero Yu vLo B powBBST vs
                      if Bool.and diagOk sepOk then .cont (Nat.add uIdx 1) else .fail

def checkProductTileAux (loop8 loop11 loop12 loop13 : BLoop) (p256 : BST Nat)
    (sepLByA : BST (BST Nat)) (sepRPacked rowsPacked sepGPacked : BST Nat)
    (nG uLo uCnt vLo V wBits : Nat)
    (actAvPacked : Nat)
    (bvGroups : List (Nat × Nat))
    (auHints : List (Nat × Nat))
    (buGroups : List (Nat × Nat)) : Bool :=
  let vHi := capRangeEnd nG vLo V
  let uEnd := capRangeEnd vHi uLo uCnt
  if Bool.or (Nat.ble vHi vLo) (Nat.ble uEnd uLo) then true
  else if Bool.or (Bool.not (Nat.ble V 64)) (Nat.beq wBits 0) then false
  else
    let vCnt := Nat.sub vHi vLo
    let B := Nat.pow 2 wBits
    let bPowV := Nat.pow B V
    let X := Nat.pow 2 (Nat.add (Nat.mul V wBits) 18)
    let powBBST := buildSmallPowBST V B
    match BuildVRState.toOption (iterateBLoop (buildVRStep vCnt vLo rowsPacked) loop8 (.cont 0 0 0 [])) with
    | some (vRowsPairs, expectedVTerms, maxVRowLen) =>
        if Nat.beq expectedVTerms 0 then true
        -- Runtime non-overflow guard: expectedVTerms * B^V < X!
        else if Bool.not (Nat.ble (Nat.add (Nat.mul expectedVTerms bPowV) 1) X) then false
        else
          match unpackU16With loop13 actAvPacked with
          | none => false
          | some activeAv =>
              let nCols := lenList activeAv 0
              if Bool.or (Nat.beq nCols 0)
                  (Bool.or (Bool.not (Nat.ble nCols 8191)) (Bool.not (isStrictAsc activeAv 0))) then
                false
              else
                let nChunks := Nat.div (Nat.add nCols 63) 64
                let avBST := BST.ofSorted (numberList activeAv 0 [])
                let powX64BST := buildSmallPowBST 65 X
                let vRowsBST := BST.ofSorted vRowsPairs
                let initWTot := repVal nChunks 0
                if Bool.not (Nat.ble (lenList bvGroups 0) 8191) then false
                else
                  match buildWPolyChunks64 loop12 nCols nChunks vCnt avBST powBBST powX64BST vRowsBST
                      bvGroups 0 initWTot 0 [] with
                  | none => false
                  | some (wPolyBST, wTot, verifiedVTerms) =>
                      if Bool.or (Bool.not (Nat.beq verifiedVTerms expectedVTerms))
                          (Bool.not (Nat.ble (lenList auHints 0) 8191)) then
                        false
                      else
                        let x64 := powX64BST.getD 0 64
                        let allOnes64 := Nat.div (Nat.sub x64 1) (Nat.sub X 1)
                        let baseChunks := repVal nChunks allOnes64
                        match buildPreL64 loop11 nCols baseChunks avBST p256 powX64BST sepLByA
                            auHints 0 [] with
                        | none => false
                        | some preLBST =>
                            if Bool.not (Nat.ble (lenList buGroups 0) 8191) then false
                            else
                              let Xprev := powX64BST.getD 0 63
                              let Z := Nat.mul x64 x64
                              match evalAllBu64 loop13 loop11 Xprev X Z wTot wPolyBST sepRPacked preLBST
                                  buGroups 0 [] with
                              | none => false
                              | some zByBBST =>
                                  VerifyUState.isOk
                                    (iterateBLoop
                                      (verifyUStep loop13 nG uEnd vLo vHi B maxVRowLen rowsPacked sepGPacked powBBST zByBBST)
                                      loop13 (.cont uLo))
    | none => false

/-- Hinted `2D` Horner-Kronecker tile verifier for `u ∈ [uLo, min(uLo + uCnt, vHi))` against
`v ∈ [vLo, min(vLo + V, nG))`, guarded by runtime non-overflow checks `expectedVTerms * B^V < X`
and `|row[u]| * max_{v ∈ slice} |row[v]| < B`. -/
def checkProductTile (sepLByA : BST (BST Nat)) (sepRPacked rowsPacked sepGPacked : BST Nat)
    (nG uLo uCnt vLo V wBits : Nat)
    (actAvPacked : Nat)
    (bvGroups : List (Nat × Nat))
    (auHints : List (Nat × Nat))
    (buGroups : List (Nat × Nat)) : Bool :=
  checkProductTileAux bLoop8 bLoop11 bLoop12 bLoop13 pow256BST
    sepLByA sepRPacked rowsPacked sepGPacked nG uLo uCnt vLo V wBits actAvPacked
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

end TruthMines.ShannonCapacitySevenCycle
