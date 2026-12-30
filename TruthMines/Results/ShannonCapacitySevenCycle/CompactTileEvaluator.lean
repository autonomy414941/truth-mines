module

public import TruthMines.Core.Verification.PureKernelStreamEngine
public import TruthMines.Results.ShannonCapacitySevenCycle.FastSymmEvaluator

/-!
# Pure-Bitwise `PTree` Kronecker Tile Evaluator for `C₇^{\boxtimes d}`

Accelerates pure-kernel `2D` product tile verification (`checkCompactTileBatch`) on top of
`TruthMines.Core.Verification.PureKernelStreamEngine` (`PTree`, `ptreeLookupFast`, `forceNatK`, `bitIsSet`,
`natLt`, `listLen`) by replacing multi-hundred-kilobit base-`X`/`Z` polynomial multiplications and
Euclidean divisions with strict WHNF-forced `1`-bit boolean bitwise operations:

1. **Unrolled `BST.casesOn` lookup (`bstGet14`) and `PTree` indexing**: eliminates untaken-branch
   `@BST.rec` closure allocation on `sepLByA`, `sepRByA`, `sepGByA`, and `rowsPacked`, while
   indexing dense active left columns and `v`-rows via two-level unrolled `PTree` radix lookup
   (`ptreeLookupFast`).
2. **Adaptive-fuel bitwise unpackers and single-pass `buGroups` streaming**: unpacks `1`-term rows
   in `O(1)` and short rows with `8`- or `32`-step `BLoop` trees instead of `2048`/`8192`-leaf
   trees, and streams `qAsPacked` directly into `(a, z)` pairs in one strict WHNF-forced pass.
3. **`256`-bit band-grouped bitwise OR and single-word `v`-lane checking**: skips zero-mask
   `256`-bit bands in `O(1)` via `Nat.lor`, evaluates `vCnt`-bit (`≤ 64`-bit) collision masks via
   sparse non-zero column chunks, verifies diagonal intra-row independence directly
   (`checkRowIntraSep`), and checks all off-diagonal `v`-lanes in a single bitwise `&&&`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

open TruthMines.Core.Verification.PureKernelStream

noncomputable section

/-- Compact tile specification without `locSepR` or per-row `auHints` column-index lists. -/
structure CompactTileSpec where
  uLo : Nat
  uCnt : Nat
  vLo : Nat
  V : Nat
  wBits : Nat
  actAvPacked : Nat
  auPacked : Nat
  bvGroups : List (Nat × Nat)
  buGroups : List (Nat × Nat)

def compactTileSpecRects (ts0 : List CompactTileSpec) : List (Nat × Nat × Nat × Nat) :=
  @List.rec CompactTileSpec (fun _ => List (Nat × Nat × Nat × Nat))
    []
    (fun t _ ih => (t.uLo, t.uCnt, t.vLo, t.V) :: ih)
    ts0

@[inline] def seqBool {α : Type} (b : Bool) (k : Bool → α) : α :=
  Bool.casesOn b (k false) (k true)

def depthFour : Depth := .s (.s (.s (.s .z)))
def depthEight : Depth := .s (.s (.s (.s depthFour)))

/-- Adaptive-depth balanced `BST` constructor with precomputed length `n` and `0..3`-element fast paths. -/
@[inline] def bstOfSortedLen {α : Type} (n : Nat) (xs : List (Nat × α)) : BST α :=
  match xs with
  | [] => .empty
  | [(k0, v0)] => .node k0 v0 .empty .empty
  | [(k0, v0), (k1, v1)] => .node k1 v1 (.node k0 v0 .empty .empty) .empty
  | [(k0, v0), (k1, v1), (k2, v2)] =>
      .node k1 v1 (.node k0 v0 .empty .empty) (.node k2 v2 .empty .empty)
  | xsF =>
      let dep := bcond (Nat.ble n 15) depthFour (bcond (Nat.ble n 255) depthEight depth13)
      (BST.ofSortedAux dep n xsF).1

/-- Adaptive-depth balanced `BST` constructor computing `listLen` strictly. -/
@[inline] def bstOfSortedFast {α : Type} (xs : List (Nat × α)) : BST α :=
  match xs with
  | [] => .empty
  | [(k0, v0)] => .node k0 v0 .empty .empty
  | [(k0, v0), (k1, v1)] => .node k1 v1 (.node k0 v0 .empty .empty) .empty
  | [(k0, v0), (k1, v1), (k2, v2)] =>
      .node k1 v1 (.node k0 v0 .empty .empty) (.node k2 v2 .empty .empty)
  | xsF =>
      forceNatK .empty (listLen xsF 0) fun n =>
      let dep := bcond (Nat.ble n 15) depthFour (bcond (Nat.ble n 255) depthEight depth13)
      (BST.ofSortedAux dep n xsF).1

/-! ## 1. Unrolled `BST.casesOn` Lookup (`bstGet14`) and Adaptive-Fuel Bitwise Unpackers -/

def depth14 : Depth := .s depth13

/-- Linear-AST `BST.casesOn` lookup driven by `Depth.rec`: avoids both `@BST.rec`'s untaken-branch
thunk allocation and `seqBST`'s two-branch continuation duplication (`O(depth)` AST size). -/
def bstLookupD {α : Type} (d : α) (dep : Depth) : BST α → Nat → α :=
  @Depth.rec (fun _ => BST α → Nat → α)
    (fun t idx => BST.getD d t idx)
    (fun _ ih t idx =>
      match t with
      | .empty => d
      | .node k v l r =>
          bcond (Nat.beq idx k) v
            (ih (bcond (Nat.ble idx k) l r) idx))
    dep

@[inline] def bstGet14 {α : Type} (d : α) (t : BST α) (idx : Nat) : α :=
  bstLookupD d depth14 t idx

/-- Strict bitwise separation test matching `sepBit` via `bstGet14` and `bitIsSet`. -/
@[inline] def sepBitBw (sepByA : BST (BST Nat)) (u v : Nat) : Bool :=
  bcond (Nat.beq u v) false
    (forceNatK false (bstGet14 0 (bstGet14 .empty sepByA u) (Nat.shiftRight v 8)) fun mask =>
     bitIsSet mask (Nat.land v 255))

def unpackPBwStep : UnpackPState → UnpackPState
  | .done r => .done r
  | .cont n acc =>
      bcond (Nat.beq n 0) (.done (revList acc []))
        (forceNatK (.done []) (Nat.land n 4294967295) fun rem =>
         bcond (Nat.beq rem 0) (.done (revList acc []))
           (forceNatK (.done []) (Nat.sub rem 1) fun v =>
            forceNatK (.done []) (Nat.shiftRight n 32) fun n' =>
            forceNatK (.done []) (Nat.shiftRight v 15) fun a =>
            forceNatK (.done []) (Nat.land v 32767) fun b =>
            bcond (Nat.beq n' 0) (.done (revList ((a, b) :: acc) []))
              (.cont n' ((a, b) :: acc))))

def runUnpackPBw (t : BLoop) : UnpackPState → UnpackPState :=
  @BLoop.rec (fun _ => UnpackPState → UnpackPState)
    unpackPBwStep
    (fun _ _ ihL ihR st =>
      match ihL st with
      | .done res => .done res
      | .cont n acc =>
          forceNatK (.done []) n fun nF =>
          seqList acc fun accF =>
          ihR (.cont nF accF))
    t

/-- Adaptive-fuel bitwise pair unpacker (`O(1)` for `0..1` pairs, `8`/`32`/`2048`-step `BLoop`). -/
def unpackPairsBw (n0 : Nat) : List (Nat × Nat) :=
  bcond (Nat.beq n0 0) []
    (bcond (Nat.ble n0 4294967295)
      (forceNatK [] (Nat.sub n0 1) fun v =>
       forceNatK [] (Nat.shiftRight v 15) fun a =>
       forceNatK [] (Nat.land v 32767) fun b =>
       [(a, b)])
      (let t :=
         bcond (Nat.beq (Nat.shiftRight n0 256) 0) bLoop3
           (bcond (Nat.beq (Nat.shiftRight n0 1024) 0) bLoop5 bLoop11)
       match runUnpackPBw t (.cont n0 []) with
       | .done res => seqList res fun resF => resF
       | .cont _ _ => []))

def unpackUBwStep : UnpackUState → UnpackUState
  | .done r => .done r
  | .cont n acc =>
      bcond (Nat.beq n 0) (.done (revList acc []))
        (forceNatK (.done []) (Nat.land n 65535) fun rem =>
         bcond (Nat.beq rem 0) (.done (revList acc []))
           (forceNatK (.done []) (Nat.sub rem 1) fun v =>
            forceNatK (.done []) (Nat.shiftRight n 16) fun n' =>
            bcond (Nat.beq n' 0) (.done (revList (v :: acc) []))
              (.cont n' (v :: acc))))

def runUnpackUBw (t : BLoop) : UnpackUState → UnpackUState :=
  @BLoop.rec (fun _ => UnpackUState → UnpackUState)
    unpackUBwStep
    (fun _ _ ihL ihR st =>
      match ihL st with
      | .done res => .done res
      | .cont n acc =>
          forceNatK (.done []) n fun nF =>
          seqList acc fun accF =>
          ihR (.cont nF accF))
    t

/-- Adaptive-fuel bitwise `u16` unpacker (`16`/`64`/max-fuel `BLoop`). -/
def unpackU16BwWith (tMax : BLoop) (n0 : Nat) : Option (List Nat) :=
  let t :=
    bcond (Nat.beq (Nat.shiftRight n0 256) 0) bLoop4
      (bcond (Nat.beq (Nat.shiftRight n0 1024) 0) bLoop6 tMax)
  match runUnpackUBw t (.cont n0 []) with
  | .done res => seqList res fun resF => some resF
  | .cont _ _ => none

def buildVRBwStep (vCnt vLo : Nat) (rowsPacked : BST Nat) : BuildVRState → BuildVRState
  | .fail => .fail
  | .done p t m => .done p t m
  | .cont j tot maxLen acc =>
      bcond (Nat.ble vCnt j) (.done (revList acc []) tot maxLen)
        (forceNatK .fail (bstGet14 0 rowsPacked (Nat.add vLo j)) fun rawRow =>
         seqList (unpackPairsBw rawRow) fun row =>
         bcond (Bool.not (isStrictPairs row)) .fail
           (forceNatK .fail (listLen row 0) fun len =>
            forceNatK .fail (bcond (Nat.ble maxLen len) len maxLen) fun maxLen' =>
            forceNatK .fail (Nat.add j 1) fun j' =>
            forceNatK .fail (Nat.add tot len) fun tot' =>
            .cont j' tot' maxLen' ((j, row) :: acc)))

def mapSndRows (xs0 : List (Nat × List (Nat × Nat))) : List (List (Nat × Nat)) :=
  @List.rec (Nat × List (Nat × Nat)) (fun _ => List (List (Nat × Nat)))
    []
    (fun p _ ih => seqList p.2 fun r => seqList ih fun tl => r :: tl)
    xs0

/-! ## 2. `256`-Bit Band-Grouped Bitwise-OR Evaluator -/

/-- Bitmask item `(idx, idx &&& 255, mask)` belonging to `256`-bit band `idx >>> 8`. -/
structure OrBandItem where
  idx : Nat
  off : Nat
  mask : Nat

/-- Contiguous group of `OrBandItem`s sharing `band = idx >>> 8` with pre-ORed `bandOr`. -/
structure OrBandGroup where
  band : Nat
  bandOr : Nat
  items : List OrBandItem

def groupByBandOr (cs0 : List (Nat × OrBandItem)) :
    Nat → Nat → List OrBandItem → List OrBandGroup → List OrBandGroup :=
  @List.rec (Nat × OrBandItem)
    (fun _ => Nat → Nat → List OrBandItem → List OrBandGroup → List OrBandGroup)
    (fun curBand curOr curItems acc =>
      bcond curItems.isEmpty (revList acc [])
        (seqList (revList curItems []) fun itemsF =>
         revList ({ band := curBand, bandOr := curOr, items := itemsF } :: acc) []))
    (fun bc _ ih curBand curOr curItems acc =>
      let b := bc.1; let item := bc.2
      bcond curItems.isEmpty
        (ih b item.mask [item] acc)
        (bcond (Nat.beq b curBand)
          (forceNatK [] (Nat.lor curOr item.mask) fun s' =>
           ih curBand s' (item :: curItems) acc)
          (seqList (revList curItems []) fun itemsF =>
           ih b item.mask [item]
             ({ band := curBand, bandOr := curOr, items := itemsF } :: acc))))
    cs0

def orBandNonSep (selfIdx bMask : Nat) (items0 : List OrBandItem) : Nat → Nat :=
  @List.rec OrBandItem
    (fun _ => Nat → Nat)
    (fun acc => acc)
    (fun it _ ih acc =>
      let isSep := bcond (Nat.beq selfIdx it.idx) false (bitIsSet bMask it.off)
      bcond isSep (ih acc)
        (forceNatK 0 (Nat.lor acc it.mask) fun acc' => ih acc'))
    items0

def evalBandGroupsOr (selfIdx : Nat) (rowBands : BST Nat) (groups0 : List OrBandGroup) :
    Nat → Nat :=
  @List.rec OrBandGroup
    (fun _ => Nat → Nat)
    (fun acc => acc)
    (fun g _ ih acc =>
      forceNatK 0 (bstGet14 0 rowBands g.band) fun bMask =>
      bcond (Nat.beq bMask 0)
        (forceNatK 0 (Nat.lor acc g.bandOr) fun acc' => ih acc')
        (forceNatK 0 (orBandNonSep selfIdx bMask g.items acc) fun acc' => ih acc'))
    groups0

/-! ## 3. Left-Column `nCols`-Bit Mask Builder and Right-State `(nCols · vCnt)`-Bit Mask Builder -/

def buildColOrBandsRec (xs0 : List Nat) :
    Nat → List (Nat × OrBandItem) → List OrBandGroup :=
  @List.rec Nat
    (fun _ => Nat → List (Nat × OrBandItem) → List OrBandGroup)
    (fun _ acc => groupByBandOr (revList acc []) 0 0 [] [])
    (fun a1 _ ih curBit acc =>
      forceNatK [] a1 fun a1F =>
      forceNatK [] (Nat.shiftRight a1F 8) fun band =>
      forceNatK [] (Nat.land a1F 255) fun off =>
      forceNatK [] (Nat.shiftLeft curBit 1) fun nxtBit =>
      ih nxtBit ((band, { idx := a1F, off := off, mask := curBit }) :: acc))
    xs0

def buildColOrBands (activeAv : List Nat) : List OrBandGroup :=
  buildColOrBandsRec activeAv 1 []

def buildMaskLFromAuList (groups : List OrBandGroup) (sepLByA : BST (BST Nat))
    (aus0 : List Nat) : Nat → List (Nat × Nat) → BST Nat :=
  @List.rec Nat
    (fun _ => Nat → List (Nat × Nat) → BST Nat)
    (fun cnt acc => bstOfSortedLen cnt (revList acc []))
    (fun a _ ih cnt acc =>
      forceNatK .empty a fun aF =>
      seqBST (bstGet14 .empty sepLByA aF) fun aBands =>
      forceNatK .empty (Nat.lor (Nat.shiftLeft (evalBandGroupsOr aF aBands groups 0) 1) 1) fun mL1 =>
      forceNatK .empty (Nat.add cnt 1) fun cnt' =>
      ih cnt' ((aF, mL1) :: acc))
    aus0

inductive KJSingleState where
  | fail
  | done (w cnt : Nat)
  | cont (n minCode curW cntAcc : Nat)

def KJSingleState.toOption : KJSingleState → Option (Nat × Nat)
  | .done w cnt => some (w, cnt)
  | _ => none

instance : LoopState KJSingleState where
  branchLoop s k :=
    match s with
    | .fail => .fail
    | .done w c => .done w c
    | .cont n mc cw ca =>
        forceNatK .fail n fun nF =>
        forceNatK .fail mc fun mcF =>
        forceNatK .fail cw fun cwF =>
        forceNatK .fail ca fun caF =>
        k (.cont nF mcF cwF caF)

def evalKJOrStep (b1 nCols vCnt : Nat)
    (avTree : PTree Nat) (vRowsTree : PTree (List (Nat × Nat))) :
    KJSingleState → KJSingleState
  | .fail => .fail
  | .done w c => .done w c
  | .cont n minCode curW cntAcc =>
      bcond (Nat.beq n 0) (.done curW cntAcc)
        (forceNatK .fail (Nat.land n 16777215) fun rem =>
         bcond (Nat.beq rem 0) (.done curW cntAcc)
           (forceNatK .fail (Nat.sub rem 1) fun code =>
            bcond (Bool.not (Nat.ble minCode code)) .fail
              (forceNatK .fail (Nat.shiftRight code 8) fun k =>
               forceNatK .fail (Nat.land code 255) fun j =>
               bcond (Bool.not (Bool.and (natLt k nCols) (natLt j vCnt))) .fail
                 (match ptreeLookupFast avTree k, ptreeLookupFast vRowsTree j with
                  | some a1, some vRow =>
                      bcond (Bool.not (memPair a1 b1 vRow)) .fail
                        (forceNatK .fail (Nat.add (Nat.mul k vCnt) j) fun bitPos =>
                         forceNatK .fail (Nat.lor curW (Nat.shiftLeft 1 bitPos)) fun w' =>
                         forceNatK .fail (Nat.shiftRight n 24) fun n' =>
                         forceNatK .fail (Nat.add code 1) fun minCode' =>
                         forceNatK .fail (Nat.add cntAcc 1) fun cnt' =>
                         bcond (Nat.beq n' 0) (.done w' cnt')
                           (.cont n' minCode' w' cnt'))
                  | _, _ => .fail))))

def buildWOrGroups (nCols vCnt : Nat)
    (avTree : PTree Nat) (vRowsTree : PTree (List (Nat × Nat)))
    (bvs0 : List (Nat × Nat)) :
    Nat → Nat → List (Nat × OrBandItem) → Option (List OrBandGroup × Nat) :=
  @List.rec (Nat × Nat)
    (fun _ => Nat → Nat → List (Nat × OrBandItem) → Option (List OrBandGroup × Nat))
    (fun _ cnt acc => some (groupByBandOr (revList acc []) 0 0 [] [], cnt))
    (fun p _ ih minB cnt acc =>
      forceNatK none p.1 fun b1 =>
      forceNatK none p.2 fun kjPacked =>
      bcond (Bool.or (Bool.not (Nat.ble minB b1)) (Nat.beq kjPacked 0)) none
        (let tLoop :=
           bcond (Nat.beq (Nat.shiftRight kjPacked 384) 0) bLoop4
             (bcond (Nat.beq (Nat.shiftRight kjPacked 1536) 0) bLoop6 bLoop11)
         match KJSingleState.toOption
             (iterateBLoop (evalKJOrStep b1 nCols vCnt avTree vRowsTree)
               tLoop (.cont kjPacked 0 0 cnt)) with
         | some (w, cnt') =>
             forceNatK none w fun wF =>
             forceNatK none cnt' fun cntF =>
             forceNatK none (Nat.shiftRight b1 8) fun band =>
             forceNatK none (Nat.land b1 255) fun off =>
             forceNatK none (Nat.add b1 1) fun minB' =>
             ih minB' cntF ((band, { idx := b1, off := off, mask := wF }) :: acc)
         | none => none))
    bvs0

/-! ## 4. Single-Pass Streaming Sparse Column-Chunk Bitwise Inner Product -/

def extractNzCols (fuel vCnt vMaskOnes vCnt4 vMask4 : Nat) :
    Nat → Nat → Nat → List (Nat × Nat) → Nat × List (Nat × Nat) :=
  @Nat.rec (fun _ => Nat → Nat → Nat → List (Nat × Nat) → Nat × List (Nat × Nat))
    (fun _ _ supp acc => (supp, revList acc []))
    (fun _ ih k rem supp acc =>
      bcond (Nat.beq rem 0) (supp, revList acc [])
        (bcond (Nat.beq (Nat.land rem vMask4) 0)
          (forceNatK (0, []) (Nat.add k 4) fun k4 =>
           forceNatK (0, []) (Nat.shiftRight rem vCnt4) fun rem4 =>
           ih k4 rem4 supp acc)
          (forceNatK (0, []) (Nat.land rem vMaskOnes) fun chunk =>
           forceNatK (0, []) (Nat.add k 1) fun k1 =>
           forceNatK (0, []) (Nat.shiftRight rem vCnt) fun rem1 =>
           bcond (Nat.beq chunk 0)
             (ih k1 rem1 supp acc)
             (forceNatK (0, []) (Nat.lor supp (Nat.shiftLeft 1 k)) fun supp' =>
              ih k1 rem1 supp' ((k, chunk) :: acc)))))
    fuel

def dotInter (nz0 : List (Nat × Nat)) : Nat → Nat → Nat → Nat :=
  @List.rec (Nat × Nat) (fun _ => Nat → Nat → Nat → Nat)
    (fun _ _ acc => acc)
    (fun kc _ ih inter prevK acc =>
      let k := kc.1; let chunk := kc.2
      forceNatK 0 (Nat.shiftRight inter (Nat.sub k prevK)) fun inter' =>
      bcond (Nat.beq inter' 0) acc
        (bcond (Nat.beq (Nat.land inter' 1) 1)
          (forceNatK 0 (Nat.lor acc chunk) fun acc1 => ih inter' k acc1)
          (ih inter' k acc)))
    nz0

inductive BuStreamState where
  | fail
  | done (cnt : Nat) (pairs : List (Nat × Nat))
  | cont (n minA cnt : Nat) (revPairs : List (Nat × Nat))

def BuStreamState.toOption : BuStreamState → Option (Nat × List (Nat × Nat))
  | .done cnt pairs => some (cnt, pairs)
  | _ => none

instance : LoopState BuStreamState where
  branchLoop s k :=
    match s with
    | .fail => .fail
    | .done c p => .done c p
    | .cont n ma c rp =>
        forceNatK .fail n fun nF =>
        forceNatK .fail ma fun maF =>
        forceNatK .fail c fun cF =>
        seqList rp fun rpF =>
        k (.cont nF maF cF rpF)

def buStreamStep (suppMask : Nat) (nzCols : List (Nat × Nat)) (maskLBST : BST Nat) :
    BuStreamState → BuStreamState
  | .fail => .fail
  | .done c p => .done c p
  | .cont n minA cnt revPairs =>
      bcond (Nat.beq n 0) (.done cnt (revList revPairs []))
        (forceNatK .fail (Nat.land n 65535) fun rem =>
         bcond (Nat.beq rem 0) (.done cnt (revList revPairs []))
           (forceNatK .fail (Nat.sub rem 1) fun a =>
            bcond (Bool.not (Nat.ble minA a)) .fail
              (forceNatK .fail (bstGet14 0 maskLBST a) fun mL1 =>
               bcond (Nat.beq mL1 0) .fail
                 (forceNatK .fail (Nat.shiftRight mL1 1) fun mL =>
                  forceNatK .fail (Nat.land mL suppMask) fun inter =>
                  forceNatK .fail
                    (bcond (Nat.beq inter 0) 0 (dotInter nzCols inter 0 0))
                    fun hitV =>
                  forceNatK .fail (Nat.lor (Nat.shiftLeft hitV 1) 1) fun z =>
                  forceNatK .fail (Nat.shiftRight n 16) fun n' =>
                  forceNatK .fail (Nat.add cnt 1) fun cnt' =>
                  bcond (Nat.beq n' 0)
                    (.done cnt' (revList ((a, z) :: revPairs) []))
                    (forceNatK .fail (Nat.add a 1) fun minA' =>
                     .cont n' minA' cnt' ((a, z) :: revPairs))))))

def evalAllBuOrBanded (nCols vCnt vMaskOnes vCnt4 vMask4 : Nat)
    (wGroups : List OrBandGroup) (sepRByA : BST (BST Nat)) (maskLBST : BST Nat)
    (bus0 : List (Nat × Nat)) : Nat → Nat → List (Nat × BST Nat) → Option (BST (BST Nat)) :=
  @List.rec (Nat × Nat)
    (fun _ => Nat → Nat → List (Nat × BST Nat) → Option (BST (BST Nat)))
    (fun _ cntB acc => some (bstOfSortedLen cntB (revList acc [])))
    (fun p _ ih minB cntB acc =>
      forceNatK none p.1 fun b =>
      forceNatK none p.2 fun qAsPacked =>
      bcond (Bool.not (Nat.ble minB b)) none
        (bcond (Nat.beq qAsPacked 0) none
          (forceNatK none (Nat.add b 1) fun minB' =>
           forceNatK none (Nat.add cntB 1) fun cntB' =>
           bcond (Nat.ble qAsPacked 65535)
             (forceNatK none (Nat.sub qAsPacked 1) fun a0 =>
              forceNatK none (bstGet14 0 maskLBST a0) fun mL1 =>
              bcond (Nat.beq mL1 0) none
                (seqBST (bstGet14 .empty sepRByA b) fun bBands =>
                 forceNatK none (evalBandGroupsOr b bBands wGroups 0) fun preB =>
                 seqProd (extractNzCols nCols vCnt vMaskOnes vCnt4 vMask4 0 preB 0 [])
                   fun suppMask nzCols =>
                 forceNatK none (Nat.shiftRight mL1 1) fun mL =>
                 forceNatK none (Nat.land mL suppMask) fun inter =>
                 forceNatK none
                   (bcond (Nat.beq inter 0) 0 (dotInter nzCols inter 0 0))
                   fun hitV =>
                 forceNatK none (Nat.lor (Nat.shiftLeft hitV 1) 1) fun z =>
                 ih minB' cntB' ((b, .node a0 z .empty .empty) :: acc)))
             (seqBST (bstGet14 .empty sepRByA b) fun bBands =>
              forceNatK none (evalBandGroupsOr b bBands wGroups 0) fun preB =>
              seqProd (extractNzCols nCols vCnt vMaskOnes vCnt4 vMask4 0 preB 0 [])
                fun suppMask nzCols =>
              forceNatK none suppMask fun suppMaskF =>
              seqList nzCols fun nzColsF =>
              let tUnpack :=
                bcond (Nat.beq (Nat.shiftRight qAsPacked 256) 0) bLoop4
                  (bcond (Nat.beq (Nat.shiftRight qAsPacked 1024) 0) bLoop6 bLoop13)
              match BuStreamState.toOption
                  (iterateBLoop (buStreamStep suppMaskF nzColsF maskLBST)
                    tUnpack (.cont qAsPacked 0 0 [])) with
              | some (cntA, azPairs) =>
                  forceNatK none cntA fun cntAF =>
                  bcond (Bool.or (Nat.beq cntAF 0) (Bool.not (Nat.ble cntAF 8191))) none
                    (seqList azPairs fun azPairsF =>
                     seqBST (bstOfSortedLen cntAF azPairsF) fun inF =>
                     ih minB' cntB' ((b, inF) :: acc))
              | none => none))))
    bus0

/-! ## 5. Direct Diagonal Intra-Row Verifier and Streaming Bitwise `u`-Range Checker -/

def allSepFromPair (sepLByA sepRByA : BST (BST Nat)) (a b : Nat)
    (qs0 : List (Nat × Nat)) : Bool :=
  @List.rec (Nat × Nat) (fun _ => Bool)
    true
    (fun q _ ih =>
      let ok :=
        Bool.or
          (Bool.and (sepBitBw sepLByA a q.1) (sepBitBw sepLByA q.1 a))
          (Bool.and (sepBitBw sepRByA b q.2) (sepBitBw sepRByA q.2 b))
      bcond ok ih false)
    qs0

def checkRowIntraSep (sepLByA sepRByA : BST (BST Nat)) (row0 : List (Nat × Nat)) : Bool :=
  @List.rec (Nat × Nat) (fun _ => Bool)
    true
    (fun p ps ih => bcond (allSepFromPair sepLByA sepRByA p.1 p.2 ps) ih false)
    row0

inductive RawRowCheckState where
  | ok
  | fail
  | cont (n : Nat)

instance : LoopState RawRowCheckState where
  branchLoop s k :=
    match s with
    | .ok => .ok
    | .fail => .fail
    | .cont n => forceNatK .fail n fun nF => k (.cont nF)

def checkRawRowStep (upperMask : Nat) (zByBBST : BST (BST Nat)) :
    RawRowCheckState → RawRowCheckState
  | .ok => .ok
  | .fail => .fail
  | .cont n =>
      bcond (Nat.beq n 0) .ok
        (forceNatK .fail (Nat.land n 4294967295) fun rem =>
         bcond (Nat.beq rem 0) .ok
           (forceNatK .fail (Nat.sub rem 1) fun v =>
            forceNatK .fail (Nat.shiftRight v 15) fun a =>
            forceNatK .fail (Nat.land v 32767) fun b =>
            forceNatK .fail (bstGet14 0 (bstGet14 .empty zByBBST b) a) fun z =>
            bcond (Bool.or (Nat.beq z 0)
                (Bool.not (Nat.beq (Nat.land (Nat.shiftRight z 1) upperMask) 0)))
              .fail
              (forceNatK .fail (Nat.shiftRight n 32) fun n' =>
               bcond (Nat.beq n' 0) .ok (.cont n'))))

def checkRawRowOffDiag (upperMask : Nat) (zByBBST : BST (BST Nat)) (n0 : Nat) : Bool :=
  bcond (Nat.beq n0 0) true
    (bcond (Nat.ble n0 4294967295)
      (forceNatK false (Nat.sub n0 1) fun v =>
       forceNatK false (Nat.shiftRight v 15) fun a =>
       forceNatK false (Nat.land v 32767) fun b =>
       forceNatK false (bstGet14 0 (bstGet14 .empty zByBBST b) a) fun z =>
       Bool.and (Bool.not (Nat.beq z 0))
         (Nat.beq (Nat.land (Nat.shiftRight z 1) upperMask) 0))
      (let t :=
         bcond (Nat.beq (Nat.shiftRight n0 256) 0) bLoop3
           (bcond (Nat.beq (Nat.shiftRight n0 1024) 0) bLoop5 bLoop11)
       match iterateBLoop (checkRawRowStep upperMask zByBBST) t (.cont n0) with
       | .ok => true
       | _ => false))

inductive VerifyUBwState where
  | ok
  | fail
  | cont (uIdx : Nat)

instance : LoopState VerifyUBwState where
  branchLoop s k :=
    match s with
    | .ok => .ok
    | .fail => .fail
    | .cont u => forceNatK .fail u fun uF => k (.cont uF)

def verifyUBwStep (uEnd vLo vHi vBand vOff vMaskOnes : Nat)
    (sepLByA sepRByA : BST (BST Nat)) (rowsPacked : BST Nat) (sepGByA : BST (BST Nat))
    (zByBBST : BST (BST Nat)) : VerifyUBwState → VerifyUBwState
  | .ok => .ok
  | .fail => .fail
  | .cont uIdx =>
      bcond (Nat.ble uEnd uIdx) .ok
        (forceNatK .fail (bstGet14 0 (bstGet14 .empty sepGByA uIdx) vBand) fun bandMask =>
         forceNatK .fail (Nat.land (Nat.shiftRight bandMask vOff) vMaskOnes) fun sliceMask =>
         seqBool (Bool.and (Nat.ble vLo uIdx) (natLt uIdx vHi)) fun isDiag =>
         forceNatK .fail
           (bcond (natLt uIdx vLo) sliceMask
             (let d := Nat.add (Nat.sub uIdx vLo) 1
              Nat.shiftLeft (Nat.shiftRight sliceMask d) d))
           fun upperMask =>
         forceNatK .fail (Nat.add uIdx 1) fun uNxt =>
         let nextSt := bcond (Nat.ble uEnd uNxt) VerifyUBwState.ok (.cont uNxt)
         bcond isDiag
           (forceNatK .fail (bstGet14 0 rowsPacked uIdx) fun rawRow =>
            seqList (unpackPairsBw rawRow) fun row =>
            bcond (Bool.or (Bool.not (isStrictPairs row))
                (Bool.not (checkRowIntraSep sepLByA sepRByA row)))
              .fail
              (bcond (Nat.beq upperMask 0) nextSt
                (bcond (checkRawRowOffDiag upperMask zByBBST rawRow) nextSt .fail)))
           (bcond (Nat.beq upperMask 0) nextSt
             (forceNatK .fail (bstGet14 0 rowsPacked uIdx) fun rawRow =>
              bcond (checkRawRowOffDiag upperMask zByBBST rawRow) nextSt .fail)))

def checkCompactTileAux
    (sepLByA sepRByA : BST (BST Nat)) (rowsPacked : BST Nat) (sepGByA : BST (BST Nat))
    (nG : Nat) (t : CompactTileSpec) : Bool :=
  forceNatK false (capRangeEnd nG t.vLo t.V) fun vHi =>
  forceNatK false (capRangeEnd vHi t.uLo t.uCnt) fun uEnd =>
  bcond (Bool.or (Nat.ble vHi t.vLo) (Nat.ble uEnd t.uLo)) true
    (bcond (Bool.or (Bool.not (Nat.ble t.V 64))
        (Bool.not (Nat.beq (Nat.shiftRight t.vLo 8) (Nat.shiftRight (Nat.sub vHi 1) 8)))) false
      (forceNatK false (Nat.sub vHi t.vLo) fun vCnt =>
       forceNatK false (Nat.shiftRight t.vLo 8) fun vBand =>
       forceNatK false (Nat.land t.vLo 255) fun vOff =>
       forceNatK false (Nat.sub (Nat.shiftLeft 1 vCnt) 1) fun vMaskOnes =>
       forceNatK false (Nat.mul 4 vCnt) fun vCnt4 =>
       forceNatK false (Nat.sub (Nat.shiftLeft 1 vCnt4) 1) fun vMask4 =>
       match BuildVRState.toOption
           (iterateBLoop (buildVRBwStep vCnt t.vLo rowsPacked) bLoop6 (.cont 0 0 0 [])) with
       | some (vRowsPairs, expectedVTerms, _) =>
           forceNatK false expectedVTerms fun expectedVTerms =>
           bcond (Nat.beq expectedVTerms 0) true
             (match unpackU16BwWith bLoop10 t.actAvPacked with
              | none => false
              | some activeAv =>
                  forceNatK false (listLen activeAv 0) fun nCols =>
                  bcond (Bool.or (Nat.beq nCols 0)
                      (Bool.or (Bool.not (Nat.ble nCols 8191)) (Bool.not (isStrictAsc activeAv 0))))
                    false
                    (seqList (buildColOrBands activeAv) fun colGroups =>
                     let avTree := PTree.ofList 13 activeAv
                     let vRowsTree := PTree.ofList 6 (mapSndRows vRowsPairs)
                     bcond (Bool.not (Nat.ble (listLen t.bvGroups 0) 8191)) false
                       (match buildWOrGroups nCols vCnt avTree vRowsTree t.bvGroups 0 0 [] with
                        | none => false
                        | some (wGroups, verifiedVTerms) =>
                            forceNatK false verifiedVTerms fun verifiedVTerms =>
                            seqList wGroups fun wGroups =>
                            bcond (Bool.not (Nat.beq verifiedVTerms expectedVTerms)) false
                              (match unpackU16BwWith bLoop13 t.auPacked with
                               | none => false
                               | some auList =>
                                   bcond (Bool.or (Bool.not (isStrictAsc auList 0))
                                       (Bool.not (Nat.ble (listLen auList 0) 8191)))
                                     false
                                     (seqBST (buildMaskLFromAuList colGroups sepLByA auList 0 []) fun maskLBST =>
                                      bcond (Bool.not (Nat.ble (listLen t.buGroups 0) 8191)) false
                                        (match evalAllBuOrBanded nCols vCnt vMaskOnes vCnt4 vMask4
                                            wGroups sepRByA maskLBST t.buGroups 0 0 [] with
                                         | none => false
                                         | some zByBBST =>
                                             seqBST zByBBST fun zByBBST =>
                                             forceNatK false (Nat.sub uEnd t.uLo) fun uSpan =>
                                             bcond (Bool.not (Nat.ble uSpan 16384)) false
                                               (let tULoop :=
                                                  bcond (Nat.ble uSpan 256) bLoop8
                                                    (bcond (Nat.ble uSpan 1024) bLoop10 bLoop14)
                                                match iterateBLoop
                                                    (verifyUBwStep uEnd t.vLo vHi vBand vOff vMaskOnes
                                                      sepLByA sepRByA rowsPacked sepGByA zByBBST)
                                                    tULoop (.cont t.uLo) with
                                                | .ok => true
                                                | _ => false)))))))
       | none => false))

def checkCompactTileBatch (sepLByA sepRByA : BST (BST Nat))
    (rowsPacked : BST Nat) (sepGByA : BST (BST Nat))
    (nG : Nat) (ts0 : List CompactTileSpec) : Bool :=
  @List.rec CompactTileSpec (fun _ => Bool)
    true
    (fun t _ ih =>
      bcond (checkCompactTileAux sepLByA sepRByA rowsPacked sepGByA nG t)
        ih false)
    ts0

end

end TruthMines.ShannonCapacitySevenCycle
