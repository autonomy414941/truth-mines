import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator

/-!
# Compact Single-`Nat` Kronecker Tile Evaluator for `C₇^{\boxtimes d}`

Eliminates redundant `locSepR` trees and `auHints` column-index payloads from `2D` product tile
certificates by:

1. Grouping active left columns `a₁` and right row weights `w(b₁)` by `256`-bit separation bands
   (`BandItem`, `BandGroup`, `groupByBand`), skipping zero-mask bands in `O(1)` (`evalBandGroups`)
   and testing non-zero band masks directly against `sepLByA` and `sepRByA`.
2. Representing full-width column polynomials (`nCols ≤ 8191`, empirically `≤ 167`) as single `Nat`
   base-`X` integers (`Z = X^{nCols} · X^{nCols}`), batching `8` left states per GMP multiplication
   (`mulEightStep`) with a direct `1`-state fast path (`qAsPacked ≤ 65535`).
3. Checking `4`-lane zero blocks of `sliceMask` via `B^4` shifts (`checkSliceMaskShift`) and
   evaluating powers of `2` via a balanced literal tree (`pow256LitBST`).
-/

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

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

def depthFour : Depth := .s (.s (.s (.s .z)))
def depthEight : Depth := .s (.s (.s (.s depthFour)))

/-- Adaptive-depth balanced `BST` constructor with direct `0..3`-element fast paths. -/
@[inline] def bstOfSortedFast {α : Type} (xs : List (Nat × α)) : BST α :=
  match xs with
  | [] => .empty
  | [(k0, v0)] => .node k0 v0 .empty .empty
  | [(k0, v0), (k1, v1)] => .node k1 v1 (.node k0 v0 .empty .empty) .empty
  | [(k0, v0), (k1, v1), (k2, v2)] =>
      .node k1 v1 (.node k0 v0 .empty .empty) (.node k2 v2 .empty .empty)
  | xsF =>
      forceNat (lenList xsF 0) fun n =>
      let dep := bcond (Nat.ble n 15) depthFour (bcond (Nat.ble n 255) depthEight depth13)
      (BST.ofSortedAux dep n xsF).1

def buildPowListRec (n0 Base : Nat) : Nat → Nat → List (Nat × Nat) → List (Nat × Nat) :=
  @Nat.rec (fun _ => Nat → Nat → List (Nat × Nat) → List (Nat × Nat))
    (fun _ _ acc => revList acc [])
    (fun _ ih i cur acc =>
      forceNat (Nat.mul cur Base) fun nxt =>
      forceNat (Nat.add i 1) fun i' =>
      ih i' nxt ((i, cur) :: acc))
    n0

def buildPowBSTFast (N Base : Nat) : BST Nat :=
  bstOfSortedFast (buildPowListRec N Base 0 1 [])

/-! ## `256`-Bit Band Grouping and Zero-Band Skipping Evaluator -/

/-- Weighted item `(idx, 2^(idx % 256), weight)` belonging to `256`-bit band `idx / 256`. -/
structure BandItem where
  idx : Nat
  pTwo : Nat
  weight : Nat

/-- Contiguous group of `BandItem`s sharing `band = idx / 256` with pre-summed `bandSum`. -/
structure BandGroup where
  band : Nat
  bandSum : Nat
  items : List BandItem

def groupByBand (cs0 : List (Nat × BandItem)) :
    Nat → Nat → List BandItem → List BandGroup → List BandGroup :=
  @List.rec (Nat × BandItem)
    (fun _ => Nat → Nat → List BandItem → List BandGroup → List BandGroup)
    (fun curBand curSum curItems acc =>
      bcond curItems.isEmpty (revList acc [])
        (revList ({ band := curBand, bandSum := curSum, items := revList curItems [] } :: acc) []))
    (fun bc _ ih curBand curSum curItems acc =>
      let b := bc.1; let item := bc.2
      bcond curItems.isEmpty
        (ih b item.weight [item] acc)
        (bcond (Nat.beq b curBand)
          (forceNat (Nat.add curSum item.weight) fun s' =>
           ih curBand s' (item :: curItems) acc)
          (ih b item.weight [item]
            ({ band := curBand, bandSum := curSum, items := revList curItems [] } :: acc))))
    cs0

def sumBandNonSep (selfIdx bMask : Nat) (items0 : List BandItem) : Nat → Nat :=
  @List.rec BandItem
    (fun _ => Nat → Nat)
    (fun acc => acc)
    (fun it _ ih acc =>
      let isSep :=
        bcond (Nat.beq selfIdx it.idx) false
          (Nat.beq (Nat.mod (Nat.div bMask it.pTwo) 2) 1)
      bcond isSep (ih acc)
        (forceNat (Nat.add acc it.weight) fun acc' => ih acc'))
    items0

def evalBandGroups (selfIdx : Nat) (rowBands : BST Nat) (groups0 : List BandGroup) : Nat → Nat :=
  @List.rec BandGroup
    (fun _ => Nat → Nat)
    (fun acc => acc)
    (fun g _ ih acc =>
      forceNat (rowBands.getD 0 g.band) fun bMask =>
      bcond (Nat.beq bMask 0)
        (forceNat (Nat.add acc g.bandSum) fun acc' => ih acc')
        (forceNat (sumBandNonSep selfIdx bMask g.items acc) fun acc' => ih acc'))
    groups0

/-! ## Left-Column Band Construction and `preL` Builder -/

def buildColBandsRec (X : Nat) (p256 : BST Nat) (xs0 : List Nat) :
    Nat → Nat → Nat → List (Nat × BandItem) → List (Nat × Nat) →
      List BandGroup × BST Nat × Nat × Nat :=
  @List.rec Nat
    (fun _ => Nat → Nat → Nat → List (Nat × BandItem) → List (Nat × Nat) →
      List BandGroup × BST Nat × Nat × Nat)
    (fun _ curX prevX accC accP =>
      (groupByBand accC 0 0 [] [], bstOfSortedFast (revList accP []), curX, prevX))
    (fun a1 _ ih idxRev curX _ accC accP =>
      forceNat (Nat.div a1 256) fun band =>
      forceNat (p256.getD 1 (Nat.mod a1 256)) fun p2 =>
      forceNat (Nat.mul curX X) fun nxtX =>
      forceNat (Nat.add idxRev 1) fun idxRev' =>
      ih idxRev' nxtX curX
        ((band, { idx := a1, pTwo := p2, weight := curX }) :: accC)
        ((idxRev, curX) :: accP))
    xs0

def buildColBandsAndPowX (X : Nat) (p256 : BST Nat) (activeAv : List Nat) :
    List BandGroup × BST Nat × Nat × Nat :=
  buildColBandsRec X p256 (revList activeAv []) 0 1 1 [] []

def buildPreLFromAuList (groups : List BandGroup) (sepLByA : BST (BST Nat))
    (aus0 : List Nat) : List (Nat × Nat) → BST Nat :=
  @List.rec Nat
    (fun _ => List (Nat × Nat) → BST Nat)
    (fun acc => bstOfSortedFast (revList acc []))
    (fun a _ ih acc =>
      seqBST (sepLByA.getD .empty a) fun aBands =>
      forceNat (Nat.add (evalBandGroups a aBands groups 0) 1) fun poly1 =>
      ih ((a, poly1) :: acc))
    aus0

/-! ## Single-`Nat` Right-State Polynomial Builder (`buildWGroups`) -/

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
        forceNat n fun nF =>
        forceNat mc fun mcF =>
        forceNat cw fun cwF =>
        forceNat ca fun caF =>
        k (.cont nF mcF cwF caF)

def evalKJSingleStep (b1 nCols vCnt : Nat) (avBST powBBST powXBST : BST Nat)
    (vRowsBST : BST (List (Nat × Nat))) : KJSingleState → KJSingleState
  | .fail => .fail
  | .done w c => .done w c
  | .cont n minCode curW cntAcc =>
      bcond (Nat.beq n 0) (.done curW cntAcc)
        (let rem := Nat.mod n 16777216
         bcond (Nat.beq rem 0) (.done curW cntAcc)
           (let code := Nat.sub rem 1
            bcond (Bool.not (Nat.ble minCode code)) .fail
              (let k := Nat.div code 256
               let j := Nat.mod code 256
               bcond (Bool.not (Bool.and (Nat.ble (Nat.add k 1) nCols) (Nat.ble (Nat.add j 1) vCnt))) .fail
                 (let a1 := avBST.getD 65537 k
                  bcond (Bool.not (memPair a1 b1 (vRowsBST.getD [] j))) .fail
                    (let term := Nat.mul (powBBST.getD 0 j) (powXBST.getD 0 k)
                     forceNat (Nat.add curW term) fun w' =>
                     forceNat (Nat.div n 16777216) fun n' =>
                     forceNat (Nat.add code 1) fun minCode' =>
                     forceNat (Nat.add cntAcc 1) fun cnt' =>
                     .cont n' minCode' w' cnt')))))

def buildWGroups (tLoop : BLoop) (nCols vCnt : Nat) (p256 avBST powBBST powXBST : BST Nat)
    (vRowsBST : BST (List (Nat × Nat))) (bvs0 : List (Nat × Nat)) :
    Nat → Nat → List (Nat × BandItem) → Option (List BandGroup × Nat) :=
  @List.rec (Nat × Nat)
    (fun _ => Nat → Nat → List (Nat × BandItem) → Option (List BandGroup × Nat))
    (fun _ cnt acc => some (groupByBand (revList acc []) 0 0 [] [], cnt))
    (fun p _ ih minB cnt acc =>
      let b1 := p.1; let kjPacked := p.2
      bcond (Bool.or (Bool.not (Nat.ble minB b1)) (Nat.beq kjPacked 0)) none
        (match KJSingleState.toOption
            (iterateBLoop (evalKJSingleStep b1 nCols vCnt avBST powBBST powXBST vRowsBST)
              tLoop (.cont kjPacked 0 0 cnt)) with
         | some (w, cnt') =>
             forceNat w fun wF =>
             forceNat (Nat.div b1 256) fun band =>
             forceNat (p256.getD 1 (Nat.mod b1 256)) fun p2 =>
             ih (Nat.add b1 1) cnt' ((band, { idx := b1, pTwo := p2, weight := wF }) :: acc)
         | none => none))
    bvs0

/-! ## `8`-Row `Z`-Batched Single-`Nat` Kronecker Dot-Product Evaluator -/

def takeDropEight {α : Type} : List α → List α × List α
  | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: rest => ([a0, a1, a2, a3, a4, a5, a6, a7], rest)
  | xs => (xs, [])

def packRowsZ (Z : Nat) (preLBST : BST Nat) (as0 : List Nat) : Option Nat :=
  @List.rec Nat (fun _ => Option Nat)
    (some 0)
    (fun a _ ih =>
      let r1 := preLBST.getD 0 a
      bcond (Nat.beq r1 0) none
        (match ih with
         | none => none
         | some hi =>
             forceNat (Nat.add (Nat.sub r1 1) (Nat.mul Z hi)) fun res =>
             some res))
    as0

def extractPushZ (Xprev X Z : Nat) (as0 : List Nat) : Nat → List (Nat × Nat) → List (Nat × Nat) :=
  @List.rec Nat (fun _ => Nat → List (Nat × Nat) → List (Nat × Nat))
    (fun _ acc => acc)
    (fun a _ ih cur acc =>
      let chunk := Nat.mod cur Z
      let dot := Nat.mod (Nat.div chunk Xprev) X
      forceNat (Nat.add dot 1) fun dot1 =>
      forceNat (Nat.div cur Z) fun nxt =>
      ih nxt ((a, dot1) :: acc))
    as0

inductive MulEightState where
  | fail
  | done (pairs : List (Nat × Nat))
  | cont (qAs : List Nat) (revPairs : List (Nat × Nat))

def MulEightState.toOption : MulEightState → Option (List (Nat × Nat))
  | .done p => some p
  | _ => none

instance : LoopState MulEightState where
  branchLoop s k :=
    match s with
    | .fail => .fail
    | .done p => .done p
    | .cont q rp =>
        seqList q fun qF =>
        seqList rp fun rpF =>
        k (.cont qF rpF)

def mulEightStep (Xprev X Z preB : Nat) (preLBST : BST Nat) : MulEightState → MulEightState
  | .fail => .fail
  | .done p => .done p
  | .cont [] revPairs => .done (revList revPairs [])
  | .cont qAs revPairs =>
      seqProd (takeDropEight qAs) fun batchAs restAs =>
      match packRowsZ Z preLBST batchAs with
      | none => .fail
      | some mA =>
          forceNat (Nat.mul mA preB) fun prod =>
          seqList (extractPushZ Xprev X Z batchAs prod revPairs) fun revPairs' =>
          bcond restAs.isEmpty (.done (revList revPairs' [])) (.cont restAs revPairs')

def evalAllBuBanded (tUnpack tMul : BLoop) (Xprev X Z : Nat)
    (wGroups : List BandGroup) (sepRByA : BST (BST Nat)) (preLBST : BST Nat)
    (bus0 : List (Nat × Nat)) : Nat → List (Nat × BST Nat) → Option (BST (BST Nat)) :=
  @List.rec (Nat × Nat)
    (fun _ => Nat → List (Nat × BST Nat) → Option (BST (BST Nat)))
    (fun _ acc => some (bstOfSortedFast (revList acc [])))
    (fun p _ ih minB acc =>
      let b := p.1; let qAsPacked := p.2
      bcond (Bool.not (Nat.ble minB b)) none
        (bcond (Nat.beq qAsPacked 0) none
          (bcond (Nat.ble qAsPacked 65535)
            (forceNat (Nat.sub qAsPacked 1) fun a0 =>
             let r1 := preLBST.getD 0 a0
             bcond (Nat.beq r1 0) none
               (seqBST (sepRByA.getD .empty b) fun bBands =>
                forceNat (evalBandGroups b bBands wGroups 0) fun preBF =>
                forceNat (Nat.mul (Nat.sub r1 1) preBF) fun prod =>
                forceNat (Nat.add (Nat.mod (Nat.div prod Xprev) X) 1) fun dot1 =>
                ih (Nat.add b 1) ((b, .node a0 dot1 .empty .empty) :: acc)))
            (match unpackU16With tUnpack qAsPacked with
             | none => none
             | some qAs =>
                 bcond (Bool.or qAs.isEmpty
                     (Bool.or (Bool.not (isStrictAsc qAs 0)) (Bool.not (Nat.ble (lenList qAs 0) 8191))))
                   none
                   (seqBST (sepRByA.getD .empty b) fun bBands =>
                    forceNat (evalBandGroups b bBands wGroups 0) fun preBF =>
                    match MulEightState.toOption
                        (iterateBLoop (mulEightStep Xprev X Z preBF preLBST) tMul (.cont qAs [])) with
                    | some azPairs =>
                        seqBST (bstOfSortedFast azPairs) fun inF =>
                        ih (Nat.add b 1) ((b, inF) :: acc)
                    | none => none)))))
    bus0

/-! ## `4`-Lane `B^4`-Shifted Slice-Mask Checker and `u`-Row Verifier -/

def checkSliceMaskShift (fuel : Nat) (uIdx vLo B B4 : Nat) :
    Nat → Nat → Nat → Bool :=
  @Nat.rec (fun _ => Nat → Nat → Nat → Bool)
    (fun _ _ remMask => Nat.beq remMask 0)
    (fun _ ih j curYu remMask =>
      bcond (Nat.beq remMask 0) true
        (bcond (Nat.beq (Nat.mod remMask 16) 0)
          (forceNat (Nat.div curYu B4) fun nxtYu4 =>
           forceNat (Nat.div remMask 16) fun nxtMask4 =>
           forceNat (Nat.add j 4) fun j4 =>
           ih j4 nxtYu4 nxtMask4)
          (forceNat (Nat.mod remMask 2) fun bit =>
           forceNat (Nat.div remMask 2) fun nxtMask =>
           forceNat (Nat.div curYu B) fun nxtYu =>
           forceNat (Nat.add j 1) fun j' =>
           bcond (Bool.or (Nat.beq bit 0) (Nat.ble (Nat.add vLo j) uIdx))
             (ih j' nxtYu nxtMask)
             (bcond (Nat.beq (Nat.mod curYu B) 0) (ih j' nxtYu nxtMask) false))))
    fuel

def verifyURangeDirect (fuel : Nat) (uEnd vLo vHi vCnt vBand vShift vMaskMod B B4 maxVRowLen : Nat)
    (rowsPacked : BST Nat) (sepGByA : BST (BST Nat))
    (powBBST : BST Nat) (zByBBST : BST (BST Nat)) : Nat → Bool :=
  @Nat.rec (fun _ => Nat → Bool)
    (fun uIdx => Nat.ble uEnd uIdx)
    (fun _ ih uIdx =>
      bcond (Nat.ble uEnd uIdx) true
        (let bandMask := (sepGByA.getD .empty uIdx).getD 0 vBand
         forceNat (Nat.mod (Nat.div bandMask vShift) vMaskMod) fun sliceMask =>
         let isDiag := Bool.and (Nat.ble vLo uIdx) (Nat.ble (Nat.add uIdx 1) vHi)
         forceNat (Nat.add uIdx 1) fun uNxt =>
         bcond (Bool.and (Bool.not isDiag) (Nat.beq sliceMask 0))
           (ih uNxt)
           (let row := unpackPairsFO (rowsPacked.getD 0 uIdx)
            forceNat (lenList row 0) fun rowLen =>
            bcond (Bool.or (Bool.not (isStrictPairs row))
                (Bool.not (Nat.ble (Nat.add (Nat.mul rowLen maxVRowLen) 1) B)))
              false
              (match sumRowZ zByBBST row 0 with
               | none => false
               | some Yu =>
                   let diagOk :=
                     bcond isDiag
                       (let pU := powBBST.getD 0 (Nat.sub uIdx vLo)
                        Nat.beq (Nat.mod (Nat.div Yu pU) B) rowLen)
                       true
                   let sepOk := checkSliceMaskShift vCnt uIdx vLo B B4 0 Yu sliceMask
                   bcond (Bool.and diagOk sepOk) (ih uNxt) false))))
    fuel

def checkCompactTileAux (p256 : BST Nat)
    (sepLByA sepRByA : BST (BST Nat)) (rowsPacked : BST Nat) (sepGByA : BST (BST Nat))
    (nG : Nat) (t : CompactTileSpec) : Bool :=
  let vHi := capRangeEnd nG t.vLo t.V
  let uEnd := capRangeEnd vHi t.uLo t.uCnt
  bcond (Bool.or (Nat.ble vHi t.vLo) (Nat.ble uEnd t.uLo)) true
    (bcond (Bool.or (Bool.not (Nat.ble t.V 64))
        (Bool.or (Nat.beq t.wBits 0)
          (Bool.not (Nat.beq (Nat.div t.vLo 256) (Nat.div (Nat.sub vHi 1) 256))))) false
      (let vCnt := Nat.sub vHi t.vLo
       forceNat (Nat.div t.vLo 256) fun vBand =>
       forceNat (p256.getD 1 (Nat.mod t.vLo 256)) fun vShift =>
       forceNat (Nat.pow 2 vCnt) fun vMaskMod =>
       forceNat (Nat.pow 2 t.wBits) fun B =>
       forceNat (Nat.mul (Nat.mul B B) (Nat.mul B B)) fun B4 =>
       forceNat (Nat.pow B t.V) fun bPowV =>
       forceNat (Nat.pow 2 (Nat.add (Nat.mul t.V t.wBits) 18)) fun X =>
       seqBST (buildPowBSTFast t.V B) fun powBBST =>
       match BuildVRState.toOption (iterateBLoop (buildVRStep vCnt t.vLo rowsPacked) bLoop8 (.cont 0 0 0 [])) with
       | some (vRowsPairs, expectedVTerms, maxVRowLen) =>
           bcond (Nat.beq expectedVTerms 0) true
             (bcond (Bool.not (Nat.ble (Nat.add (Nat.mul expectedVTerms bPowV) 1) X)) false
               (match unpackU16With bLoop10 t.actAvPacked with
                | none => false
                | some activeAv =>
                    forceNat (lenList activeAv 0) fun nCols =>
                    bcond (Bool.or (Nat.beq nCols 0)
                        (Bool.or (Bool.not (Nat.ble nCols 8191)) (Bool.not (isStrictAsc activeAv 0))))
                      false
                      (seqProd (buildColBandsAndPowX X p256 activeAv) fun colGroups cxMeta =>
                       seqProd cxMeta fun powXBST cxMeta2 =>
                       seqProd cxMeta2 fun xN Xprev =>
                       seqList colGroups fun colGroups =>
                       seqBST powXBST fun powXBST =>
                       forceNat xN fun xN =>
                       forceNat Xprev fun Xprev =>
                       seqBST (bstOfSortedFast (numberList activeAv 0 [])) fun avBST =>
                       seqBST (bstOfSortedFast vRowsPairs) fun vRowsBST =>
                       bcond (Bool.not (Nat.ble (lenList t.bvGroups 0) 8191)) false
                         (match buildWGroups bLoop11 nCols vCnt p256 avBST powBBST powXBST vRowsBST t.bvGroups 0 0 [] with
                          | none => false
                          | some (wGroups, verifiedVTerms) =>
                              seqList wGroups fun wGroups =>
                              bcond (Bool.not (Nat.beq verifiedVTerms expectedVTerms)) false
                                (match unpackU16With bLoop13 t.auPacked with
                                 | none => false
                                 | some auList =>
                                     bcond (Bool.or (Bool.not (isStrictAsc auList 0))
                                         (Bool.not (Nat.ble (lenList auList 0) 8191)))
                                       false
                                       (seqBST (buildPreLFromAuList colGroups sepLByA auList []) fun preLBST =>
                                        bcond (Bool.not (Nat.ble (lenList t.buGroups 0) 8191)) false
                                          (forceNat (Nat.mul xN xN) fun Z =>
                                           match evalAllBuBanded bLoop13 bLoop10 Xprev X Z wGroups sepRByA preLBST t.buGroups 0 [] with
                                           | none => false
                                           | some zByBBST =>
                                               seqBST zByBBST fun zByBBST =>
                                               verifyURangeDirect (Nat.sub uEnd t.uLo) uEnd t.vLo vHi vCnt vBand vShift vMaskMod
                                                 B B4 maxVRowLen rowsPacked sepGByA powBBST zByBBST t.uLo)))))))
       | none => false))

def pow256LitBST : BST Nat :=
  (@BST.node Nat 127 0x80000000000000000000000000000000 (@BST.node Nat 63 0x8000000000000000 (@BST.node Nat 31 0x80000000 (@BST.node Nat 15 32768 (@BST.node Nat 7 128 (@BST.node Nat 3 8 (@BST.node Nat 1 2 (@BST.node Nat 0 1 (@BST.empty Nat) (@BST.empty Nat)) (@BST.node Nat 2 4 (@BST.empty Nat) (@BST.empty Nat))) (@BST.node Nat 5 32 (@BST.node Nat 4 16 (@BST.empty Nat) (@BST.empty Nat)) (@BST.node Nat 6 64 (@BST.empty Nat) (@BST.empty Nat)))) (@BST.node Nat 11 2048 (@BST.node Nat 9 512 (@BST.node Nat 8 256 (@BST.empty Nat) (@BST.empty Nat)) (@BST.node Nat 10 1024 (@BST.empty Nat) (@BST.empty Nat))) (@BST.node Nat 13 8192 (@BST.node Nat 12 4096 (@BST.empty Nat) (@BST.empty Nat)) (@BST.node Nat 14 16384 (@BST.empty Nat) (@BST.empty Nat))))) (@BST.node Nat 23 0x800000 (@BST.node Nat 19 0x80000 (@BST.node Nat 17 0x20000 (@BST.node Nat 16 0x10000 (@BST.empty Nat) (@BST.empty Nat)) (@BST.node Nat 18 0x40000 (@BST.empty Nat) (@BST.empty Nat))) (@BST.node Nat 21 0x200000 (@BST.node Nat 20 0x100000 (@BST.empty Nat) (@BST.empty Nat)) (@BST.node Nat 22 0x400000 (@BST.empty Nat) (@BST.empty Nat)))) (@BST.node Nat 27 0x8000000 (@BST.node Nat 25 0x2000000 (@BST.node Nat 24 0x1000000 (@BST.empty Nat) (@BST.empty Nat)) (@BST.node Nat 26 0x4000000 (@BST.empty Nat) (@BST.empty Nat))) (@BST.node Nat 29 0x20000000 (@BST.node Nat 28 0x10000000 (@BST.empty Nat) (@BST.empty Nat)) (@BST.node Nat 30 0x40000000 (@BST.empty Nat) (@BST.empty Nat)))))) (@BST.node Nat 47 0x800000000000 (@BST.node Nat 39 0x8000000000 (@BST.node Nat 35 0x800000000 (@BST.node Nat 33 0x200000000 (@BST.node Nat 32 0x100000000 (@BST.empty Nat) (@BST.empty Nat)) (@BST.node Nat 34 0x400000000 (@BST.empty Nat) (@BST.empty Nat))) (@BST.node Nat 37 0x2000000000 (@BST.node Nat 36 0x1000000000 (@BST.empty Nat) (@BST.empty Nat)) (@BST.node Nat 38 0x4000000000 (@BST.empty Nat) (@BST.empty Nat)))) (@BST.node Nat 43 0x80000000000 (@BST.node Nat 41 0x20000000000 (@BST.node Nat 40 0x10000000000 (@BST.empty Nat) (@BST.empty Nat)) (@BST.node Nat 42 0x40000000000 (@BST.empty Nat) (@BST.empty Nat))) (@BST.node Nat 45 0x200000000000 (@BST.node Nat 44 0x100000000000 (@BST.empty Nat) (@BST.empty Nat)) (@BST.node Nat 46 0x400000000000 (@BST.empty Nat) (@BST.empty Nat))))) (@BST.node Nat 55 0x80000000000000 (@BST.node Nat 51 0x8000000000000 (@BST.node Nat 49 0x2000000000000 (@BST.node Nat 48 0x1000000000000 (@BST.empty Nat) (@BST.empty Nat)) (@BST.node Nat 50 0x4000000000000 (@BST.empty Nat) (@BST.empty Nat))) (@BST.node Nat 53 0x20000000000000 (@BST.node Nat 52 0x10000000000000 (@BST.empty Nat) (@BST.empty Nat)) (@BST.node Nat 54 0x40000000000000 (@BST.empty Nat) (@BST.empty Nat)))) (@BST.node Nat 59 0x800000000000000 (@BST.node Nat 57 0x200000000000000 (@BST.node Nat 56 0x100000000000000 (@BST.empty Nat) (@BST.empty Nat)) (@BST.node Nat 58 0x400000000000000 (@BST.empty Nat) (@BST.empty Nat))) (@BST.node Nat 61 0x2000000000000000 (@BST.node Nat 60 0x1000000000000000 (@BST.empty Nat) (@BST.empty Nat)) (@BST.node Nat 62 0x4000000000000000 (@BST.empty Nat) (@BST.empty Nat))))))) (@BST.node Nat 95 0x800000000000000000000000 (@BST.node Nat 79 0x80000000000000000000 (@BST.node Nat 71 0x800000000000000000 (@BST.node Nat 67 0x80000000000000000 (@BST.node Nat 65 0x20000000000000000 (@BST.node Nat 64 0x10000000000000000 (@BST.empty Nat) (@BST.empty Nat)) (@BST.node Nat 66 0x40000000000000000 (@BST.empty Nat) (@BST.empty Nat))) (@BST.node Nat 69 0x200000000000000000 (@BST.node Nat 68 0x100000000000000000 (@BST.empty Nat) (@BST.empty Nat)) (@BST.node Nat 70 0x400000000000000000 (@BST.empty Nat) (@BST.empty Nat)))) (@BST.node Nat 75 0x8000000000000000000 (@BST.node Nat 73 0x2000000000000000000 (@BST.node Nat 72 0x1000000000000000000 (@BST.empty Nat) (@BST.empty Nat)) (@BST.node Nat 74 0x4000000000000000000 (@BST.empty Nat) (@BST.empty Nat))) (@BST.node Nat 77 0x20000000000000000000 (@BST.node Nat 76 0x10000000000000000000 (@BST.empty Nat) (@BST.empty Nat)) (@BST.node Nat 78 0x40000000000000000000 (@BST.empty Nat) (@BST.empty Nat))))) (@BST.node Nat 87 0x8000000000000000000000 (@BST.node Nat 83 0x800000000000000000000 (@BST.node Nat 81 0x200000000000000000000 (@BST.node Nat 80 0x100000000000000000000 (@BST.empty Nat) (@BST.empty Nat)) (@BST.node Nat 82 0x400000000000000000000 (@BST.empty Nat) (@BST.empty Nat))) (@BST.node Nat 85 0x2000000000000000000000 (@BST.node Nat 84 0x1000000000000000000000 (@BST.empty Nat) (@BST.empty Nat)) (@BST.node Nat 86 0x4000000000000000000000 (@BST.empty Nat) (@BST.empty Nat)))) (@BST.node Nat 91 0x80000000000000000000000 (@BST.node Nat 89 0x20000000000000000000000 (@BST.node Nat 88 0x10000000000000000000000 (@BST.empty Nat) (@BST.empty Nat)) (@BST.node Nat 90 0x40000000000000000000000 (@BST.empty Nat) (@BST.empty Nat))) (@BST.node Nat 93 0x200000000000000000000000 (@BST.node Nat 92 0x100000000000000000000000 (@BST.empty Nat) (@BST.empty Nat)) (@BST.node Nat 94 0x400000000000000000000000 (@BST.empty Nat) (@BST.empty Nat)))))) (@BST.node Nat 111 0x8000000000000000000000000000 (@BST.node Nat 103 0x80000000000000000000000000 (@BST.node Nat 99 0x8000000000000000000000000 (@BST.node Nat 97 0x2000000000000000000000000 (@BST.node Nat 96 0x1000000000000000000000000 (@BST.empty Nat) (@BST.empty Nat)) (@BST.node Nat 98 0x4000000000000000000000000 (@BST.empty Nat) (@BST.empty Nat))) (@BST.node Nat 101 0x20000000000000000000000000 (@BST.node Nat 100 0x10000000000000000000000000 (@BST.empty Nat) (@BST.empty Nat)) (@BST.node Nat 102 0x40000000000000000000000000 (@BST.empty Nat) (@BST.empty Nat)))) (@BST.node Nat 107 0x800000000000000000000000000 (@BST.node Nat 105 0x200000000000000000000000000 (@BST.node Nat 104 0x100000000000000000000000000 (@BST.empty Nat) (@BST.empty Nat)) (@BST.node Nat 106 0x400000000000000000000000000 (@BST.empty Nat) (@BST.empty Nat))) (@BST.node Nat 109 0x2000000000000000000000000000 (@BST.node Nat 108 0x1000000000000000000000000000 (@BST.empty Nat) (@BST.empty Nat)) (@BST.node Nat 110 0x4000000000000000000000000000 (@BST.empty Nat) (@BST.empty Nat))))) (@BST.node Nat 119 0x800000000000000000000000000000 (@BST.node Nat 115 0x80000000000000000000000000000 (@BST.node Nat 113 0x20000000000000000000000000000 (@BST.node Nat 112 0x10000000000000000000000000000 (@BST.empty Nat) (@BST.empty Nat)) (@BST.node Nat 114 0x40000000000000000000000000000 (@BST.empty Nat) (@BST.empty Nat))) (@BST.node Nat 117 0x200000000000000000000000000000 (@BST.node Nat 116 0x100000000000000000000000000000 (@BST.empty Nat) (@BST.empty Nat)) (@BST.node Nat 118 0x400000000000000000000000000000 (@BST.empty Nat) (@BST.empty Nat)))) (@BST.node Nat 123 0x8000000000000000000000000000000 (@BST.node Nat 121 0x2000000000000000000000000000000 (@BST.node Nat 120 0x1000000000000000000000000000000 (@BST.empty Nat) (@BST.empty Nat)) (@BST.node Nat 122 0x4000000000000000000000000000000 (@BST.empty Nat) (@BST.empty Nat))) (@BST.node Nat 125 0x20000000000000000000000000000000 (@BST.node Nat 124 0x10000000000000000000000000000000 (@BST.empty Nat) (@BST.empty Nat)) (@BST.node Nat 126 0x40000000000000000000000000000000 (@BST.empty Nat) (@BST.empty Nat)))))))) (@BST.node Nat 191 0x800000000000000000000000000000000000000000000000 (@BST.node Nat 159 0x8000000000000000000000000000000000000000 (@BST.node Nat 143 0x800000000000000000000000000000000000 (@BST.node Nat 135 0x8000000000000000000000000000000000 (@BST.node Nat 131 0x800000000000000000000000000000000 (@BST.node Nat 129 0x200000000000000000000000000000000 (@BST.node Nat 128 0x100000000000000000000000000000000 (@BST.empty Nat) (@BST.empty Nat)) (@BST.node Nat 130 0x400000000000000000000000000000000 (@BST.empty Nat) (@BST.empty Nat))) (@BST.node Nat 133 0x2000000000000000000000000000000000 (@BST.node Nat 132 0x1000000000000000000000000000000000 (@BST.empty Nat) (@BST.empty Nat)) (@BST.node Nat 134 0x4000000000000000000000000000000000 (@BST.empty Nat) (@BST.empty Nat)))) (@BST.node Nat 139 0x80000000000000000000000000000000000 (@BST.node Nat 137 0x20000000000000000000000000000000000 (@BST.node Nat 136 0x10000000000000000000000000000000000 (@BST.empty Nat) (@BST.empty Nat)) (@BST.node Nat 138 0x40000000000000000000000000000000000 (@BST.empty Nat) (@BST.empty Nat))) (@BST.node Nat 141 0x200000000000000000000000000000000000 (@BST.node Nat 140 0x100000000000000000000000000000000000 (@BST.empty Nat) (@BST.empty Nat)) (@BST.node Nat 142 0x400000000000000000000000000000000000 (@BST.empty Nat) (@BST.empty Nat))))) (@BST.node Nat 151 0x80000000000000000000000000000000000000 (@BST.node Nat 147 0x8000000000000000000000000000000000000 (@BST.node Nat 145 0x2000000000000000000000000000000000000 (@BST.node Nat 144 0x1000000000000000000000000000000000000 (@BST.empty Nat) (@BST.empty Nat)) (@BST.node Nat 146 0x4000000000000000000000000000000000000 (@BST.empty Nat) (@BST.empty Nat))) (@BST.node Nat 149 0x20000000000000000000000000000000000000 (@BST.node Nat 148 0x10000000000000000000000000000000000000 (@BST.empty Nat) (@BST.empty Nat)) (@BST.node Nat 150 0x40000000000000000000000000000000000000 (@BST.empty Nat) (@BST.empty Nat)))) (@BST.node Nat 155 0x800000000000000000000000000000000000000 (@BST.node Nat 153 0x200000000000000000000000000000000000000 (@BST.node Nat 152 0x100000000000000000000000000000000000000 (@BST.empty Nat) (@BST.empty Nat)) (@BST.node Nat 154 0x400000000000000000000000000000000000000 (@BST.empty Nat) (@BST.empty Nat))) (@BST.node Nat 157 0x2000000000000000000000000000000000000000 (@BST.node Nat 156 0x1000000000000000000000000000000000000000 (@BST.empty Nat) (@BST.empty Nat)) (@BST.node Nat 158 0x4000000000000000000000000000000000000000 (@BST.empty Nat) (@BST.empty Nat)))))) (@BST.node Nat 175 0x80000000000000000000000000000000000000000000 (@BST.node Nat 167 0x800000000000000000000000000000000000000000 (@BST.node Nat 163 0x80000000000000000000000000000000000000000 (@BST.node Nat 161 0x20000000000000000000000000000000000000000 (@BST.node Nat 160 0x10000000000000000000000000000000000000000 (@BST.empty Nat) (@BST.empty Nat)) (@BST.node Nat 162 0x40000000000000000000000000000000000000000 (@BST.empty Nat) (@BST.empty Nat))) (@BST.node Nat 165 0x200000000000000000000000000000000000000000 (@BST.node Nat 164 0x100000000000000000000000000000000000000000 (@BST.empty Nat) (@BST.empty Nat)) (@BST.node Nat 166 0x400000000000000000000000000000000000000000 (@BST.empty Nat) (@BST.empty Nat)))) (@BST.node Nat 171 0x8000000000000000000000000000000000000000000 (@BST.node Nat 169 0x2000000000000000000000000000000000000000000 (@BST.node Nat 168 0x1000000000000000000000000000000000000000000 (@BST.empty Nat) (@BST.empty Nat)) (@BST.node Nat 170 0x4000000000000000000000000000000000000000000 (@BST.empty Nat) (@BST.empty Nat))) (@BST.node Nat 173 0x20000000000000000000000000000000000000000000 (@BST.node Nat 172 0x10000000000000000000000000000000000000000000 (@BST.empty Nat) (@BST.empty Nat)) (@BST.node Nat 174 0x40000000000000000000000000000000000000000000 (@BST.empty Nat) (@BST.empty Nat))))) (@BST.node Nat 183 0x8000000000000000000000000000000000000000000000 (@BST.node Nat 179 0x800000000000000000000000000000000000000000000 (@BST.node Nat 177 0x200000000000000000000000000000000000000000000 (@BST.node Nat 176 0x100000000000000000000000000000000000000000000 (@BST.empty Nat) (@BST.empty Nat)) (@BST.node Nat 178 0x400000000000000000000000000000000000000000000 (@BST.empty Nat) (@BST.empty Nat))) (@BST.node Nat 181 0x2000000000000000000000000000000000000000000000 (@BST.node Nat 180 0x1000000000000000000000000000000000000000000000 (@BST.empty Nat) (@BST.empty Nat)) (@BST.node Nat 182 0x4000000000000000000000000000000000000000000000 (@BST.empty Nat) (@BST.empty Nat)))) (@BST.node Nat 187 0x80000000000000000000000000000000000000000000000 (@BST.node Nat 185 0x20000000000000000000000000000000000000000000000 (@BST.node Nat 184 0x10000000000000000000000000000000000000000000000 (@BST.empty Nat) (@BST.empty Nat)) (@BST.node Nat 186 0x40000000000000000000000000000000000000000000000 (@BST.empty Nat) (@BST.empty Nat))) (@BST.node Nat 189 0x200000000000000000000000000000000000000000000000 (@BST.node Nat 188 0x100000000000000000000000000000000000000000000000 (@BST.empty Nat) (@BST.empty Nat)) (@BST.node Nat 190 0x400000000000000000000000000000000000000000000000 (@BST.empty Nat) (@BST.empty Nat))))))) (@BST.node Nat 223 0x80000000000000000000000000000000000000000000000000000000 (@BST.node Nat 207 0x8000000000000000000000000000000000000000000000000000 (@BST.node Nat 199 0x80000000000000000000000000000000000000000000000000 (@BST.node Nat 195 0x8000000000000000000000000000000000000000000000000 (@BST.node Nat 193 0x2000000000000000000000000000000000000000000000000 (@BST.node Nat 192 0x1000000000000000000000000000000000000000000000000 (@BST.empty Nat) (@BST.empty Nat)) (@BST.node Nat 194 0x4000000000000000000000000000000000000000000000000 (@BST.empty Nat) (@BST.empty Nat))) (@BST.node Nat 197 0x20000000000000000000000000000000000000000000000000 (@BST.node Nat 196 0x10000000000000000000000000000000000000000000000000 (@BST.empty Nat) (@BST.empty Nat)) (@BST.node Nat 198 0x40000000000000000000000000000000000000000000000000 (@BST.empty Nat) (@BST.empty Nat)))) (@BST.node Nat 203 0x800000000000000000000000000000000000000000000000000 (@BST.node Nat 201 0x200000000000000000000000000000000000000000000000000 (@BST.node Nat 200 0x100000000000000000000000000000000000000000000000000 (@BST.empty Nat) (@BST.empty Nat)) (@BST.node Nat 202 0x400000000000000000000000000000000000000000000000000 (@BST.empty Nat) (@BST.empty Nat))) (@BST.node Nat 205 0x2000000000000000000000000000000000000000000000000000 (@BST.node Nat 204 0x1000000000000000000000000000000000000000000000000000 (@BST.empty Nat) (@BST.empty Nat)) (@BST.node Nat 206 0x4000000000000000000000000000000000000000000000000000 (@BST.empty Nat) (@BST.empty Nat))))) (@BST.node Nat 215 0x800000000000000000000000000000000000000000000000000000 (@BST.node Nat 211 0x80000000000000000000000000000000000000000000000000000 (@BST.node Nat 209 0x20000000000000000000000000000000000000000000000000000 (@BST.node Nat 208 0x10000000000000000000000000000000000000000000000000000 (@BST.empty Nat) (@BST.empty Nat)) (@BST.node Nat 210 0x40000000000000000000000000000000000000000000000000000 (@BST.empty Nat) (@BST.empty Nat))) (@BST.node Nat 213 0x200000000000000000000000000000000000000000000000000000 (@BST.node Nat 212 0x100000000000000000000000000000000000000000000000000000 (@BST.empty Nat) (@BST.empty Nat)) (@BST.node Nat 214 0x400000000000000000000000000000000000000000000000000000 (@BST.empty Nat) (@BST.empty Nat)))) (@BST.node Nat 219 0x8000000000000000000000000000000000000000000000000000000 (@BST.node Nat 217 0x2000000000000000000000000000000000000000000000000000000 (@BST.node Nat 216 0x1000000000000000000000000000000000000000000000000000000 (@BST.empty Nat) (@BST.empty Nat)) (@BST.node Nat 218 0x4000000000000000000000000000000000000000000000000000000 (@BST.empty Nat) (@BST.empty Nat))) (@BST.node Nat 221 0x20000000000000000000000000000000000000000000000000000000 (@BST.node Nat 220 0x10000000000000000000000000000000000000000000000000000000 (@BST.empty Nat) (@BST.empty Nat)) (@BST.node Nat 222 0x40000000000000000000000000000000000000000000000000000000 (@BST.empty Nat) (@BST.empty Nat)))))) (@BST.node Nat 239 0x800000000000000000000000000000000000000000000000000000000000 (@BST.node Nat 231 0x8000000000000000000000000000000000000000000000000000000000 (@BST.node Nat 227 0x800000000000000000000000000000000000000000000000000000000 (@BST.node Nat 225 0x200000000000000000000000000000000000000000000000000000000 (@BST.node Nat 224 0x100000000000000000000000000000000000000000000000000000000 (@BST.empty Nat) (@BST.empty Nat)) (@BST.node Nat 226 0x400000000000000000000000000000000000000000000000000000000 (@BST.empty Nat) (@BST.empty Nat))) (@BST.node Nat 229 0x2000000000000000000000000000000000000000000000000000000000 (@BST.node Nat 228 0x1000000000000000000000000000000000000000000000000000000000 (@BST.empty Nat) (@BST.empty Nat)) (@BST.node Nat 230 0x4000000000000000000000000000000000000000000000000000000000 (@BST.empty Nat) (@BST.empty Nat)))) (@BST.node Nat 235 0x80000000000000000000000000000000000000000000000000000000000 (@BST.node Nat 233 0x20000000000000000000000000000000000000000000000000000000000 (@BST.node Nat 232 0x10000000000000000000000000000000000000000000000000000000000 (@BST.empty Nat) (@BST.empty Nat)) (@BST.node Nat 234 0x40000000000000000000000000000000000000000000000000000000000 (@BST.empty Nat) (@BST.empty Nat))) (@BST.node Nat 237 0x200000000000000000000000000000000000000000000000000000000000 (@BST.node Nat 236 0x100000000000000000000000000000000000000000000000000000000000 (@BST.empty Nat) (@BST.empty Nat)) (@BST.node Nat 238 0x400000000000000000000000000000000000000000000000000000000000 (@BST.empty Nat) (@BST.empty Nat))))) (@BST.node Nat 247 0x80000000000000000000000000000000000000000000000000000000000000 (@BST.node Nat 243 0x8000000000000000000000000000000000000000000000000000000000000 (@BST.node Nat 241 0x2000000000000000000000000000000000000000000000000000000000000 (@BST.node Nat 240 0x1000000000000000000000000000000000000000000000000000000000000 (@BST.empty Nat) (@BST.empty Nat)) (@BST.node Nat 242 0x4000000000000000000000000000000000000000000000000000000000000 (@BST.empty Nat) (@BST.empty Nat))) (@BST.node Nat 245 0x20000000000000000000000000000000000000000000000000000000000000 (@BST.node Nat 244 0x10000000000000000000000000000000000000000000000000000000000000 (@BST.empty Nat) (@BST.empty Nat)) (@BST.node Nat 246 0x40000000000000000000000000000000000000000000000000000000000000 (@BST.empty Nat) (@BST.empty Nat)))) (@BST.node Nat 251 0x800000000000000000000000000000000000000000000000000000000000000 (@BST.node Nat 249 0x200000000000000000000000000000000000000000000000000000000000000 (@BST.node Nat 248 0x100000000000000000000000000000000000000000000000000000000000000 (@BST.empty Nat) (@BST.empty Nat)) (@BST.node Nat 250 0x400000000000000000000000000000000000000000000000000000000000000 (@BST.empty Nat) (@BST.empty Nat))) (@BST.node Nat 253 0x2000000000000000000000000000000000000000000000000000000000000000 (@BST.node Nat 252 0x1000000000000000000000000000000000000000000000000000000000000000 (@BST.empty Nat) (@BST.empty Nat)) (@BST.node Nat 254 0x4000000000000000000000000000000000000000000000000000000000000000 (@BST.empty Nat) (@BST.node Nat 255 0x8000000000000000000000000000000000000000000000000000000000000000 (@BST.empty Nat) (@BST.empty Nat))))))))))

def checkCompactTileBatch (sepLByA sepRByA : BST (BST Nat))
    (rowsPacked : BST Nat) (sepGByA : BST (BST Nat))
    (nG : Nat) (ts0 : List CompactTileSpec) : Bool :=
  @List.rec CompactTileSpec (fun _ => Bool)
    true
    (fun t _ ih =>
      bcond (checkCompactTileAux pow256LitBST sepLByA sepRByA rowsPacked sepGByA nG t)
        ih false)
    ts0

end

end TruthMines.ShannonCapacitySevenCycle
