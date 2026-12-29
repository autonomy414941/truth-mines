module

public import TruthMines.Results.ShannonCapacitySevenCycle.GrammarEvaluator

/-!
# Divide-and-Conquer Block-Transpose Symmetry Verifier for `sepByA`

Verifies lower-to-upper symmetry of `256`-bit band-masked separation tables (`LowerSymmRowOK`)
on `256 × 256` band blocks `(bU, bV)` (`bV ≤ bU`) in `O(1)` `BST` lookups per row via:

1. Zero-skipping binary divide-and-conquer bit spreading (`spreadJoin`: `1 → 2 → 4 → ... → 256`
   bits mapped across base-`256` lanes).
2. Binary `8`-row strip transposition (`transJoin`: `1 → 2 → 4 → 8` right-hand rows packed into
   `256` base-`256` byte lanes).
3. Lockstep `256`-row byte-lane dominance checking (`bitsLeJoin`: `1 → 2 → 4 → 8` bits per byte)
   with immediate zero-block and exhausted-strip short-circuiting.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

noncomputable section

def spreadOne (m : Nat) : Nat :=
  Nat.mod m 2

def spreadJoin (twoK twoEightK : Nat) (sub : Nat → Nat) (m : Nat) : Nat :=
  bcond (Nat.beq m 0) 0
    (forceNat (sub (Nat.mod m twoK)) fun lo =>
     forceNat (sub (Nat.div m twoK)) fun hi =>
     Nat.add lo (Nat.mul twoEightK hi))

def spreadTwo : Nat → Nat := spreadJoin 2 256 spreadOne
def spreadFour : Nat → Nat := spreadJoin 4 65536 spreadTwo
def spreadEight (pFour : Nat) : Nat → Nat := spreadJoin 16 pFour spreadFour
def spreadSixteen (pFour pEight : Nat) : Nat → Nat := spreadJoin 256 pEight (spreadEight pFour)
def spreadThirtyTwo (pFour pEight pSixteen : Nat) : Nat → Nat :=
  spreadJoin 65536 pSixteen (spreadSixteen pFour pEight)
def spreadSixtyFour (twoThirtyTwo pFour pEight pSixteen pThirtyTwo : Nat) : Nat → Nat :=
  spreadJoin twoThirtyTwo pThirtyTwo (spreadThirtyTwo pFour pEight pSixteen)
def spreadHundredTwentyEight
    (twoThirtyTwo twoSixtyFour pFour pEight pSixteen pThirtyTwo pSixtyFour : Nat) : Nat → Nat :=
  spreadJoin twoSixtyFour pSixtyFour
    (spreadSixtyFour twoThirtyTwo pFour pEight pSixteen pThirtyTwo)
def spreadTwoFiftySix
    (twoThirtyTwo twoSixtyFour twoHundredTwentyEight
     pFour pEight pSixteen pThirtyTwo pSixtyFour pHundredTwentyEight : Nat) : Nat → Nat :=
  spreadJoin twoHundredTwentyEight pHundredTwentyEight
    (spreadHundredTwentyEight twoThirtyTwo twoSixtyFour pFour pEight pSixteen pThirtyTwo pSixtyFour)

structure SpreadConsts where
  twoThirtyTwo : Nat
  twoSixtyFour : Nat
  twoHundredTwentyEight : Nat
  pFour : Nat
  pEight : Nat
  pSixteen : Nat
  pThirtyTwo : Nat
  pSixtyFour : Nat
  pHundredTwentyEight : Nat

def mkSpreadConsts : SpreadConsts :=
  forceNat (Nat.pow 2 32) fun t32 =>
  forceNat (Nat.mul t32 t32) fun t64 =>
  forceNat (Nat.mul t64 t64) fun t128 =>
  forceNat t32 fun p4 =>
  forceNat t64 fun p8 =>
  forceNat t128 fun p16 =>
  forceNat (Nat.mul p16 p16) fun p32 =>
  forceNat (Nat.mul p32 p32) fun p64 =>
  forceNat (Nat.mul p64 p64) fun p128 =>
  { twoThirtyTwo := t32, twoSixtyFour := t64, twoHundredTwentyEight := t128,
    pFour := p4, pEight := p8, pSixteen := p16,
    pThirtyTwo := p32, pSixtyFour := p64, pHundredTwentyEight := p128 }

def spreadFull (sc : SpreadConsts) (m : Nat) : Nat :=
  spreadTwoFiftySix
    sc.twoThirtyTwo sc.twoSixtyFour sc.twoHundredTwentyEight
    sc.pFour sc.pEight sc.pSixteen sc.pThirtyTwo sc.pSixtyFour sc.pHundredTwentyEight m

def transOne (sc : SpreadConsts) (bU : Nat) (sepByA : BST (BST Nat)) (v : Nat) : Nat :=
  spreadFull sc ((sepByA.getD .empty v).getD 0 bU)

def transJoin (halfLen twoHalf : Nat) (sub : Nat → Nat) (v : Nat) : Nat :=
  forceNat (sub v) fun lo =>
  forceNat (sub (Nat.add v halfLen)) fun hi =>
  Nat.add lo (Nat.mul twoHalf hi)

def transTwo (sc : SpreadConsts) (bU : Nat) (sepByA : BST (BST Nat)) : Nat → Nat :=
  transJoin 1 2 (transOne sc bU sepByA)

def transFour (sc : SpreadConsts) (bU : Nat) (sepByA : BST (BST Nat)) : Nat → Nat :=
  transJoin 2 4 (transTwo sc bU sepByA)

def transEight (sc : SpreadConsts) (bU : Nat) (sepByA : BST (BST Nat)) : Nat → Nat :=
  transJoin 4 16 (transFour sc bU sepByA)

def bitsLeOne (lim mU mV : Nat) : Bool :=
  bcond (Nat.beq lim 0) true
    (bcond (Bool.and (Nat.beq (Nat.mod mU 2) 1) (Nat.beq (Nat.mod mV 2) 0)) false true)

def bitsLeJoin (halfBits twoHalf : Nat) (sub : Nat → Nat → Nat → Bool)
    (lim mU mV : Nat) : Bool :=
  bcond (Bool.or (Nat.beq lim 0) (Nat.beq mU 0)) true
    (bcond (sub lim (Nat.mod mU twoHalf) (Nat.mod mV twoHalf))
      (bcond (Nat.ble lim halfBits) true
        (sub (Nat.sub lim halfBits) (Nat.div mU twoHalf) (Nat.div mV twoHalf)))
      false)

def bitsLeTwo : Nat → Nat → Nat → Bool := bitsLeJoin 1 2 bitsLeOne
def bitsLeFour : Nat → Nat → Nat → Bool := bitsLeJoin 2 4 bitsLeTwo
def bitsLeEight : Nat → Nat → Nat → Bool := bitsLeJoin 4 16 bitsLeFour

inductive InitSymmRowsState where
  | done (anyNZ : Bool) (res : List Nat)
  | cont (i : Nat) (anyNZ : Bool) (acc : List Nat)

def initSymmRowsStep (nG uBase vBandBase bV : Nat) (sepByA : BST (BST Nat)) :
    InitSymmRowsState → InitSymmRowsState
  | .done z r => .done z r
  | .cont i anyNZ acc =>
      bcond (Nat.ble 256 i) (.done anyNZ (revList acc []))
        (forceNat (Nat.add uBase i) fun u =>
         forceNat (Nat.add i 1) fun i' =>
         let m :=
           bcond (Bool.or (Nat.ble nG u) (Nat.ble u vBandBase)) 0
             ((sepByA.getD .empty u).getD 0 bV)
         let anyNZ' := bcond (Nat.beq m 0) anyNZ true
         .cont i' anyNZ' (m :: acc))

def runInitSymmRows (step : InitSymmRowsState → InitSymmRowsState) (t : BLoop) :
    InitSymmRowsState → InitSymmRowsState :=
  @BLoop.rec (fun _ => InitSymmRowsState → InitSymmRowsState)
    step
    (fun _ _ ihL ihR st =>
      match ihL st with
      | .done z r => .done z r
      | .cont i z acc => ihR (.cont i z acc))
    t

def stepSymmStripRows (uBase stripVBase : Nat) (ms0 : List Nat) :
    Nat → Nat → Bool → List Nat → Option (Bool × List Nat) :=
  @List.rec Nat
    (fun _ => Nat → Nat → Bool → List Nat → Option (Bool × List Nat))
    (fun _ _ anyNZ acc => some (anyNZ, revList acc []))
    (fun mU _ ih i curT anyNZ acc =>
      forceNat (Nat.mod curT 256) fun byteV =>
      forceNat (Nat.div curT 256) fun nxtT =>
      forceNat (Nat.add i 1) fun i' =>
      bcond (Nat.beq mU 0)
        (ih i' nxtT anyNZ (0 :: acc))
        (forceNat (Nat.add uBase i) fun u =>
         bcond (Nat.ble u stripVBase)
           (ih i' nxtT anyNZ (0 :: acc))
           (forceNat (Nat.mod mU 256) fun byteU =>
            forceNat (Nat.div mU 256) fun nxtMU =>
            let lim := Nat.sub u stripVBase
            bcond (bitsLeEight lim byteU byteV)
              (let anyNZ' := bcond (Nat.beq nxtMU 0) anyNZ true
               ih i' nxtT anyNZ' (nxtMU :: acc))
              none)))
    ms0

inductive SymmStripState where
  | ok
  | fail
  | cont (s : Nat) (ms : List Nat)

def symmStripStep (sc : SpreadConsts) (uBase vBandBase bU : Nat) (sepByA : BST (BST Nat)) :
    SymmStripState → SymmStripState
  | .ok => .ok
  | .fail => .fail
  | .cont s ms =>
      bcond (Nat.ble 32 s) .ok
        (forceNat (Nat.add vBandBase (Nat.mul s 8)) fun stripVBase =>
         forceNat (transEight sc bU sepByA stripVBase) fun T =>
         match stepSymmStripRows uBase stripVBase ms 0 T false [] with
         | none => .fail
         | some (anyNZ, nxtMs) =>
             bcond anyNZ (.cont (Nat.add s 1) nxtMs) .ok)

def runSymmStrips (step : SymmStripState → SymmStripState) (t : BLoop) :
    SymmStripState → SymmStripState :=
  @BLoop.rec (fun _ => SymmStripState → SymmStripState)
    step
    (fun _ _ ihL ihR st =>
      match ihL st with
      | .ok => .ok
      | .fail => .fail
      | .cont s ms => ihR (.cont s ms))
    t

def checkFastSymmBlockAux (sc : SpreadConsts) (nG bU bV : Nat) (sepByA : BST (BST Nat)) : Bool :=
  bcond (Bool.not (Nat.ble bV bU)) true
    (forceNat (Nat.mul bU 256) fun uBase =>
     forceNat (Nat.mul bV 256) fun vBandBase =>
     match runInitSymmRows (initSymmRowsStep nG uBase vBandBase bV sepByA) bLoop9 (.cont 0 false []) with
     | .cont _ _ _ => false
     | .done anyNZ ms =>
         bcond (Bool.not anyNZ) true
           (match runSymmStrips (symmStripStep sc uBase vBandBase bU sepByA) bLoop6 (.cont 0 ms) with
            | .ok => true
            | _ => false))

def checkFastSymmBlockBatchAux (sc : SpreadConsts) (nG : Nat) (sepByA : BST (BST Nat))
    (bs0 : List (Nat × Nat)) : Bool :=
  @List.rec (Nat × Nat) (fun _ => Bool)
    true
    (fun p _ ih =>
      bcond (checkFastSymmBlockAux sc nG p.1 p.2 sepByA) ih false)
    bs0

def checkFastSymmBlockBatch (nG : Nat) (sepByA : BST (BST Nat))
    (blocks : List (Nat × Nat)) : Bool :=
  match mkSpreadConsts with
  | sc => checkFastSymmBlockBatchAux sc nG sepByA blocks

def checkSymmBlocksCover (nG : Nat) (blocks : List (Nat × Nat)) : Bool :=
  let rec go (curBU curBV : Nat) : List (Nat × Nat) → Bool
    | [] => false
    | (bU, bV) :: rest =>
        if Bool.and (Nat.beq bU curBU) (Nat.beq bV curBV) then
          if Nat.ble curBU curBV then
            let nxtBU := Nat.add curBU 1
            match rest with
            | [] => Nat.ble nG (Nat.mul nxtBU 256)
            | _ :: _ => go nxtBU 0 rest
          else
            go curBU (Nat.add curBV 1) rest
        else false
  if Nat.beq nG 0 then true else go 0 0 blocks

/-! ## Band-Cached Zero-Allocation `sepRPacked` Range and Batch Verifier -/

inductive FastRRowState where
  | ok
  | fail
  | cont (n minB curBand bandMask : Nat)

def fastRRowStep (nR selfB : Nat) (powBST bBands : BST Nat) :
    FastRRowState → FastRRowState
  | .ok => .ok
  | .fail => .fail
  | .cont n minB curBand bandMask =>
      bcond (Nat.beq n 0) .ok
        (let rem := Nat.mod n 65536
         bcond (Nat.beq rem 0) .ok
           (let bVal := Nat.sub rem 1
            bcond (Bool.or (Bool.not (Nat.ble minB bVal))
                           (Bool.or (Bool.not (Nat.ble (Nat.add bVal 1) nR))
                                    (Nat.beq selfB bVal))) .fail
              (forceNat (Nat.div bVal 256) fun band =>
               forceNat (bcond (Nat.beq band curBand) bandMask (bBands.getD 0 band)) fun bMask =>
               let pTwo := powBST.getD 1 (Nat.mod bVal 256)
               bcond (Bool.not (Nat.beq (Nat.mod (Nat.div bMask pTwo) 2) 1)) .fail
                 (forceNat (Nat.div n 65536) fun nNext =>
                  forceNat (Nat.add bVal 1) fun minBNext =>
                  .cont nNext minBNext band bMask))))

def runFastRRow (step : FastRRowState → FastRRowState) (t : BLoop) :
    FastRRowState → FastRRowState :=
  @BLoop.rec (fun _ => FastRRowState → FastRRowState)
    step
    (fun _ _ ihL ihR st =>
      match ihL st with
      | .ok => .ok
      | .fail => .fail
      | .cont n minB curBand bandMask => ihR (.cont n minB curBand bandMask))
    t

def checkFastRPackedRow (nR selfB : Nat) (powBST sepRPacked : BST Nat)
    (sepRByA : BST (BST Nat)) : Bool :=
  let nInit := sepRPacked.getD 0 selfB
  bcond (Nat.beq nInit 0) true
    (let bBands := sepRByA.getD .empty selfB
     seqBST bBands fun bBands =>
     match runFastRRow (fastRRowStep nR selfB powBST bBands)
         bLoop13 (.cont nInit 0 0 (bBands.getD 0 0)) with
     | .ok => true
     | _ => false)

inductive FastRRangeState where
  | ok
  | fail
  | cont (b : Nat)

def fastRRangeStep (nR bEnd : Nat) (powBST sepRPacked : BST Nat)
    (sepRByA : BST (BST Nat)) : FastRRangeState → FastRRangeState
  | .ok => .ok
  | .fail => .fail
  | .cont b =>
      bcond (Nat.ble bEnd b) .ok
        (bcond (checkFastRPackedRow nR b powBST sepRPacked sepRByA)
          (forceNat (Nat.add b 1) fun bNext => .cont bNext)
          .fail)

def runFastRRange (step : FastRRangeState → FastRRangeState) (t : BLoop) :
    FastRRangeState → FastRRangeState :=
  @BLoop.rec (fun _ => FastRRangeState → FastRRangeState)
    step
    (fun _ _ ihL ihR st =>
      match ihL st with
      | .ok => .ok
      | .fail => .fail
      | .cont b => ihR (.cont b))
    t

def checkFastRPackedRange (nR bLo bCnt : Nat) (sepRPacked : BST Nat)
    (sepRByA : BST (BST Nat)) : Bool :=
  seqBST pow256BST fun pBST =>
  match runFastRRange (fastRRangeStep nR (capRangeEnd nR bLo bCnt) pBST sepRPacked sepRByA)
      bLoop13 (.cont bLo) with
  | .ok => true
  | _ => false

def checkFastRPackedBatch (nR : Nat) (sepRPacked : BST Nat)
    (sepRByA : BST (BST Nat)) (cs : List (Nat × Nat)) : Bool :=
  @List.rec (Nat × Nat) (fun _ => Bool)
    true
    (fun c _ ih =>
      bcond (checkFastRPackedRange nR c.1 c.2 sepRPacked sepRByA) ih false)
    cs

/-- Self-contained zero-Mathlib verifier for a tile shard carrying its own shard-local `locSepR`
(restricted to the `(bu, bv)` states appearing in the shard's tiles). -/
def checkLocalProductTileShard (nR nG : Nat) (sepLByA sepRByA : BST (BST Nat))
    (locSepR rowsPacked : BST Nat) (sepGByA : BST (BST Nat))
    (specs : List TileSpec) : Bool :=
  bcond (checkFastRPackedRange nR 0 nR locSepR sepRByA)
    (checkProductTileBatch sepLByA locSepR rowsPacked sepGByA nG specs)
    false

/-- Self-contained batch verifier for sharded `checkDirectProductRange` certificates. -/
def checkDirectProductBatch (nG : Nat) (sepLByA sepRByA : BST (BST Nat))
    (rowsPacked sepUpperPacked : BST Nat) (cs : List (Nat × Nat)) : Bool :=
  @List.rec (Nat × Nat) (fun _ => Bool)
    true
    (fun c _ ih =>
      bcond (checkDirectProductRange nG c.1 c.2 sepLByA sepRByA rowsPacked sepUpperPacked)
        ih false)
    cs

end

end TruthMines.ShannonCapacitySevenCycle
