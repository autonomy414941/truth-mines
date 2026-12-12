import TruthMines.UnitDistanceDensity2D.CongruenceSmallTuplesData
import TruthMines.UnitDistanceDensity2D.CongruenceQuintuplesData
import TruthMines.UnitDistanceDensity2D.CongruenceSextuplesData
import TruthMines.UnitDistanceDensity2D.CongruenceLargeTuplesData

/-!
# Top-Level Pure-Kernel Graph, Slot-Band, and SWAR Zeta Certificate Verification for `X₃₁`

Discharges:
1. Distance table, unit-distance adjacency, permutation bijection, radial weight aggregation,
   top-20 independent-set completeness, bottom-11 sign mask, and `x31RowTrie` slot layout.
2. Exact 80-bit slot-band equivalence across all `10` bands (`37,119` monomials) proving that
   `base + smallTuples + quintuples + sextuples + largeTuples` equals `x31RowTrie`.
3. 80-bit SWAR Subset-Zeta nonnegativity across all `16` row bands (`2,269` top-20 rows covering
   all `118,421` independent sets of `X₃₁`).
-/

set_option autoImplicit false
set_option maxRecDepth 200000

namespace TruthMines.UnitDistanceDensity2D

def permMask31Fast (m : Nat) : Nat :=
  let a0 := if Nat.beq (Nat.land m 0x1) 0 then 0 else 0x4000
  let a1 := if Nat.beq (Nat.land m 0x2) 0 then a0 else Nat.lor a0 0x2
  let a2 := if Nat.beq (Nat.land m 0x4) 0 then a1 else Nat.lor a1 0x200
  let a3 := if Nat.beq (Nat.land m 0x8) 0 then a2 else Nat.lor a2 0x400
  let a4 := if Nat.beq (Nat.land m 0x10) 0 then a3 else Nat.lor a3 0x4
  let a5 := if Nat.beq (Nat.land m 0x20) 0 then a4 else Nat.lor a4 0x10
  let a6 := if Nat.beq (Nat.land m 0x40) 0 then a5 else Nat.lor a5 0x8000
  let a7 := if Nat.beq (Nat.land m 0x80) 0 then a6 else Nat.lor a6 0x800
  let a8 := if Nat.beq (Nat.land m 0x100) 0 then a7 else Nat.lor a7 0x10000000
  let a9 := if Nat.beq (Nat.land m 0x200) 0 then a8 else Nat.lor a8 0x8
  let a10 := if Nat.beq (Nat.land m 0x400) 0 then a9 else Nat.lor a9 0x20
  let a11 := if Nat.beq (Nat.land m 0x800) 0 then a10 else Nat.lor a10 0x1
  let a12 := if Nat.beq (Nat.land m 0x1000) 0 then a11 else Nat.lor a11 0x100000
  let a13 := if Nat.beq (Nat.land m 0x2000) 0 then a12 else Nat.lor a12 0x20000000
  let a14 := if Nat.beq (Nat.land m 0x4000) 0 then a13 else Nat.lor a13 0x200000
  let a15 := if Nat.beq (Nat.land m 0x8000) 0 then a14 else Nat.lor a14 0x400000
  let a16 := if Nat.beq (Nat.land m 0x10000) 0 then a15 else Nat.lor a15 0x40
  let a17 := if Nat.beq (Nat.land m 0x20000) 0 then a16 else Nat.lor a16 0x10000
  let a18 := if Nat.beq (Nat.land m 0x40000) 0 then a17 else Nat.lor a17 0x800000
  let a19 := if Nat.beq (Nat.land m 0x80000) 0 then a18 else Nat.lor a18 0x1000000
  let a20 := if Nat.beq (Nat.land m 0x100000) 0 then a19 else Nat.lor a19 0x20000
  let a21 := if Nat.beq (Nat.land m 0x200000) 0 then a20 else Nat.lor a20 0x80
  let a22 := if Nat.beq (Nat.land m 0x400000) 0 then a21 else Nat.lor a21 0x40000000
  let a23 := if Nat.beq (Nat.land m 0x800000) 0 then a22 else Nat.lor a22 0x100
  let a24 := if Nat.beq (Nat.land m 0x1000000) 0 then a23 else Nat.lor a23 0x1000
  let a25 := if Nat.beq (Nat.land m 0x2000000) 0 then a24 else Nat.lor a24 0x2000000
  let a26 := if Nat.beq (Nat.land m 0x4000000) 0 then a25 else Nat.lor a25 0x2000
  let a27 := if Nat.beq (Nat.land m 0x8000000) 0 then a26 else Nat.lor a26 0x40000
  let a28 := if Nat.beq (Nat.land m 0x10000000) 0 then a27 else Nat.lor a27 0x80000
  let a29 := if Nat.beq (Nat.land m 0x20000000) 0 then a28 else Nat.lor a28 0x4000000
  let a30 := if Nat.beq (Nat.land m 0x40000000) 0 then a29 else Nat.lor a29 0x8000000
  a30

noncomputable def checkTop20SortedDFS (tTrie : NatTrie) :
    Fuel → Nat → Nat → Nat → Nat → Option Nat :=
  Fuel.rec
    (fun _ cur forb idx =>
      if Nat.beq (Nat.land cur forb) 0 && Nat.ble (Nat.add idx 1) 2269 &&
         Nat.beq (lookupTopMask20 tTrie idx) cur then
        some (Nat.add idx 1)
      else none)
    (fun _ ih bitPos cur forb idx0 =>
      let v := Nat.sub bitPos 1
      Option.casesOn (motive := fun _ => Option Nat) (ih v cur forb idx0)
        none
        (fun idx1 =>
          if Nat.testBit forb v then some idx1
          else
            let nbv := Nat.land (listGetDflt 0 x31NbPerm v) 0xfffff
            ih v (Nat.lor cur (Nat.shiftLeft 1 v)) (Nat.lor forb nbv) idx1))

noncomputable def lookupExpChunkRec : List (Nat × Nat) → Nat → Nat
  | chunks, off =>
    List.rec
      (fun _ => 0)
      (fun hd _ ih curOff =>
        Prod.casesOn (motive := fun _ => Nat) hd fun cnt eBlob =>
          if Nat.ble (Nat.add curOff 1) cnt then
            Nat.land (Nat.shiftRight eBlob (Nat.shiftLeft curOff 6)) 0xffffffffffffffff
          else
            ih (Nat.sub curOff cnt))
      chunks off

noncomputable def getExpBand (bi : Nat) : List (Nat × Nat) :=
  if Nat.beq bi 0 then expectedBandAlpha
  else if Nat.beq bi 1 then expectedBandBeta
  else if Nat.beq bi 2 then expectedBandGamma
  else if Nat.beq bi 3 then expectedBandDelta
  else if Nat.beq bi 4 then expectedBandEpsilon
  else if Nat.beq bi 5 then expectedBandZeta
  else if Nat.beq bi 6 then expectedBandEta
  else if Nat.beq bi 7 then expectedBandTheta
  else if Nat.beq bi 8 then expectedBandIota
  else expectedBandKappa

noncomputable def checkRowEntriesFast (mTrie : NatTrie) (tmR : Nat) :
    Fuel → Nat → Nat → Nat → Nat → Option Nat :=
  Fuel.rec
    (fun _ blob _ s => if Nat.beq blob 0 then some s else none)
    (fun _ ih rem blob minBm s =>
      if Nat.beq rem 0 then
        if Nat.beq blob 0 then some s else none
      else
        let bm := Nat.land blob 0x7ff
        let ngBit := Nat.land (Nat.shiftRight blob 11) 1
        let mag := Nat.land (Nat.shiftRight blob 12) 0xffffffffffffffff
        if !(Nat.ble minBm bm) || !(Nat.ble (Nat.add bm 1) 2048) then none
        else if !(Nat.ble 1 mag) || !(Nat.ble mag 0xfffffffffffffff) then none
        else if !(Nat.ble (Nat.add s 1) 37119) then none
        else
          let origM := lookupMask32 mTrie s
          if !(Nat.beq (permMask31Fast origM) (Nat.lor tmR (Nat.shiftLeft bm 20))) then none
          else
            let expWord := lookupExpChunkRec (getExpBand (Nat.shiftRight s 12)) (Nat.land s 0xfff)
            if !(Nat.beq expWord (Nat.lor ngBit (Nat.shiftLeft mag 1))) then none
            else
              strictNat (Nat.sub rem 1) none fun rem1 =>
              strictNat (Nat.shiftRight blob 76) none fun blob1 =>
              strictNat (Nat.add bm 1) none fun minBm1 =>
              strictNat (Nat.add s 1) none fun s1 =>
                ih rem1 blob1 minBm1 s1)

noncomputable def checkRowsLayoutFast (mTrie tTrie : NatTrie) (rTrie : BlobTrie)
    (endR : Nat) : Fuel → Nat → Nat → Option Nat :=
  Fuel.rec
    (fun _ s => some s)
    (fun _ ih r s =>
      if !(Nat.ble (Nat.add r 1) endR) then some s
      else
        let tmR := lookupTopMask20 tTrie r
        BlobTrie.casesOn (motive := fun _ => Option Nat) (blobTrieGet12 rTrie r)
          (fun cnt blob =>
            Option.casesOn (motive := fun _ => Option Nat)
              (checkRowEntriesFast mTrie tmR fuel2048 cnt blob 0 s)
              none
              (fun s' =>
                strictNat (Nat.add r 1) none fun r1 => ih r1 s'))
          (fun _ _ => none))

set_option maxRecDepth 200000 in
theorem x31GeomAndBase_valid :
    (checkPermBijection 30 &&
     qEq4 (listGetDflt ⟨1,1,1,1⟩ x31DistTable 0) ⟨0, 0, 0, 0⟩ &&
     qEq4 (listGetDflt ⟨0,0,0,0⟩ x31DistTable 1) ⟨144, 0, 0, 0⟩ &&
     checkAllDistRows 30 &&
     decide (sumSignedList x31LamList 0 = -18850999249451) &&
     checkUPairsSorted x31UPairs 0 &&
     checkAllRadialWeights 1 x31RadialWeights35 &&
     checkBaseSlotTerms x31SlotMaskTrie &&
     decide (checkTop20SortedDFS x31TopMaskTrie fuel20 20 0 0 0 = some 2269) &&
     checkBotSignMask80 fuel4096 0 BOT_INDEP_SIGN80) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
theorem x31RowLayoutAlpha_valid :
    checkRowsLayoutFast x31SlotMaskTrie x31TopMaskTrie x31RowTrie 99 fuel2048 0 0 = some 4673 := by
  decide +kernel
set_option maxRecDepth 200000 in
theorem x31RowLayoutBeta_valid :
    checkRowsLayoutFast x31SlotMaskTrie x31TopMaskTrie x31RowTrie 226 fuel2048 99 4673 = some 9285 := by
  decide +kernel
set_option maxRecDepth 200000 in
theorem x31RowLayoutGamma_valid :
    checkRowsLayoutFast x31SlotMaskTrie x31TopMaskTrie x31RowTrie 431 fuel2048 226 9285 = some 13921 := by
  decide +kernel
set_option maxRecDepth 200000 in
theorem x31RowLayoutDelta_valid :
    checkRowsLayoutFast x31SlotMaskTrie x31TopMaskTrie x31RowTrie 784 fuel2048 431 13921 = some 18560 := by
  decide +kernel
set_option maxRecDepth 200000 in
theorem x31RowLayoutEpsilon_valid :
    checkRowsLayoutFast x31SlotMaskTrie x31TopMaskTrie x31RowTrie 1149 fuel2048 784 18560 = some 23217 := by
  decide +kernel
set_option maxRecDepth 200000 in
theorem x31RowLayoutZeta_valid :
    checkRowsLayoutFast x31SlotMaskTrie x31TopMaskTrie x31RowTrie 1434 fuel2048 1149 23217 = some 27852 := by
  decide +kernel
set_option maxRecDepth 200000 in
theorem x31RowLayoutEta_valid :
    checkRowsLayoutFast x31SlotMaskTrie x31TopMaskTrie x31RowTrie 1721 fuel2048 1434 27852 = some 32506 := by
  decide +kernel
set_option maxRecDepth 200000 in
theorem x31RowLayoutTheta_valid :
    checkRowsLayoutFast x31SlotMaskTrie x31TopMaskTrie x31RowTrie 2269 fuel2048 1721 32506 = some 37119 := by
  decide +kernel

set_option maxRecDepth 200000 in
theorem x31SlotBandAlpha_valid :
    (let pn0 := accumBaseBandList 0 x31BaseTermBlobs 0 0
     PairNat.casesOn (motive := fun _ => Bool) pn0 fun p0 n0 =>
     PairNat.casesOn (motive := fun _ => Bool) (accumCongBandList 0 smallTuplesAllBlobs p0 n0) fun p1 n1 =>
     PairNat.casesOn (motive := fun _ => Bool) (accumCongBandList 0 quintuplesAllBlobs p1 n1) fun p2 n2 =>
     PairNat.casesOn (motive := fun _ => Bool) (accumCongBandList 0 sextuplesAllBlobs p2 n2) fun p3 n3 =>
     PairNat.casesOn (motive := fun _ => Bool) (accumCongBandList 0 largeTuplesAllBlobs p3 n3) fun p4 n4 =>
       cmpBandExpected expectedBandAlpha p4 n4) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
theorem x31SlotBandBeta_valid :
    (let pn0 := accumBaseBandList 1 x31BaseTermBlobs 0 0
     PairNat.casesOn (motive := fun _ => Bool) pn0 fun p0 n0 =>
     PairNat.casesOn (motive := fun _ => Bool) (accumCongBandList 1 smallTuplesAllBlobs p0 n0) fun p1 n1 =>
     PairNat.casesOn (motive := fun _ => Bool) (accumCongBandList 1 quintuplesAllBlobs p1 n1) fun p2 n2 =>
     PairNat.casesOn (motive := fun _ => Bool) (accumCongBandList 1 sextuplesAllBlobs p2 n2) fun p3 n3 =>
     PairNat.casesOn (motive := fun _ => Bool) (accumCongBandList 1 largeTuplesAllBlobs p3 n3) fun p4 n4 =>
       cmpBandExpected expectedBandBeta p4 n4) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
theorem x31SlotBandGamma_valid :
    (let pn0 := accumBaseBandList 2 x31BaseTermBlobs 0 0
     PairNat.casesOn (motive := fun _ => Bool) pn0 fun p0 n0 =>
     PairNat.casesOn (motive := fun _ => Bool) (accumCongBandList 2 smallTuplesAllBlobs p0 n0) fun p1 n1 =>
     PairNat.casesOn (motive := fun _ => Bool) (accumCongBandList 2 quintuplesAllBlobs p1 n1) fun p2 n2 =>
     PairNat.casesOn (motive := fun _ => Bool) (accumCongBandList 2 sextuplesAllBlobs p2 n2) fun p3 n3 =>
     PairNat.casesOn (motive := fun _ => Bool) (accumCongBandList 2 largeTuplesAllBlobs p3 n3) fun p4 n4 =>
       cmpBandExpected expectedBandGamma p4 n4) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
theorem x31SlotBandDelta_valid :
    (let pn0 := accumBaseBandList 3 x31BaseTermBlobs 0 0
     PairNat.casesOn (motive := fun _ => Bool) pn0 fun p0 n0 =>
     PairNat.casesOn (motive := fun _ => Bool) (accumCongBandList 3 smallTuplesAllBlobs p0 n0) fun p1 n1 =>
     PairNat.casesOn (motive := fun _ => Bool) (accumCongBandList 3 quintuplesAllBlobs p1 n1) fun p2 n2 =>
     PairNat.casesOn (motive := fun _ => Bool) (accumCongBandList 3 sextuplesAllBlobs p2 n2) fun p3 n3 =>
     PairNat.casesOn (motive := fun _ => Bool) (accumCongBandList 3 largeTuplesAllBlobs p3 n3) fun p4 n4 =>
       cmpBandExpected expectedBandDelta p4 n4) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
theorem x31SlotBandEpsilon_valid :
    (let pn0 := accumBaseBandList 4 x31BaseTermBlobs 0 0
     PairNat.casesOn (motive := fun _ => Bool) pn0 fun p0 n0 =>
     PairNat.casesOn (motive := fun _ => Bool) (accumCongBandList 4 smallTuplesAllBlobs p0 n0) fun p1 n1 =>
     PairNat.casesOn (motive := fun _ => Bool) (accumCongBandList 4 quintuplesAllBlobs p1 n1) fun p2 n2 =>
     PairNat.casesOn (motive := fun _ => Bool) (accumCongBandList 4 sextuplesAllBlobs p2 n2) fun p3 n3 =>
     PairNat.casesOn (motive := fun _ => Bool) (accumCongBandList 4 largeTuplesAllBlobs p3 n3) fun p4 n4 =>
       cmpBandExpected expectedBandEpsilon p4 n4) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
theorem x31SlotBandZeta_valid :
    (let pn0 := accumBaseBandList 5 x31BaseTermBlobs 0 0
     PairNat.casesOn (motive := fun _ => Bool) pn0 fun p0 n0 =>
     PairNat.casesOn (motive := fun _ => Bool) (accumCongBandList 5 smallTuplesAllBlobs p0 n0) fun p1 n1 =>
     PairNat.casesOn (motive := fun _ => Bool) (accumCongBandList 5 quintuplesAllBlobs p1 n1) fun p2 n2 =>
     PairNat.casesOn (motive := fun _ => Bool) (accumCongBandList 5 sextuplesAllBlobs p2 n2) fun p3 n3 =>
     PairNat.casesOn (motive := fun _ => Bool) (accumCongBandList 5 largeTuplesAllBlobs p3 n3) fun p4 n4 =>
       cmpBandExpected expectedBandZeta p4 n4) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
theorem x31SlotBandEta_valid :
    (let pn0 := accumBaseBandList 6 x31BaseTermBlobs 0 0
     PairNat.casesOn (motive := fun _ => Bool) pn0 fun p0 n0 =>
     PairNat.casesOn (motive := fun _ => Bool) (accumCongBandList 6 smallTuplesAllBlobs p0 n0) fun p1 n1 =>
     PairNat.casesOn (motive := fun _ => Bool) (accumCongBandList 6 quintuplesAllBlobs p1 n1) fun p2 n2 =>
     PairNat.casesOn (motive := fun _ => Bool) (accumCongBandList 6 sextuplesAllBlobs p2 n2) fun p3 n3 =>
     PairNat.casesOn (motive := fun _ => Bool) (accumCongBandList 6 largeTuplesAllBlobs p3 n3) fun p4 n4 =>
       cmpBandExpected expectedBandEta p4 n4) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
theorem x31SlotBandTheta_valid :
    (let pn0 := accumBaseBandList 7 x31BaseTermBlobs 0 0
     PairNat.casesOn (motive := fun _ => Bool) pn0 fun p0 n0 =>
     PairNat.casesOn (motive := fun _ => Bool) (accumCongBandList 7 smallTuplesAllBlobs p0 n0) fun p1 n1 =>
     PairNat.casesOn (motive := fun _ => Bool) (accumCongBandList 7 quintuplesAllBlobs p1 n1) fun p2 n2 =>
     PairNat.casesOn (motive := fun _ => Bool) (accumCongBandList 7 sextuplesAllBlobs p2 n2) fun p3 n3 =>
     PairNat.casesOn (motive := fun _ => Bool) (accumCongBandList 7 largeTuplesAllBlobs p3 n3) fun p4 n4 =>
       cmpBandExpected expectedBandTheta p4 n4) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
theorem x31SlotBandIota_valid :
    (let pn0 := accumBaseBandList 8 x31BaseTermBlobs 0 0
     PairNat.casesOn (motive := fun _ => Bool) pn0 fun p0 n0 =>
     PairNat.casesOn (motive := fun _ => Bool) (accumCongBandList 8 smallTuplesAllBlobs p0 n0) fun p1 n1 =>
     PairNat.casesOn (motive := fun _ => Bool) (accumCongBandList 8 quintuplesAllBlobs p1 n1) fun p2 n2 =>
     PairNat.casesOn (motive := fun _ => Bool) (accumCongBandList 8 sextuplesAllBlobs p2 n2) fun p3 n3 =>
     PairNat.casesOn (motive := fun _ => Bool) (accumCongBandList 8 largeTuplesAllBlobs p3 n3) fun p4 n4 =>
       cmpBandExpected expectedBandIota p4 n4) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
theorem x31SlotBandKappa_valid :
    (let pn0 := accumBaseBandList 9 x31BaseTermBlobs 0 0
     PairNat.casesOn (motive := fun _ => Bool) pn0 fun p0 n0 =>
     PairNat.casesOn (motive := fun _ => Bool) (accumCongBandList 9 smallTuplesAllBlobs p0 n0) fun p1 n1 =>
     PairNat.casesOn (motive := fun _ => Bool) (accumCongBandList 9 quintuplesAllBlobs p1 n1) fun p2 n2 =>
     PairNat.casesOn (motive := fun _ => Bool) (accumCongBandList 9 sextuplesAllBlobs p2 n2) fun p3 n3 =>
     PairNat.casesOn (motive := fun _ => Bool) (accumCongBandList 9 largeTuplesAllBlobs p3 n3) fun p4 n4 =>
       cmpBandExpected expectedBandKappa p4 n4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
theorem x31IndepBandAlpha_valid :
    checkIndepRowRange x31TopMaskTrie x31RowTrie 0 142 indepRowsAlpha = true := by
  decide +kernel
set_option maxRecDepth 200000 in
theorem x31IndepBandBeta_valid :
    checkIndepRowRange x31TopMaskTrie x31RowTrie 142 284 indepRowsBeta = true := by
  decide +kernel
set_option maxRecDepth 200000 in
theorem x31IndepBandGamma_valid :
    checkIndepRowRange x31TopMaskTrie x31RowTrie 284 426 indepRowsGamma = true := by
  decide +kernel
set_option maxRecDepth 200000 in
theorem x31IndepBandDelta_valid :
    checkIndepRowRange x31TopMaskTrie x31RowTrie 426 568 indepRowsDelta = true := by
  decide +kernel
set_option maxRecDepth 200000 in
theorem x31IndepBandEpsilon_valid :
    checkIndepRowRange x31TopMaskTrie x31RowTrie 568 710 indepRowsEpsilon = true := by
  decide +kernel
set_option maxRecDepth 200000 in
theorem x31IndepBandZeta_valid :
    checkIndepRowRange x31TopMaskTrie x31RowTrie 710 852 indepRowsZeta = true := by
  decide +kernel
set_option maxRecDepth 200000 in
theorem x31IndepBandEta_valid :
    checkIndepRowRange x31TopMaskTrie x31RowTrie 852 994 indepRowsEta = true := by
  decide +kernel
set_option maxRecDepth 200000 in
theorem x31IndepBandTheta_valid :
    checkIndepRowRange x31TopMaskTrie x31RowTrie 994 1136 indepRowsTheta = true := by
  decide +kernel
set_option maxRecDepth 200000 in
theorem x31IndepBandIota_valid :
    checkIndepRowRange x31TopMaskTrie x31RowTrie 1136 1278 indepRowsIota = true := by
  decide +kernel
set_option maxRecDepth 200000 in
theorem x31IndepBandKappa_valid :
    checkIndepRowRange x31TopMaskTrie x31RowTrie 1278 1420 indepRowsKappa = true := by
  decide +kernel
set_option maxRecDepth 200000 in
theorem x31IndepBandLambda_valid :
    checkIndepRowRange x31TopMaskTrie x31RowTrie 1420 1562 indepRowsLambda = true := by
  decide +kernel
set_option maxRecDepth 200000 in
theorem x31IndepBandMu_valid :
    checkIndepRowRange x31TopMaskTrie x31RowTrie 1562 1704 indepRowsMu = true := by
  decide +kernel
set_option maxRecDepth 200000 in
theorem x31IndepBandNu_valid :
    checkIndepRowRange x31TopMaskTrie x31RowTrie 1704 1846 indepRowsNu = true := by
  decide +kernel
set_option maxRecDepth 200000 in
theorem x31IndepBandXi_valid :
    checkIndepRowRange x31TopMaskTrie x31RowTrie 1846 1988 indepRowsXi = true := by
  decide +kernel
set_option maxRecDepth 200000 in
theorem x31IndepBandOmicron_valid :
    checkIndepRowRange x31TopMaskTrie x31RowTrie 1988 2130 indepRowsOmicron = true := by
  decide +kernel
set_option maxRecDepth 200000 in
theorem x31IndepBandPi_valid :
    checkIndepRowRange x31TopMaskTrie x31RowTrie 2130 2269 indepRowsPi = true := by
  decide +kernel

end TruthMines.UnitDistanceDensity2D
