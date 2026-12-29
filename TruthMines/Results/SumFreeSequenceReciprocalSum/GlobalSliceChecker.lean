module

public import TruthMines.Results.SumFreeSequenceReciprocalSum.CertificateChecker

/-!
# Compositional Prefix-Slice Verifiers for Sharded Branch-and-Bound Trees

Mathlib-free helpers enabling a large packed branch-and-bound prefix tree to be partitioned across
small parallel `ChunkTree` slice modules (`verifyPrefixSlice`), interior branch headers
(`verifyBranchHeader`), and subset-sum gap ranges (`verifyGapRange`).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.SumFreeSequenceReciprocalSum

/-- Verifies `nChildren` active children across `[xLo, xHi)` at prefix state
`(kLen, sumMask, recScaled)` against a pre-built `TmplBTree`. -/
def verifyPrefixSlice (btree : TmplBTree)
    (target kLen sumMask recScaled nChildren xLo xHi : Nat)
    (packedSlice : ChunkTree) : Bool :=
  match verifyPackedChildren (verifyPackedNode btree target treeFuel16)
      kLen sumMask recScaled xHi childFuel256 nChildren xLo (initStream packedSlice) with
  | some _ => true
  | none => false

/-- Verifies a skipped candidate range `[xLo, xHi)` at prefix state `(kLen, sumMask)`. -/
def verifyGapRange (kLen sumMask xLo xHi : Nat) : Bool :=
  Nat.ble xLo xHi &&
  (Nat.beq xLo xHi || (Nat.ble 1 kLen && allRangeInMask sumMask xLo xHi))

/-- Verifies the clique + tail-cutoff header (`x ≥ xCut`) of an interior `BRANCH` node. -/
def verifyBranchHeader (btree : TmplBTree)
    (target kLen sumMask recScaled xStart xCut : Nat)
    (packedHead : ChunkTree) : Bool :=
  if Nat.ble 1 xStart && Nat.blt recScaled target && Nat.ble xStart xCut then
    match decodePackedClique kLen sumMask (initStream packedHead) with
    | none => false
    | some (csz, cspan, s3) =>
      let tailOpt : Option WordStream :=
        if Nat.ble 1 kLen then
          checkPackedLeafWitness btree recScaled kLen csz cspan xCut target s3
        else
          checkPackedLeafWitness btree (recipUpper xCut) 0 2 0 (xCut + 1) target s3
      match tailOpt with
      | some _ => true
      | none => false
  else false

/-- Empty candidate range `[x, x)` is always gap-verified. -/
theorem verifyGapRange_self (kLen sumMask x : Nat) :
    verifyGapRange kLen sumMask x x = true := by
  unfold verifyGapRange
  have hle : Nat.ble x x = true := Nat.ble_self_eq_true x
  have heq : Nat.beq x x = true := Nat.beq_refl x
  rw [hle, heq]
  rfl

end TruthMines.SumFreeSequenceReciprocalSum
