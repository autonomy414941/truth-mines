module

public import TruthMines.Results.ShannonCapacitySevenCycle.FastSymmEvaluator

/-!
# Bitwise GMP Delta-Swap `256 × 256` Block-Transpose Symmetry Verifier

Verifies lower-to-upper symmetry of `256`-bit band-masked separation tables (`FastSymmBlockOK`)
on `256 × 256` band blocks `(bU, bV)` (`bV ≤ bU`) using Lean 4's native GMP bitwise kernel
primitives (`&&&`, `|||`, `^^^`, `<<<`, `>>>`):

1. Packs `256` row masks of width `256` into a single `65536`-bit `Nat` via an `8`-level binary
   shift-and-or tree (`packRows256`).
2. Transposes the `256 × 256` upper-band bit matrix in `8` parallel `65536`-bit delta-swap stages
   (`bwDeltaSwap` with shifts `255 · 2^k`, `k = 0..7`), exchanging row bit `k` and column bit `k`
   across all `65536` entries simultaneously.
3. Checks lower-to-upper implication across all `65536` pairs `(u, v)` in one bitwise mask test
   `(matU &&& matVT) == matU`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

noncomputable section

def packBitsJoin (halfCnt : Nat) (sub : Nat → Nat) (base : Nat) : Nat :=
  forceNat (sub base) fun lo =>
  forceNat (sub (Nat.add base halfCnt)) fun hi =>
  bcond (Nat.beq hi 0) lo (lo ||| (hi <<< halfCnt))

def packBits1 (f : Nat → Bool) (j : Nat) : Nat := bcond (f j) 1 0
def packBits2 (f : Nat → Bool) : Nat → Nat := packBitsJoin 1 (packBits1 f)
def packBits4 (f : Nat → Bool) : Nat → Nat := packBitsJoin 2 (packBits2 f)
def packBits8 (f : Nat → Bool) : Nat → Nat := packBitsJoin 4 (packBits4 f)
def packBits16 (f : Nat → Bool) : Nat → Nat := packBitsJoin 8 (packBits8 f)
def packBits32 (f : Nat → Bool) : Nat → Nat := packBitsJoin 16 (packBits16 f)
def packBits64 (f : Nat → Bool) : Nat → Nat := packBitsJoin 32 (packBits32 f)
def packBits128 (f : Nat → Bool) : Nat → Nat := packBitsJoin 64 (packBits64 f)
def packBits256 (f : Nat → Bool) : Nat → Nat := packBitsJoin 128 (packBits128 f)

def packRowsJoin (halfCnt shiftBits : Nat) (sub : Nat → Nat) (base : Nat) : Nat :=
  forceNat (sub base) fun lo =>
  forceNat (sub (Nat.add base halfCnt)) fun hi =>
  bcond (Nat.beq hi 0) lo (lo ||| (hi <<< shiftBits))

def packRows2 (f : Nat → Nat) : Nat → Nat := packRowsJoin 1 256 f
def packRows4 (f : Nat → Nat) : Nat → Nat := packRowsJoin 2 512 (packRows2 f)
def packRows8 (f : Nat → Nat) : Nat → Nat := packRowsJoin 4 1024 (packRows4 f)
def packRows16 (f : Nat → Nat) : Nat → Nat := packRowsJoin 8 2048 (packRows8 f)
def packRows32 (f : Nat → Nat) : Nat → Nat := packRowsJoin 16 4096 (packRows16 f)
def packRows64 (f : Nat → Nat) : Nat → Nat := packRowsJoin 32 8192 (packRows32 f)
def packRows128 (f : Nat → Nat) : Nat → Nat := packRowsJoin 64 16384 (packRows64 f)
def packRows256 (f : Nat → Nat) : Nat → Nat := packRowsJoin 128 32768 (packRows128 f)

def strictLowerRow (i : Nat) : Nat :=
  ((1 : Nat) <<< (bcond (Nat.ble i 256) i 256)) - 1

def mkStrictLower256 : Nat :=
  packRows256 strictLowerRow 0

def mkDeltaMask256 (k : Nat) : Nat :=
  forceNat (packBits256 (fun j => j.testBit k) 0) fun col =>
  packRows256 (fun i => bcond (i.testBit k) 0 col) 0

@[inline] def bwDeltaSwap (mask shift x : Nat) : Nat :=
  forceNat ((x ^^^ (x >>> shift)) &&& mask) fun t =>
  x ^^^ (t ^^^ (t <<< shift))

def packSepRow (m256 nG band : Nat) (sepByA : BST (BST Nat)) (u : Nat) : Nat :=
  bcond (Nat.ble nG u) 0 (((sepByA.getD .empty u).getD 0 band) &&& m256)

def checkBwSymmBlockAux (m256 sl d0 d1 d2 d3 d4 d5 d6 d7 nG bU bV : Nat)
    (sepByA : BST (BST Nat)) : Bool :=
  bcond (Bool.not (Nat.ble bV bU)) true
    (forceNat (packRows256 (packSepRow m256 nG bV sepByA) (Nat.mul bU 256)) fun rawU =>
     forceNat (bcond (Nat.beq bU bV) (rawU &&& sl) rawU) fun matU =>
     bcond (Nat.beq matU 0) true
       (forceNat (packRows256 (packSepRow m256 nG bU sepByA) (Nat.mul bV 256)) fun matV =>
        forceNat (bwDeltaSwap d0 255 matV) fun x1 =>
        forceNat (bwDeltaSwap d1 510 x1) fun x2 =>
        forceNat (bwDeltaSwap d2 1020 x2) fun x3 =>
        forceNat (bwDeltaSwap d3 2040 x3) fun x4 =>
        forceNat (bwDeltaSwap d4 4080 x4) fun x5 =>
        forceNat (bwDeltaSwap d5 8160 x5) fun x6 =>
        forceNat (bwDeltaSwap d6 16320 x6) fun x7 =>
        forceNat (bwDeltaSwap d7 32640 x7) fun matVT =>
        Nat.beq (matU &&& matVT) matU))

def checkBwSymmBlockBatchLoop (m256 sl d0 d1 d2 d3 d4 d5 d6 d7 nG : Nat)
    (sepByA : BST (BST Nat)) (bs0 : List (Nat × Nat)) : Bool :=
  @List.rec (Nat × Nat) (fun _ => Bool)
    true
    (fun p _ ih =>
      bcond (checkBwSymmBlockAux m256 sl d0 d1 d2 d3 d4 d5 d6 d7 nG p.1 p.2 sepByA) ih false)
    bs0

def checkBwSymmBlockBatch (nG : Nat) (sepByA : BST (BST Nat))
    (blocks : List (Nat × Nat)) : Bool :=
  forceNat (((1 : Nat) <<< 256) - 1) fun m256 =>
  forceNat mkStrictLower256 fun sl =>
  forceNat (mkDeltaMask256 0) fun d0 =>
  forceNat (mkDeltaMask256 1) fun d1 =>
  forceNat (mkDeltaMask256 2) fun d2 =>
  forceNat (mkDeltaMask256 3) fun d3 =>
  forceNat (mkDeltaMask256 4) fun d4 =>
  forceNat (mkDeltaMask256 5) fun d5 =>
  forceNat (mkDeltaMask256 6) fun d6 =>
  forceNat (mkDeltaMask256 7) fun d7 =>
  checkBwSymmBlockBatchLoop m256 sl d0 d1 d2 d3 d4 d5 d6 d7 nG sepByA blocks

end

end TruthMines.ShannonCapacitySevenCycle
