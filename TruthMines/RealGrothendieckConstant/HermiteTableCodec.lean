import TruthMines.RealGrothendieckConstant.SignedKroneckerEngine
import TruthMines.RealGrothendieckConstant.OuterEvenLeftFactorTable
import TruthMines.RealGrothendieckConstant.OuterOddLeftFactorTable
import TruthMines.RealGrothendieckConstant.OuterRightFactorTable
import TruthMines.RealGrothendieckConstant.InnerEvenFundamentalHermiteTable
import TruthMines.RealGrothendieckConstant.InnerEvenLowerCarrierHermiteTable
import TruthMines.RealGrothendieckConstant.InnerEvenCentralCarrierHermiteTable
import TruthMines.RealGrothendieckConstant.InnerEvenUpperCarrierHermiteTable
import TruthMines.RealGrothendieckConstant.InnerEvenEvanescentHermiteTable
import TruthMines.RealGrothendieckConstant.InnerOddFundamentalHermiteTable
import TruthMines.RealGrothendieckConstant.InnerOddLowerCarrierHermiteTable
import TruthMines.RealGrothendieckConstant.InnerOddCentralCarrierHermiteTable
import TruthMines.RealGrothendieckConstant.InnerOddUpperCarrierHermiteTable
import TruthMines.RealGrothendieckConstant.InnerOddEvanescentHermiteTable

/-!
# Codec and Unified Accessors for Quantized Hermite–Fourier Factor Tables

Zero-Mathlib pure-kernel routines for unpacking `36`-bit biased (`+ 2^35`) packed integer
rows directly into `(Bool × Nat)` lists or depth-9 `SignedQuadTree`s, plus parallel SWAR
`ℓ¹` norm accumulators used by the outer and inner pure-kernel checkers.
-/

namespace TruthMines.RealGrothendieckConstant

/-- Decode a single `36`-bit biased (`+ 2^35`) slot `v ∈ [0, 2^36)` into `(neg, mag)`. -/
def decodeSlot36 (v : Nat) : Bool × Nat :=
  let bias := 1 <<< 35
  if v < bias then (true, bias - v)
  else (false, v - bias)

/-- Zero-Mathlib strictness combinator for `Nat`: forces `x` to WHNF in the kernel
before evaluating `f`, preventing call-by-name AST duplication across loop iterations. -/
def withStrictNat {α : Type} (x : Nat) (f : Nat → α) : α :=
  Nat.casesOn x (f 0) (fun n => f (n + 1))

@[simp] theorem withStrictNat_eq {α : Type} (x : Nat) (f : Nat → α) :
    withStrictNat x f = f x := by
  cases x <;> rfl

/-- Zero-Mathlib strictness combinator for `Bool`: forces `b` to WHNF in the kernel
before evaluating `f`. -/
def withStrictBool {α : Type} (b : Bool) (f : Bool → α) : α :=
  Bool.casesOn b (f false) (f true)

@[simp] theorem withStrictBool_eq {α : Type} (b : Bool) (f : Bool → α) :
    withStrictBool b f = f b := by
  cases b <;> rfl

/-- Linear unpacker for short (`≤ 104`-entry) `36`-bit biased rows/columns. -/
def unpackRow36Aux (mask36 : Nat) : Nat → Nat → List (Bool × Nat)
  | 0, _ => []
  | k + 1, u =>
      decodeSlot36 (u &&& mask36) :: unpackRow36Aux mask36 k (u >>> 36)

/-- Unpack `count` signed entries from a `36`-bit biased packed natural number. -/
def unpackRow36 (count packed : Nat) : List (Bool × Nat) :=
  unpackRow36Aux ((1 <<< 36) - 1) count packed

/-- Precomputed bit-slice specification for direct `O(L log L)` construction of a
`SignedQuadTree` from a `36`-bit biased row integer without intermediate list allocation. -/
inductive Pack36TreeSpec where
  | leaf (mask36 zeroQuad144 : Nat)
  | branch (halfSlots halfBits36 maskLo36 halfShiftW : Nat) (child : Pack36TreeSpec)

/-- Build a depth-`d` `Pack36TreeSpec` for target Hadamard limb width `w`. -/
def mkPack36TreeSpec (w : Nat) : Nat → Pack36TreeSpec
  | 0 =>
      let m36 := (1 <<< 36) - 1
      let b36 := 1 <<< 35
      let z4 := b36 ||| (b36 <<< 36) ||| (b36 <<< 72) ||| (b36 <<< 108)
      .leaf m36 z4
  | d + 1 =>
      let child := mkPack36TreeSpec w d
      let halfSlots := 4 * (1 <<< d)
      let halfBits36 := halfSlots * 36
      let maskLo36 := (1 <<< halfBits36) - 1
      let halfShiftW := halfSlots * w
      .branch halfSlots halfBits36 maskLo36 halfShiftW child

/-- Build a `SignedQuadTree` directly from a `36`-bit biased packed row of `totalSlots`
active entries (where `totalSlots` is a multiple of `4`, e.g., `1472 = 368 * 4`). -/
def buildQuadTreeFromPacked36 (totalSlots : Nat) :
    Pack36TreeSpec → Nat → Nat → SignedQuadTree
  | .leaf m36 z4, startSlot, u =>
      if startSlot >= totalSlots then .zero
      else if u == z4 then .zero
      else
        let (s0, a0) := decodeSlot36 (u &&& m36)
        let u1 := u >>> 36
        let (s1, a1) := decodeSlot36 (u1 &&& m36)
        let u2 := u1 >>> 36
        let (s2, a2) := decodeSlot36 (u2 &&& m36)
        let (s3, a3) := decodeSlot36 ((u2 >>> 36) &&& m36)
        if a0 == 0 && a1 == 0 && a2 == 0 && a3 == 0 then .zero
        else .quad s0 a0 s1 a1 s2 a2 s3 a3
  | .branch halfSlots halfBits36 maskLo36 halfShiftW child, startSlot, u =>
      if startSlot >= totalSlots then .zero
      else
        let lo := buildQuadTreeFromPacked36 totalSlots child startSlot (u &&& maskLo36)
        let hi := buildQuadTreeFromPacked36 totalSlots child (startSlot + halfSlots)
          (u >>> halfBits36)
        if isZeroQuadTree lo && isZeroQuadTree hi then .zero
        else .node halfShiftW lo hi

/-- Compute `∑ (a_i)^2` over `count` `36`-bit biased slots via divide-and-conquer. -/
def sumSqPacked36Aux (m36 : Nat) : Nat → Nat → Nat → Nat
  | 0, count, u =>
      if count == 0 then 0
      else
        let (_, a) := decodeSlot36 (u &&& m36)
        a * a
  | d + 1, count, u =>
      if count == 0 then 0
      else
        let half := 1 <<< d
        if count <= half then
          sumSqPacked36Aux m36 d count u
        else
          let halfBits := half * 36
          let lo := u &&& ((1 <<< halfBits) - 1)
          let hi := u >>> halfBits
          sumSqPacked36Aux m36 d half lo + sumSqPacked36Aux m36 d (count - half) hi

/-- Exact sum of squares `∑_{i=0}^{count-1} x_i^2` of a `36`-bit biased row (`count ≤ 2048`). -/
def sumSqPacked36 (count packed : Nat) : Nat :=
  sumSqPacked36Aux ((1 <<< 36) - 1) 11 count packed

/-- Overflow-free parallel SWAR `ℓ¹` norm specification for `count` biased limbs of width `w`
with bias `2^biasBit` (`biasBit < w`) and `depth` folding steps (`2^depth ≥ count`, `depth < w`). -/
structure SwarSumSpec where
  biasBit  : Nat
  oneK     : Nat
  mLow     : Nat
  lowMaskK : Nat
  capMaskK : Nat
  folds    : List (Nat × Nat)

/-- Construct a `SwarSumSpec` for `count` limbs of width `w`, `biasBit`, and `depth` folds. -/
def mkSwarSumSpec (count w biasBit depth : Nat) : SwarSumSpec :=
  let mLow := (1 <<< (biasBit + 1)) - 1
  let capLimb := (1 <<< (w - depth)) - 1
  let rec buildFolds : Nat → List (Nat × Nat) → List (Nat × Nat)
    | 0, acc => acc
    | d + 1, acc =>
        let sh := (1 <<< d) * w
        buildFolds d (((1 <<< sh) - 1, sh) :: acc)
  { biasBit  := biasBit
    oneK     := repLimbMask count w 1
    mLow     := mLow
    lowMaskK := repLimbMask count w mLow
    capMaskK := repLimbMask count w capLimb
    folds    := (buildFolds depth []).reverse }

/-- Limbwise absolute difference `∑_{i=0}^{count-1} |u_i - 2^biasBit| * (2^w)^i` computed without XOR. -/
def swarAbsPacked (spec : SwarSumSpec) (u : Nat) : Nat :=
  let signBits := (u >>> spec.biasBit) &&& spec.oneK
  let negBits := spec.oneK - signBits
  let posMask := signBits * spec.mLow
  let negMask := negBits * spec.mLow
  let dPos := (u &&& posMask) - (signBits <<< spec.biasBit)
  let dNeg := (negBits <<< spec.biasBit) - (u &&& negMask)
  dPos + dNeg

/-- Overflow guard verifying `u < (2^w)^count`, `∀ i < count, u_i < 2^(biasBit + 1)`, and
`∀ i < count, |u_i - 2^biasBit| < 2^(w - depth)`, preventing any cross-limb carry during folding
(in particular returning `false` on `mkSwarSumSpec 4 4 3 2` with `u = 0`). -/
def swarGuardOk (spec : SwarSumSpec) (u : Nat) : Bool :=
  let absP := swarAbsPacked spec u
  ((u &&& spec.lowMaskK) == u) && ((absP &&& spec.capMaskK) == absP)

/-- Fold non-negative `w`-bit limbs downward across `(mask, shift)` pairs. -/
def swarFoldDown : List (Nat × Nat) → Nat → Nat
  | [], s => s
  | (fmask, fshift) :: rest, s =>
      swarFoldDown rest ((s &&& fmask) + (s >>> fshift))

/-- Parallel SWAR exact sum `∑_{i=0}^{count-1} |u_i - 2^biasBit|` under `swarGuardOk spec u = true`. -/
def swarSumAbs (spec : SwarSumSpec) (u : Nat) : Nat :=
  swarFoldDown spec.folds (swarAbsPacked spec u)

/-- Guarded `ℓ¹` sum returning `(swarGuardOk spec u, swarSumAbs spec u)`. -/
def swarSumAbsChecked (spec : SwarSumSpec) (u : Nat) : Bool × Nat :=
  (swarGuardOk spec u, swarSumAbs spec u)

/-- All `633` inner even Hermite rows `n = 0 .. 632` (`1472` `36`-bit biased slots per row). -/
def allInnerEvenRows36 : List Nat :=
  hevFundamentalRows36 ++ hevLowerCarrierRows36 ++ hevCentralCarrierRows36 ++
    hevUpperCarrierRows36 ++ hevEvanescentRows36

/-- All `633` inner odd Hermite rows `n = 0 .. 632` (`1472` `36`-bit biased slots per row). -/
def allInnerOddRows36 : List Nat :=
  hodFundamentalRows36 ++ hodLowerCarrierRows36 ++ hodCentralCarrierRows36 ++
    hodUpperCarrierRows36 ++ hodEvanescentRows36

end TruthMines.RealGrothendieckConstant
