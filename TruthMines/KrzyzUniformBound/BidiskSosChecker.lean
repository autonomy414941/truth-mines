/-!
# Mathlib-Free Integer Kernel Checker for Eighth-Coefficient Bidisk Harmonic SOS Certificates

Pure structural-recursive integer arithmetic verifier for 2D trigonometric sum-of-squares
majorants and second-derivative interpolation bounds for the eighth Taylor coefficient (`n = 8`)
in Krzyż's conjecture. Kept completely free of Mathlib imports so kernel `decide` checking of the
certificate tables runs with minimal memory and startup overhead.
-/

set_option autoImplicit false

namespace TruthMines.KrzyzUniformBound

/-- Denominator `Q = 400` of the rational logarithmic-mass grid `t = u / 400`. -/
def massGridDenom : Nat := 400

/-- Common integer scaling factor `W = 315 * 400^8` clearing all denominators of `p_k(u / 400)`
and `d_{k, 2}(u / 400)` for `0 ≤ k ≤ 8`. -/
def laguerreScaleW : Int := 206438400000000000000000

/-- Factorial-power scale `100000 * 28! * 400^28` for node upper bounds `bNum / 100000`. -/
def nodeBoundScale : Int := 219695205629267506257690397727899716157440000000000000000000000000000000000000000000000000000000000000000000

/-- Squared factorial-power scale `1000^2 * (28!)^2 * 400^56` for `B_2` derivative bounds. -/
def derivBoundScaleSq : Int := 4826598337648613297022174394249734858447256924056348748471405298944171859886735360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-- Exact integer evaluation of `315 * 400^8 * p_k(u / 400)` (`0 ≤ k ≤ 8`). -/
def laguerreIntP (k : Nat) (u : Int) : Int :=
  match k with
  | 0 => 206438400000000000000000
  | 1 => (-1032192000000000000000) * u
  | 2 => ((2580480000000000000) * u - 1032192000000000000000) * u
  | 3 => (((-4300800000000000) * u + 5160960000000000000) * u - 1032192000000000000000) * u
  | 4 => ((((5376000000000) * u - 12902400000000000) * u + 7741440000000000000) * u - 1032192000000000000000) * u
  | 5 => (((((-5376000000) * u + 21504000000000) * u - 25804800000000000) * u + 10321920000000000000) * u - 1032192000000000000000) * u
  | 6 => ((((((4480000) * u - 26880000000) * u + 53760000000000) * u - 43008000000000000) * u + 12902400000000000000) * u - 1032192000000000000000) * u
  | 7 => (((((((-3200) * u + 26880000) * u - 80640000000) * u + 107520000000000) * u - 64512000000000000) * u + 15482880000000000000) * u - 1032192000000000000000) * u
  | 8 => ((((((((2) * u - 22400) * u + 94080000) * u - 188160000000) * u + 188160000000000) * u - 90316800000000000) * u + 18063360000000000000) * u - 1032192000000000000000) * u
  | _ => 0

/-- Exact integer evaluation of `315 * 400^8 * d_{k, 2}(u / 400)` (`0 ≤ k ≤ 8`). -/
def laguerreIntD2 (k : Nat) (u : Int) : Int :=
  match k with
  | 0 => 206438400000000000000000
  | 1 => (-1032192000000000000000) * u + 825753600000000000000000
  | 2 => ((2580480000000000000) * u - 5160960000000000000000) * u + 1651507200000000000000000
  | 3 => (((-4300800000000000) * u + 15482880000000000000) * u - 13418496000000000000000) * u + 2477260800000000000000000
  | 4 => ((((5376000000000) * u - 30105600000000000) * u + 49029120000000000000) * u - 25804800000000000000000) * u + 3303014400000000000000000
  | 5 => (((((-5376000000) * u + 43008000000000) * u - 111820800000000000) * u + 113541120000000000000) * u - 42319872000000000000000) * u + 4128768000000000000000000
  | 6 => ((((((4480000) * u - 48384000000) * u + 182784000000000) * u - 301056000000000000) * u + 219340800000000000000) * u - 62963712000000000000000) * u + 4954521600000000000000000
  | 7 => (((((((-3200) * u + 44800000) * u - 231168000000) * u + 559104000000000) * u - 666624000000000000) * u + 376750080000000000000) * u - 87736320000000000000000) * u + 5780275200000000000000000
  | 8 => ((((((((2) * u - 35200) * u + 237440000) * u - 790272000000) * u + 1392384000000000) * u - 1294540800000000000) * u + 596090880000000000000) * u - 116637696000000000000000) * u + 6606028800000000000000000
  | _ => 0

/-- Sum of squares `∑_{k=0}^8 (laguerreIntP k u)^2`. -/
def sumLaguerreIntPSq (u : Int) : Int :=
  let rec loop : Nat → Int → Int
    | 0, acc => acc + (laguerreIntP 0 u) * (laguerreIntP 0 u)
    | k + 1, acc => loop k (acc + (laguerreIntP (k + 1) u) * (laguerreIntP (k + 1) u))
  loop 8 0

/-- Sum of squares `∑_{k=0}^8 (laguerreIntD2 k u)^2`. -/
def sumLaguerreIntD2Sq (u : Int) : Int :=
  let rec loop : Nat → Int → Int
    | 0, acc => acc + (laguerreIntD2 0 u) * (laguerreIntD2 0 u)
    | k + 1, acc => loop k (acc + (laguerreIntD2 (k + 1) u) * (laguerreIntD2 (k + 1) u))
  loop 8 0

/-- Exact integer evaluation of `28! * 400^28 * ∑_{j=0}^{28} (u / 400)^j / j!`. -/
def exp28Int (u : Int) : Int :=
  ((((((((((((((((((((((((((((1) * u + 11200) * u + 120960000) * u + 1257984000000) * u + 12579840000000000) * u + 120766464000000000000) * u + 1111051468800000000000000) * u + 9777252925440000000000000000) * u + 82128924573696000000000000000000) * u + 657031396589568000000000000000000000) * u + 4993438614080716800000000000000000000000) * u + 35952758021381160960000000000000000000000000) * u + 244478754545391894528000000000000000000000000000) * u + 1564664029090508124979200000000000000000000000000000) * u + 9387984174543048749875200000000000000000000000000000000) * u + 52572711377441072999301120000000000000000000000000000000000) * u + 273378099162693579596365824000000000000000000000000000000000000) * u + 1312214875980929182062555955200000000000000000000000000000000000000) * u + 5773745454316088401075246202880000000000000000000000000000000000000000) * u + 23094981817264353604300984811520000000000000000000000000000000000000000000) * u + 83141934542151672975483545321472000000000000000000000000000000000000000000000) * u + 266054190534885353521547345028710400000000000000000000000000000000000000000000000) * u + 744951733497678989860332566080389120000000000000000000000000000000000000000000000000) * u + 1787884160394429575664798158592933888000000000000000000000000000000000000000000000000000) * u + 3575768320788859151329596317185867776000000000000000000000000000000000000000000000000000000) * u + 5721229313262174642127354107497388441600000000000000000000000000000000000000000000000000000000) * u + 6865475175914609570552824928996866129920000000000000000000000000000000000000000000000000000000000) * u + 5492380140731687656442259943197492903936000000000000000000000000000000000000000000000000000000000000) * u + 2196952056292675062576903977278997161574400000000000000000000000000000000000000000000000000000000000000

/-- Bias `B = 2^19 = 524288` shifting signed SOS entries `[-524288, 524287]` into `[0, 1048575]`. -/
def entryBias : Nat := 524288

/-- Kronecker base `M = 2^44 = 17592186044416` (`16 * (2^20 - 1)^2 < 2^44`, preventing carry). -/
def kroneckerBase : Nat := 17592186044416

/-- Precomputed Kronecker representation `(fwd, rev, sumU)` of a biased vector `u_0, ..., u_{R-1}`:
* `fwd = ∑_{r=0}^{R-1} u_r * M^r`
* `rev = ∑_{r=0}^{R-1} u_r * M^{R - 1 - r}`
* `sumU = ∑_{r=0}^{R-1} u_r`. -/
structure PackedVec where
  fwd : Nat
  rev : Nat
  sumU : Nat

/-- Forces a `Nat` to a concrete kernel GMP literal once via `Nat.casesOn`. -/
def withStrictNat {α : Type} (n : Nat) (k : Nat → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k (Nat.succ m)

/-- Forces all three `Nat` fields of a `PackedVec` once before passing to `k`. -/
def withStrictPackedVec {α : Type} (v : PackedVec) (k : PackedVec → α) : α :=
  withStrictNat v.fwd fun f =>
    withStrictNat v.rev fun r =>
      withStrictNat v.sumU fun s =>
        k { fwd := f, rev := r, sumU := s }

/-- Packs a list of biased `Nat` entries `[u_0, ..., u_{R-1}]` into `(fwd, rev, sumU)`. -/
def packBiasedVec (us : List Nat) : PackedVec :=
  let rec buildFwd : List Nat → Nat
    | [] => 0
    | u :: rest => u + kroneckerBase * buildFwd rest
  let rec buildRevSum : List Nat → Nat → Nat → Nat × Nat
    | [], revAcc, sumAcc => (revAcc, sumAcc)
    | u :: rest, revAcc, sumAcc => buildRevSum rest (revAcc * kroneckerBase + u) (sumAcc + u)
  let (revVal, sumVal) := buildRevSum us 0 0
  { fwd := buildFwd us, rev := revVal, sumU := sumVal }

/-- Forces a row of `PackedVec`s to concrete GMP literals once. -/
def withStrictPackedRow {α : Type} : List PackedVec → (List PackedVec → α) → α
  | [], k => k []
  | v :: vs, k =>
      withStrictPackedVec v fun v' =>
        withStrictPackedRow vs fun vs' =>
          k (v' :: vs')

/-- Forces a 2D grid of `PackedVec`s to concrete GMP literals once. -/
def withStrictPackedGrid {α : Type} : List (List PackedVec) → (List (List PackedVec) → α) → α
  | [], k => k []
  | r :: rs, k =>
      withStrictPackedRow r fun r' =>
        withStrictPackedGrid rs fun rs' =>
          k (r' :: rs')

/-- Unsigned dot-product and linear-sum accumulator `(dotAcc, sumAcc, pairCount)` across two aligned
rows of `PackedVec`s, using **one single `Nat.mul` per vector pair** via Kronecker substitution! -/
def zipPackedRowDot (shiftPow : Nat) : List PackedVec → List PackedVec → Nat × Nat × Nat
  | v1 :: r1, v2 :: r2 =>
      let (dRest, sRest, cRest) := zipPackedRowDot shiftPow r1 r2
      let dot12 : Nat := ((v1.fwd * v2.rev) / shiftPow) % kroneckerBase
      (dot12 + dRest, v1.sumU + v2.sumU + sRest, cRest + 1)
  | _, _ => (0, 0, 0)

/-- Signed inner-product sum across two aligned rows of `PackedVec`s:
`∑ (u_r - B)(v_r - B) = ∑ u_r v_r + pairCount * rank * B^2 - B * ∑ (u_r + v_r)`. -/
def signedRowPairCorr (rank shiftPow : Nat) (r1 r2 : List PackedVec) : Int :=
  let (dotU, sumUV, pairs) := zipPackedRowDot shiftPow r1 r2
  Int.ofNat (dotU + pairs * rank * entryBias * entryBias) - Int.ofNat (entryBias * sumUV)

/-- Off-diagonal correlation `2 * ∑_{m1} ∑_{b2} ⟨grid[m1][b2 + db], grid[m1 + dm][b2]⟩`. -/
def sumPackedRowsAtShift (rank shiftPow db : Nat) :
    List (List PackedVec) → List (List PackedVec) → Int
  | row1 :: rs1, row2 :: rs2 =>
      2 * signedRowPairCorr rank shiftPow (row1.drop db) row2 +
        sumPackedRowsAtShift rank shiftPow db rs1 rs2
  | _, _ => 0

/-- Absolute value of an integer. -/
def intAbs (x : Int) : Int :=
  if x < 0 then -x else x

/-- Sum of `|(scale^2) * P_k(u) + W * off(1, k)|` over `k = 1..8`. -/
def targetResidualPackedSum (rank shiftPow : Nat) (u scaleSq : Int)
    (rs1 rs2 : List (List PackedVec)) : Nat → Int
  | 0 => 0
  | k + 1 =>
      let off := sumPackedRowsAtShift rank shiftPow (k + 1) rs1 rs2
      let res := scaleSq * laguerreIntP (k + 1) u + laguerreScaleW * off
      intAbs res + targetResidualPackedSum rank shiftPow u scaleSq rs1 rs2 k

/-- Sum of `|W * off(dm, db)|` over `db = 1..maxDb` for `dm ≥ 2`. -/
def higherForbiddenPackedDbSum (rank shiftPow : Nat)
    (rs1 rs2 : List (List PackedVec)) : Nat → Int
  | 0 => 0
  | db + 1 =>
      let off := sumPackedRowsAtShift rank shiftPow (db + 1) rs1 rs2
      intAbs (laguerreScaleW * off) + higherForbiddenPackedDbSum rank shiftPow rs1 rs2 db

/-- Sum over non-target forbidden row shifts `dm = 2..mMax`. -/
def higherForbiddenPackedDmSum (rank shiftPow bMax : Nat)
    (pgrid : List (List PackedVec)) : Nat → Int
  | 0 => 0
  | 1 => 0
  | dm + 1 =>
      let maxDb := Nat.min bMax (8 * (dm + 1))
      higherForbiddenPackedDbSum rank shiftPow pgrid (pgrid.drop (dm + 1)) maxDb +
        higherForbiddenPackedDmSum rank shiftPow bMax pgrid dm

/-- Diagonal squared-norm sum across `pgrid` (`dm = 0, db = 0`). -/
def diagPackedGridSum (rank shiftPow : Nat) : List (List PackedVec) → Int
  | [] => 0
  | row :: rs => signedRowPairCorr rank shiftPow row row + diagPackedGridSum rank shiftPow rs

/-- A rational-node certificate at `t = u / 400` with `(mMax + 1) × (bMax + 1) × rank` biased-`Nat`
(`u_r = A_{m, b, r} + 524288 ∈ [0, 1048575]`) SOS factor. -/
structure BidiskNodeCert where
  u : Nat
  mMax : Nat
  bMax : Nat
  rank : Nat
  scale : Nat
  bNum : Nat
  m2Num : Nat
  ugrid : List (List (List Nat))

/-- Shape and range check verifying `1 ≤ mMax`, `8 ≤ bMax`, `1 ≤ rank ≤ 16`, `1 ≤ scale`,
`ugrid.length = mMax + 1`, every row has length `bMax + 1`, every vector has length `rank`,
and every biased entry satisfies `u < 1048576` (`2^20`). -/
def checkBiasedGridShape (c : BidiskNodeCert) : Bool :=
  decide (1 ≤ c.mMax) &&
  decide (8 ≤ c.bMax) &&
  decide (1 ≤ c.rank) &&
  decide (c.rank ≤ 16) &&
  decide (1 ≤ c.scale) &&
  decide (c.ugrid.length = c.mMax + 1) &&
  c.ugrid.all (fun row =>
    decide (row.length = c.bMax + 1) &&
    row.all (fun v =>
      decide (v.length = c.rank) &&
      v.all (fun x => decide (x < 1048576))))

/-- Evaluates `checkBidiskNode` on an already-packed `pgrid : List (List PackedVec)`. -/
def checkPackedBidiskMajorant (c : BidiskNodeCert) (shiftPow : Nat)
    (pgrid : List (List PackedVec)) : Bool :=
  let uInt : Int := Int.ofNat c.u
  let sInt : Int := Int.ofNat c.scale
  let sSq : Int := sInt * sInt
  let e28 : Int := exp28Int uInt
  let diagPart : Int := laguerreScaleW * diagPackedGridSum c.rank shiftPow pgrid
  let targetPart : Int :=
    targetResidualPackedSum c.rank shiftPow uInt sSq pgrid (pgrid.drop 1) 8
  let higherPart : Int :=
    higherForbiddenPackedDmSum c.rank shiftPow c.bMax pgrid c.mMax
  let uMaj : Int := diagPart + targetPart + higherPart
  let okB : Bool :=
    decide (nodeBoundScale * uMaj ≤ Int.ofNat c.bNum * laguerreScaleW * sSq * e28)
  let lhsD2 : Int := derivBoundScaleSq * sumLaguerreIntD2Sq uInt
  let rhsRoot : Int := Int.ofNat c.m2Num * laguerreScaleW * e28
  let okM2 : Bool := decide (lhsD2 ≤ rhsRoot * rhsRoot)
  okB && okM2

/-- Full node check using 1D Kronecker `Nat.mul` arithmetic on strictly forced `PackedVec`s. -/
def checkBidiskNode (c : BidiskNodeCert) : Bool :=
  if !checkBiasedGridShape c then false
  else
    let rawPacked : List (List PackedVec) := c.ugrid.map (fun row => row.map packBiasedVec)
    withStrictNat (Nat.pow kroneckerBase (c.rank - 1)) fun shiftPow =>
      withStrictPackedGrid rawPacked (checkPackedBidiskMajorant c shiftPow)

/-- Summary tuple `(u, bNum, m2Num)` extracted from a verified `BidiskNodeCert`. -/
def BidiskNodeCert.summary (c : BidiskNodeCert) : Nat × Nat × Nat :=
  (c.u, c.bNum, c.m2Num)

/-- Checks every consecutive interval `[u_i / 400, u_{i+1} / 400]` in a summary chain against
strict upper bound `targetB / 100000`. -/
def checkIntervalChain (targetB : Nat) : List (Nat × Nat × Nat) → Bool
  | [] => true
  | [_] => true
  | (u1, b1, m1) :: (u2, b2, m2) :: rest =>
      let du : Nat := u2 - u1
      let bMax12 : Nat := Nat.max b1 b2
      let lhs : Nat := 8 * 160000 * bMax12 + 100 * m1 * du * du
      let rhs : Nat := 8 * 160000 * targetB
      decide (u1 < u2) && decide (lhs < rhs) &&
        checkIntervalChain targetB ((u2, b2, m2) :: rest)

/-- Verifies `B_0(2820 / 400) = B_0(141 / 20) < 73500 / 100000 = 147 / 200` via `E_28(141 / 20)`. -/
def checkTailB0At2820 : Bool :=
  let uInt : Int := 2820
  let e28 : Int := exp28Int uInt
  let rhsRoot : Int := 73500 * laguerreScaleW * e28
  decide ((10000 : Int) * derivBoundScaleSq * sumLaguerreIntPSq uInt < rhsRoot * rhsRoot)

/-- Binary-tree unpacking of one vector of `count` biased 20-bit `Nat`s (`count ≤ 32`). -/
def unpackBiasedVecBin : Nat → Nat → Nat → List Nat
  | _, 0, _ => []
  | _, 1, n => [n % 1048576]
  | 0, _, n => [n % 1048576]
  | d + 1, count, n =>
      let half : Nat := count / 2
      let split : Nat := Nat.pow 1048576 half
      unpackBiasedVecBin d half (n % split) ++ unpackBiasedVecBin d (count - half) (n / split)

/-- Binary-tree unpacking of one row of `bCount` biased vectors of length `rank`. -/
def unpackBiasedRowBin (rank : Nat) : Nat → Nat → Nat → List (List Nat)
  | _, 0, _ => []
  | _, 1, n => [unpackBiasedVecBin 5 rank n]
  | 0, _, n => [unpackBiasedVecBin 5 rank n]
  | d + 1, bCount, n =>
      let halfB : Nat := bCount / 2
      let halfEntries : Nat := halfB * rank
      let q : Nat := Nat.pow 1048576 (halfEntries / 2)
      let split : Nat := if halfEntries % 2 = 0 then q * q else q * q * 1048576
      unpackBiasedRowBin rank d halfB (n % split) ++
        unpackBiasedRowBin rank d (bCount - halfB) (n / split)

/-- Unpacks an `(mMax + 1) × (bMax + 1) × rank` biased-`Nat` SOS grid from packed row `Nat`s. -/
def unpackBiasedGridRows (bMax rank : Nat) : List Nat → List (List (List Nat))
  | [] => []
  | r :: rs => unpackBiasedRowBin rank 7 (bMax + 1) r :: unpackBiasedGridRows bMax rank rs

end TruthMines.KrzyzUniformBound
