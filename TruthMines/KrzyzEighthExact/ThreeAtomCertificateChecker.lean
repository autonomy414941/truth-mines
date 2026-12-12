/-!
# Mathlib-Free Integer Certificate Checker and `B_2` Interval Table for Three-Atom Support

Pure integer fixed-point (`2^{-30}` / `10^{-9}` / 1D-Kronecker `2^{40}`) certificate checker and
certified `B_2` interval table (160 cells covering `[1 / 8, 4]`) for the three-atom (`N = 3`) mass
domain `[0, 25 / 8]^3`, kept completely free of Mathlib imports for direct `decide +kernel`
verification.
-/

set_option autoImplicit false

namespace TruthMines.KrzyzEighthExact.ThreeAtomCert

def fpScale : Nat := 1073741824
def eloBase : Nat := 1069555701
def ehiBase : Nat := 1069555712
def pDenomEight : Int := 40320 * (128 : Int) ^ 8
def remDenom : Int := Int.ofNat fpScale * pDenomEight
def dkScaleFactor : Int := 40320 * (2 : Int) ^ 58

def mulLo (a b : Nat) : Nat := (a * b) / 1073741824
def mulHi (a b : Nat) : Nat := (a * b + 1073741823) / 1073741824

def powLoAux : Nat → Nat → Nat
  | 0, _ => 1073741824
  | _ + 1, 0 => 1073741824
  | fuel + 1, m + 1 =>
      let h := powLoAux fuel ((m + 1) / 2)
      let sq := mulLo h h
      if (m + 1) % 2 = 0 then sq else mulLo sq eloBase

def powHiAux : Nat → Nat → Nat
  | 0, _ => 1073741824
  | _ + 1, 0 => 1073741824
  | fuel + 1, m + 1 =>
      let h := powHiAux fuel ((m + 1) / 2)
      let sq := mulHi h h
      if (m + 1) % 2 = 0 then sq else mulHi sq ehiBase

def powLo (m : Nat) : Nat := powLoAux 20 m
def powHi (m : Nat) : Nat := powHiAux 20 m

def intAbs (x : Int) : Int := if x < 0 then -x else x
def intMax (a b : Int) : Int := if a ≤ b then b else a
def floorDiv (num den : Int) : Int := Int.fdiv num den
def ceilDiv (num den : Int) : Int := -Int.fdiv (-num) den

def pIntScaled : Nat → Int → Int
  | 0, _ => 1
  | 1, m => -m
  | k + 2, m =>
      (256 * Int.ofNat (k + 1) - m) * pIntScaled (k + 1) m -
        16384 * Int.ofNat k * Int.ofNat (k + 1) * pIntScaled k m

def factNat : Nat → Nat
  | 0 => 1
  | k + 1 => (k + 1) * factNat k

def pIntEight (k : Nat) (m : Int) : Int :=
  Int.ofNat (40320 / factNat k) * (128 : Int) ^ (8 - k) * pIntScaled k m

def sumPrefix : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | k + 1, f => sumPrefix k f + f k

def dIntEight : Nat → Nat → Int → Int
  | 0, k, m => pIntEight k m
  | l + 1, k, m => -dIntEight l k m - 2 * sumPrefix k (fun j => dIntEight l j m)

def sumNine (f : Nat → Int) : Int :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8

structure B2IntervalBound where
  ka : Nat
  kb : Nat
  ubMicro : Nat

structure B2IntervalWitness where
  L : List Int
  M : List Int
  remMicro : Nat
  lipMicro : Nat

def getListInt (xs : List Int) (i : Nat) : Int := xs.getD i 0

def sqDiffRankOne (L M : List Int) (k : Nat) : Int :=
  sumNine fun i => sumNine fun j =>
    if i + j = k then getListInt L i * getListInt L j - getListInt M i * getListInt M j else 0

def checkB2IntervalPair (b : B2IntervalBound) (w : B2IntervalWitness) : Bool :=
  if !(decide (w.L.length = 9 ∧ w.M.length = 9 ∧ 0 < b.ka ∧ b.ka < b.kb ∧ b.kb < 4096)) then false
  else
    let mMid : Nat := b.ka + b.kb
    let elo : Int := Int.ofNat (powLo mMid)
    let ehi : Int := Int.ofNat (powHi mMid)
    let eInt : Int := sumNine fun i => (getListInt w.L i * getListInt w.L i + getListInt w.M i * getListInt w.M i)
    let remNumSq : Int := sumNine fun k =>
      let d2k := dIntEight 2 k (Int.ofNat mMid)
      let dk := dkScaleFactor * sqDiffRankOne w.L w.M k
      let u1 := elo * d2k - dk
      let u2 := ehi * d2k - dk
      intMax (u1 * u1) (u2 * u2)
    let ehi2a : Int := Int.ofNat (powHi (4 * b.ka))
    let b3NumSq : Int := sumNine fun k => (dIntEight 3 k (2 * Int.ofNat b.ka)) ^ 2
    let lipLhs : Int := 1000000000000 * (Int.ofNat b.kb - Int.ofNat b.ka) ^ 2 * ehi2a * b3NumSq
    let lipRhs : Int := (Int.ofNat w.lipMicro) ^ 2 * 65536 * Int.ofNat fpScale * pDenomEight ^ 2
    decide
      (1000000000000 * remNumSq ≤ (Int.ofNat w.remMicro * remDenom) ^ 2 ∧
       lipLhs ≤ lipRhs ∧
       1000000 * eInt + 268435456 * (Int.ofNat w.remMicro + Int.ofNat w.lipMicro) ≤ Int.ofNat b.ubMicro * 268435456)

def checkB2IntervalList : List B2IntervalBound → List B2IntervalWitness → Bool
  | [], [] => true
  | b :: bs, w :: ws => checkB2IntervalPair b w && checkB2IntervalList bs ws
  | _, _ => false

def checkB2MonotoneChain : List B2IntervalBound → Nat → Nat → Nat → Bool
  | [], curK, targetK, prevUb => decide (curK = targetK ∧ 951100 ≤ prevUb)
  | b :: bs, curK, targetK, prevUb =>
      decide (b.ka = curK ∧ b.ka < b.kb ∧ b.ubMicro ≤ prevUb) &&
        checkB2MonotoneChain bs b.kb targetK b.ubMicro

def withStrictNat {α : Type} (n : Nat) (k : Nat → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k (Nat.succ m)

def revForceIntList : List Int → List Int → List Int
  | [], acc => acc
  | x :: xs, acc =>
      match x with
      | Int.ofNat 0 => revForceIntList xs (Int.ofNat 0 :: acc)
      | Int.ofNat (m + 1) => revForceIntList xs (Int.ofNat (Nat.succ m) :: acc)
      | Int.negSucc 0 => revForceIntList xs (Int.negSucc 0 :: acc)
      | Int.negSucc (m + 1) => revForceIntList xs (Int.negSucc (Nat.succ m) :: acc)

def forceIntList (xs : List Int) : List Int :=
  revForceIntList (revForceIntList xs []) []

def withForcedIntList {α : Type} (xs : List Int) (k : List Int → α) : α :=
  match forceIntList xs with
  | [] => k []
  | y :: ys => k (y :: ys)

def revForceIntMatrix : List (List Int) → List (List Int) → List (List Int)
  | [], acc => acc
  | row :: rows, acc =>
      match forceIntList row with
      | [] => revForceIntMatrix rows ([] :: acc)
      | y :: ys => revForceIntMatrix rows ((y :: ys) :: acc)

def withForcedIntMatrix {α : Type} (mat : List (List Int)) (k : List (List Int) → α) : α :=
  match revForceIntMatrix (revForceIntMatrix mat []) [] with
  | [] => k []
  | r :: rs => k (r :: rs)

def kroneckerBase : Nat := 1099511627776
def entryBias : Nat := 32768

structure PackedRowVec where
  fwd : Nat
  rev : Nat
  sumU : Nat

def revForcePackedRows : List PackedRowVec → List PackedRowVec → List PackedRowVec
  | [], acc => acc
  | v :: vs, acc =>
      withStrictNat v.fwd fun f =>
      withStrictNat v.rev fun r =>
      withStrictNat v.sumU fun s =>
      revForcePackedRows vs (⟨f, r, s⟩ :: acc)

def withForcedPackedRows {α : Type} (vs : List PackedRowVec) (k : List PackedRowVec → α) : α :=
  match revForcePackedRows (revForcePackedRows vs []) [] with
  | [] => k []
  | y :: ys => k (y :: ys)

def packBiasedRow (us : List Nat) : PackedRowVec :=
  let rec bFwd : List Nat → Nat | [] => 0 | u :: r => u + kroneckerBase * bFwd r
  let rec bRev : List Nat → Nat → Nat → Nat × Nat
    | [], ra, sa => (ra, sa)
    | u :: r, ra, sa => bRev r (ra * kroneckerBase + u) (sa + u)
  let (rv, sv) := bRev us 0 0
  { fwd := bFwd us, rev := rv, sumU := sv }

def dotPackedRow (rk shiftPow : Nat) (v1 v2 : PackedRowVec) : Int :=
  let dotU : Nat := ((v1.fwd * v2.rev) / shiftPow) % kroneckerBase
  Int.ofNat (dotU + rk * entryBias * entryBias) - Int.ofNat (entryBias * (v1.sumU + v2.sumU))

def unpackBiasedRow : Nat → Nat → List Nat × Nat
  | 0, rem => ([], rem)
  | j + 1, rem =>
      let u := rem % 65536
      let (rest, rem') := unpackBiasedRow j (rem / 65536)
      (u :: rest, rem')

def unpackBiasedMatrix (rk : Nat) : Nat → Nat → List (List Nat)
  | 0, _ => []
  | i + 1, rem =>
      let (row, rem') := unpackBiasedRow rk rem
      row :: unpackBiasedMatrix rk i rem'

def pAtomScaled (d : Nat) (L : Int) : Int :=
  match d with
  | 0 => 1
  | 1 => (-2 : Int) * L ^ 1
  | 2 => (-3072 : Int) * L ^ 1 + (4 : Int) * L ^ 2
  | 3 => (-7077888 : Int) * L ^ 1 + (18432 : Int) * L ^ 2 + (-8 : Int) * L ^ 3
  | 4 => (-21743271936 : Int) * L ^ 1 + (84934656 : Int) * L ^ 2 + (-73728 : Int) * L ^ 3 + (16 : Int) * L ^ 4
  | 5 => (-83494164234240 : Int) * L ^ 1 + (434865438720 : Int) * L ^ 2 + (-566231040 : Int) * L ^ 3 + (245760 : Int) * L ^ 4 + (-32 : Int) * L ^ 5
  | 6 => (-384741108791377920 : Int) * L ^ 1 + (2504824927027200 : Int) * L ^ 2 + (-4348654387200 : Int) * L ^ 3 + (2831155200 : Int) * L ^ 4 + (-737280 : Int) * L ^ 5 + (64 : Int) * L ^ 6
  | 7 => (-2068368200862447697920 : Int) * L ^ 1 + (16159126569237872640 : Int) * L ^ 2 + (-35067548978380800 : Int) * L ^ 3 + (30440580710400 : Int) * L ^ 4 + (-11890851840 : Int) * L ^ 5 + (2064384 : Int) * L ^ 6 + (-128 : Int) * L ^ 7
  | 8 => (-12708054226098878656020480 : Int) * L ^ 1 + (115828619248297071083520 : Int) * L ^ 2 + (-301637029292440289280 : Int) * L ^ 3 + (327297123798220800 : Int) * L ^ 4 + (-170467251978240 : Int) * L ^ 5 + (44392513536 : Int) * L ^ 6 + (-5505024 : Int) * L ^ 7 + (256 : Int) * L ^ 8
  | _ => 0

def gramToAtomScale : Int := 290864278246281707520
def atomDenomEight : Int := 4879892822821969403911864320
def threeAtomDiffBuckets : List (List (Nat × Nat)) := [[(0, 1), (1, 2), (2, 3), (3, 4), (5, 6), (6, 7), (7, 8), (9, 10), (10, 11), (12, 13)], [(0, 2), (1, 3), (2, 4), (5, 7), (6, 8), (9, 11)], [(0, 3), (1, 4), (5, 8)], [(0, 4)], [(0, 5), (1, 6), (2, 7), (3, 8), (5, 9), (6, 10), (7, 11), (9, 12), (10, 13), (12, 14)], [(0, 6), (1, 7), (2, 8), (5, 10), (6, 11), (9, 13)], [(0, 7), (1, 8), (5, 11)], [(0, 8)], [(0, 9), (1, 10), (2, 11), (5, 12), (6, 13), (9, 14)], [(0, 10), (1, 11), (5, 13)], [(0, 11)], [(0, 12), (1, 13), (5, 14)], [(0, 13)], [(0, 14)], [(1, 5), (2, 6), (3, 7), (4, 8), (6, 9), (7, 10), (8, 11), (10, 12), (11, 13), (13, 14)], [(1, 9), (2, 10), (3, 11), (6, 12), (7, 13), (10, 14)], [(1, 12), (2, 13), (6, 14)], [(1, 14)], [(2, 5), (3, 6), (4, 7), (7, 9), (8, 10), (11, 12)], [(2, 9), (3, 10), (4, 11), (7, 12), (8, 13), (11, 14)], [(2, 12), (3, 13), (7, 14)], [(2, 14)], [(3, 5), (4, 6), (8, 9)], [(3, 9), (4, 10), (8, 12)], [(3, 12), (4, 13), (8, 14)], [(3, 14)], [(4, 5)], [(4, 9)], [(4, 12)], [(4, 14)]]
def threeAtomSumBuckets : List (Nat × Nat × Nat × Nat × List (Nat × Nat)) := [
  (1, 0, 0, 8, [(0, 0)]),
  (8, 0, 1, 7, [(0, 1), (1, 0)]),
  (28, 0, 2, 6, [(0, 2), (1, 1), (2, 0)]),
  (56, 0, 3, 5, [(0, 3), (1, 2), (2, 1), (3, 0)]),
  (70, 0, 4, 4, [(0, 4), (1, 3), (2, 2), (3, 1), (4, 0)]),
  (56, 0, 5, 3, [(1, 4), (2, 3), (3, 2), (4, 1)]),
  (28, 0, 6, 2, [(2, 4), (3, 3), (4, 2)]),
  (8, 0, 7, 1, [(3, 4), (4, 3)]),
  (1, 0, 8, 0, [(4, 4)]),
  (8, 1, 0, 7, [(0, 5), (5, 0)]),
  (56, 1, 1, 6, [(0, 6), (1, 5), (5, 1), (6, 0)]),
  (168, 1, 2, 5, [(0, 7), (1, 6), (2, 5), (5, 2), (6, 1), (7, 0)]),
  (280, 1, 3, 4, [(0, 8), (1, 7), (2, 6), (3, 5), (5, 3), (6, 2), (7, 1), (8, 0)]),
  (280, 1, 4, 3, [(1, 8), (2, 7), (3, 6), (4, 5), (5, 4), (6, 3), (7, 2), (8, 1)]),
  (168, 1, 5, 2, [(2, 8), (3, 7), (4, 6), (6, 4), (7, 3), (8, 2)]),
  (56, 1, 6, 1, [(3, 8), (4, 7), (7, 4), (8, 3)]),
  (8, 1, 7, 0, [(4, 8), (8, 4)]),
  (28, 2, 0, 6, [(0, 9), (5, 5), (9, 0)]),
  (168, 2, 1, 5, [(0, 10), (1, 9), (5, 6), (6, 5), (9, 1), (10, 0)]),
  (420, 2, 2, 4, [(0, 11), (1, 10), (2, 9), (5, 7), (6, 6), (7, 5), (9, 2), (10, 1), (11, 0)]),
  (560, 2, 3, 3, [(1, 11), (2, 10), (3, 9), (5, 8), (6, 7), (7, 6), (8, 5), (9, 3), (10, 2), (11, 1)]),
  (420, 2, 4, 2, [(2, 11), (3, 10), (4, 9), (6, 8), (7, 7), (8, 6), (9, 4), (10, 3), (11, 2)]),
  (168, 2, 5, 1, [(3, 11), (4, 10), (7, 8), (8, 7), (10, 4), (11, 3)]),
  (28, 2, 6, 0, [(4, 11), (8, 8), (11, 4)]),
  (56, 3, 0, 5, [(0, 12), (5, 9), (9, 5), (12, 0)]),
  (280, 3, 1, 4, [(0, 13), (1, 12), (5, 10), (6, 9), (9, 6), (10, 5), (12, 1), (13, 0)]),
  (560, 3, 2, 3, [(1, 13), (2, 12), (5, 11), (6, 10), (7, 9), (9, 7), (10, 6), (11, 5), (12, 2), (13, 1)]),
  (560, 3, 3, 2, [(2, 13), (3, 12), (6, 11), (7, 10), (8, 9), (9, 8), (10, 7), (11, 6), (12, 3), (13, 2)]),
  (280, 3, 4, 1, [(3, 13), (4, 12), (7, 11), (8, 10), (10, 8), (11, 7), (12, 4), (13, 3)]),
  (56, 3, 5, 0, [(4, 13), (8, 11), (11, 8), (13, 4)]),
  (70, 4, 0, 4, [(0, 14), (5, 12), (9, 9), (12, 5), (14, 0)]),
  (280, 4, 1, 3, [(1, 14), (5, 13), (6, 12), (9, 10), (10, 9), (12, 6), (13, 5), (14, 1)]),
  (420, 4, 2, 2, [(2, 14), (6, 13), (7, 12), (9, 11), (10, 10), (11, 9), (12, 7), (13, 6), (14, 2)]),
  (280, 4, 3, 1, [(3, 14), (7, 13), (8, 12), (10, 11), (11, 10), (12, 8), (13, 7), (14, 3)]),
  (70, 4, 4, 0, [(4, 14), (8, 13), (11, 11), (13, 8), (14, 4)]),
  (56, 5, 0, 3, [(5, 14), (9, 12), (12, 9), (14, 5)]),
  (168, 5, 1, 2, [(6, 14), (9, 13), (10, 12), (12, 10), (13, 9), (14, 6)]),
  (168, 5, 2, 1, [(7, 14), (10, 13), (11, 12), (12, 11), (13, 10), (14, 7)]),
  (56, 5, 3, 0, [(8, 14), (11, 13), (13, 11), (14, 8)]),
  (28, 6, 0, 2, [(9, 14), (12, 12), (14, 9)]),
  (56, 6, 1, 1, [(10, 14), (12, 13), (13, 12), (14, 10)]),
  (28, 6, 2, 0, [(11, 14), (13, 13), (14, 11)]),
  (8, 7, 0, 1, [(12, 14), (14, 12)]),
  (8, 7, 1, 0, [(13, 14), (14, 13)]),
  (1, 8, 0, 0, [(14, 14)])
]

structure ThreeAtomSosClaim where
  uFirst : Nat
  uSecond : Nat
  uThird : Nat
  ubNano : Nat

structure ThreeAtomSosWitness where
  rankPlus : Nat
  rankMinus : Nat
  hexPlus : Nat
  hexMinus : Nat

def getPackedRow (vs : List PackedRowVec) (i : Nat) : PackedRowVec := vs.getD i ⟨0, 0, 0⟩

def buildGramRows (rk sp : Nat) (vs : List PackedRowVec) : List (List Int) :=
  (List.range 15).map fun i =>
    let vi := getPackedRow vs i
    (List.range 15).map fun j => dotPackedRow rk sp vi (getPackedRow vs j)

def getMatEntry (mat : List (List Int)) (i j : Nat) : Int :=
  (mat.getD i []).getD j 0

def checkThreeAtomSosPair (cl : ThreeAtomSosClaim) (w : ThreeAtomSosWitness) : Bool :=
  if !(decide (1 ≤ w.rankPlus ∧ w.rankPlus ≤ 15 ∧ 1 ≤ w.rankMinus ∧ w.rankMinus ≤ 15 ∧
      cl.uFirst + cl.uSecond + cl.uThird ≤ 1200)) then false
  else
  let lp := unpackBiasedMatrix w.rankPlus 15 w.hexPlus
  let lm := unpackBiasedMatrix w.rankMinus 15 w.hexMinus
  withStrictNat (Nat.pow kroneckerBase (w.rankPlus - 1)) fun spP =>
  withStrictNat (Nat.pow kroneckerBase (w.rankMinus - 1)) fun spM =>
  withForcedPackedRows (lp.map packBiasedRow) fun vp =>
  withForcedPackedRows (lm.map packBiasedRow) fun vm =>
  withForcedIntMatrix (buildGramRows w.rankPlus spP vp) fun gp =>
  withForcedIntMatrix (buildGramRows w.rankMinus spM vm) fun gm =>
  let L0 : Int := 96 + 2 * Int.ofNat cl.uFirst
  let L1 : Int := L0 + 3 * Int.ofNat cl.uSecond
  let L2 : Int := L1 + 6 * Int.ofNat cl.uThird
  withForcedIntList ((List.range 9).map (fun d => pAtomScaled d L0)) fun p0 =>
  withForcedIntList ((List.range 9).map (fun d => pAtomScaled d L1)) fun p1 =>
  withForcedIntList ((List.range 9).map (fun d => pAtomScaled d L2)) fun p2 =>
  let r0 : Int := (List.range 15).foldl (fun acc i => acc + 2 * (getMatEntry gp i i + getMatEntry gm i i)) 0
  let rd : Int := threeAtomDiffBuckets.foldl (fun acc b =>
    acc + intAbs (b.foldl (fun s (i, j) => s + 2 * (getMatEntry gp i j + getMatEntry gm i j)) 0)) 0
  let rs : Int := threeAtomSumBuckets.foldl (fun acc (mn, a, b, cIdx, pairs) =>
    let fval : Int := Int.ofNat mn * getListInt p0 a * getListInt p1 b * getListInt p2 cIdx
    let psum : Int := pairs.foldl (fun s (i, j) => s + 2 * (getMatEntry gp i j - getMatEntry gm i j)) 0
    acc + intAbs (fval + gramToAtomScale * psum)) 0
  let exU : Int := gramToAtomScale * (r0 + 2 * rd) + rs
  let ehi : Int := Int.ofNat (powHi (96 + 2 * (cl.uFirst + cl.uSecond + cl.uThird)))
  decide (1000000000 * ehi * exU ≤ Int.ofNat cl.ubNano * Int.ofNat fpScale * atomDenomEight)

def checkThreeAtomSosList : List ThreeAtomSosClaim → List ThreeAtomSosWitness → Bool
  | [], [] => true
  | c :: cs, w :: ws => checkThreeAtomSosPair c w && checkThreeAtomSosList cs ws
  | _, _ => false

inductive B2SearchTree where
  | nil
  | node (b : B2IntervalBound) (l r : B2SearchTree)

def buildB2SearchTree : Nat → List B2IntervalBound → B2SearchTree
  | 0, _ => .nil
  | _, [] => .nil
  | fuel + 1, xs =>
      let mid := xs.length / 2
      match xs.drop mid with
      | [] => .nil
      | b :: right => .node b (buildB2SearchTree fuel (xs.take mid)) (buildB2SearchTree fuel right)

def lookupB2Interval : B2SearchTree → Nat → Option B2IntervalBound
  | .nil, _ => none
  | .node b l r, k0 =>
      if k0 < b.ka then lookupB2Interval l k0
      else if k0 < b.kb then some b
      else lookupB2Interval r k0

def evalB2Micro (b2t : B2SearchTree) (k0 : Nat) : Option Nat :=
  if 512 ≤ k0 then some 951100
  else
    match lookupB2Interval b2t k0 with
    | some b => if decide (b.ka ≤ k0 ∧ k0 < b.kb) then some b.ubMicro else none
    | none => none

inductive CornerSearchTree where
  | nil
  | node (cl : ThreeAtomSosClaim) (l r : CornerSearchTree)

def buildCornerSearchTree : Nat → List ThreeAtomSosClaim → CornerSearchTree
  | 0, _ => .nil
  | _, [] => .nil
  | fuel + 1, xs =>
      let mid := xs.length / 2
      match xs.drop mid with
      | [] => .nil
      | cl :: right => .node cl (buildCornerSearchTree fuel (xs.take mid)) (buildCornerSearchTree fuel right)

def cmpTriple (a0 a1 a2 b0 b1 b2 : Nat) : Ordering :=
  if a0 < b0 then .lt else if b0 < a0 then .gt
  else if a1 < b1 then .lt else if b1 < a1 then .gt
  else if a2 < b2 then .lt else if b2 < a2 then .gt
  else .eq

def lookupCornerClaim : CornerSearchTree → Nat → Nat → Nat → Option ThreeAtomSosClaim
  | .nil, _, _, _ => none
  | .node cl l r, u0, u1, u2 =>
      match cmpTriple u0 u1 u2 cl.uFirst cl.uSecond cl.uThird with
      | .lt => lookupCornerClaim l u0 u1 u2
      | .gt => lookupCornerClaim r u0 u1 u2
      | .eq => some cl

def evalCornerNano (sbst : CornerSearchTree) (u0 u1 u2 : Nat) : Option Nat :=
  match lookupCornerClaim sbst u0 u1 u2 with
  | some cl =>
      if decide (cl.uFirst = u0 ∧ cl.uSecond = u1 ∧ cl.uThird = u2) then some cl.ubNano else none
  | none => none

inductive ThreeAtomBisectionTree where
  | split (j : Nat) (left right : ThreeAtomBisectionTree)
  | empty
  | tail
  | interp (rhoQ : Int) (pcode : Nat)

def permThree : Nat → Nat → Nat
  | 0, i => i
  | 1, 0 => 0 | 1, 1 => 2 | 1, _ => 1
  | 2, 0 => 1 | 2, 1 => 0 | 2, _ => 2
  | 3, 0 => 1 | 3, 1 => 2 | 3, _ => 0
  | 4, 0 => 2 | 4, 1 => 0 | 4, _ => 1
  | _, 0 => 2 | _, 1 => 1 | _, _ => 0

def selectCoordNat (x0 x1 x2 j : Nat) : Nat :=
  if j = 0 then x0 else if j = 1 then x1 else x2

def selectCoordInt (x0 x1 x2 : Int) (j : Nat) : Int :=
  if j = 0 then x0 else if j = 1 then x1 else x2

def tRelaxNano (a b c : Int) : Int :=
  if c ≤ 0 ∨ c ≤ intAbs (a - b) then intMax a b
  else ceilDiv (2 * c * (a + b) + c * c + (a - b) * (a - b)) (4 * c)

def sliceMinGridIndex (a0 a1 a2 j : Nat) : Nat :=
  let L0 := 96 + 2 * a0
  let L1 := L0 + 3 * a1
  let L2 := L1 + 6 * a2
  let Lj := selectCoordNat L0 L1 L2 j
  ((3 - j) * Lj) / 6

def checkThreeAtomTreeAux (b2t : B2SearchTree) (sbst : CornerSearchTree) :
    ThreeAtomBisectionTree → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | .split j left right, a0, a1, a2, w0, w1, w2 =>
      if j = 0 then
        if !(decide (w0 % 2 = 0)) then false
        else
          let hw := w0 / 2
          checkThreeAtomTreeAux b2t sbst left a0 a1 a2 hw w1 w2 &&
            checkThreeAtomTreeAux b2t sbst right (a0 + hw) a1 a2 hw w1 w2
      else if j = 1 then
        if !(decide (w1 % 2 = 0)) then false
        else
          let hw := w1 / 2
          checkThreeAtomTreeAux b2t sbst left a0 a1 a2 w0 hw w2 &&
            checkThreeAtomTreeAux b2t sbst right a0 (a1 + hw) a2 w0 hw w2
      else if j = 2 then
        if !(decide (w2 % 2 = 0)) then false
        else
          let hw := w2 / 2
          checkThreeAtomTreeAux b2t sbst left a0 a1 a2 w0 w1 hw &&
            checkThreeAtomTreeAux b2t sbst right a0 a1 (a2 + hw) w0 w1 hw
      else false
  | .empty, a0, a1, a2, w0, w1, w2 =>
      decide (3 * (48 + a0 + a1 + a2 + w0 + w1 + w2) < 1024)
  | .tail, a0, a1, a2, _w0, _w1, _w2 =>
      decide (448 ≤ 48 + a0 + a1 + a2)
  | .interp rhoQ pcode, a0, a1, a2, w0, w1, w2 =>
      if !(decide (pcode < 6)) then false
      else
        match evalB2Micro b2t (sliceMinGridIndex a0 a1 a2 0),
              evalB2Micro b2t (sliceMinGridIndex a0 a1 a2 1),
              evalB2Micro b2t (sliceMinGridIndex a0 a1 a2 2),
              evalCornerNano sbst a0 a1 a2,
              evalCornerNano sbst (a0 + w0) a1 a2,
              evalCornerNano sbst a0 (a1 + w1) a2,
              evalCornerNano sbst (a0 + w0) (a1 + w1) a2,
              evalCornerNano sbst a0 a1 (a2 + w2),
              evalCornerNano sbst (a0 + w0) a1 (a2 + w2),
              evalCornerNano sbst a0 (a1 + w1) (a2 + w2),
              evalCornerNano sbst (a0 + w0) (a1 + w1) (a2 + w2) with
        | some ub0, some ub1, some ub2,
          some b0, some b1, some b2, some b3, some b4, some b5, some b6, some b7 =>
            let c0 : Int := Int.ofNat ((ub0 * w0 * w0 * 125 + 4095) / 4096)
            let c1 : Int := Int.ofNat ((ub1 * w1 * w1 * 125 + 4095) / 4096)
            let c2 : Int := Int.ofNat ((ub2 * w2 * w2 * 125 + 4095) / 4096)
            let bNano (eps : Nat) : Int :=
              Int.ofNat (match eps with
                | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3
                | 4 => b4 | 5 => b5 | 6 => b6 | _ => b7)
            let p0 := permThree pcode 0
            let p1 := permThree pcode 1
            let p2 := permThree pcode 2
            let initVal (mask : Nat) : Int :=
              let bit0 := (mask / 1) % 2 = 1
              let bit1 := (mask / 2) % 2 = 1
              let bit2 := (mask / 4) % 2 = 1
              let eps := (if bit0 then Nat.pow 2 p0 else 0) +
                         (if bit1 then Nat.pow 2 p1 else 0) +
                         (if bit2 then Nat.pow 2 p2 else 0)
              let dot128 : Int := Int.ofNat
                ((if bit0 then selectCoordNat w0 w1 w2 p0 else 0) +
                 (if bit1 then selectCoordNat w0 w1 w2 p1 else 0) +
                 (if bit2 then selectCoordNat w0 w1 w2 p2 else 0))
              bNano eps - floorDiv (rhoQ * dot128 * 1000000000) 8388608
            let q00 := tRelaxNano (initVal 0) (initVal 1) (selectCoordInt c0 c1 c2 p0)
            let q01 := tRelaxNano (initVal 2) (initVal 3) (selectCoordInt c0 c1 c2 p0)
            let q02 := tRelaxNano (initVal 4) (initVal 5) (selectCoordInt c0 c1 c2 p0)
            let q03 := tRelaxNano (initVal 6) (initVal 7) (selectCoordInt c0 c1 c2 p0)
            let q10 := tRelaxNano q00 q01 (selectCoordInt c0 c1 c2 p1)
            let q11 := tRelaxNano q02 q03 (selectCoordInt c0 c1 c2 p1)
            let q20 := tRelaxNano q10 q11 (selectCoordInt c0 c1 c2 p2)
            let t0Grid : Int := Int.ofNat (48 + a0 + a1 + a2)
            let rTerm : Int :=
              if 0 ≤ rhoQ then ceilDiv (rhoQ * (448 - t0Grid) * 1000000000) 8388608
              else ceilDiv (rhoQ * (1024 - 3 * t0Grid) * 1000000000) 25165824
            decide (rTerm + q20 < 735700000)
        | _, _, _, _, _, _, _, _, _, _, _ => false

def checkThreeAtomTree (b2s : List B2IntervalBound) (soss : List ThreeAtomSosClaim)
    (t : ThreeAtomBisectionTree) : Bool :=
  let b2t := buildB2SearchTree 10 b2s
  let sbst := buildCornerSearchTree 11 soss
  checkThreeAtomTreeAux b2t sbst t 0 0 0 400 400 400

def b2BoundsSteepOriginBand : List B2IntervalBound := [
  ⟨16, 17, 11793200⟩,
  ⟨17, 18, 11124000⟩,
  ⟨18, 19, 10506600⟩,
  ⟨19, 20, 9937900⟩,
  ⟨20, 21, 9415100⟩,
  ⟨21, 22, 8935700⟩,
  ⟨22, 23, 8496300⟩,
  ⟨23, 24, 8094500⟩,
  ⟨24, 25, 7727400⟩,
  ⟨25, 26, 7392800⟩,
  ⟨26, 27, 7087500⟩,
  ⟨27, 28, 6810400⟩,
  ⟨28, 29, 6559100⟩,
  ⟨29, 30, 6331500⟩,
  ⟨30, 31, 6126000⟩,
  ⟨31, 32, 5940600⟩,
  ⟨32, 33, 5774300⟩,
  ⟨33, 34, 5625000⟩,
  ⟨34, 35, 5491300⟩,
  ⟨35, 36, 5372000⟩,
  ⟨36, 37, 5265600⟩,
  ⟨37, 38, 5171000⟩,
  ⟨38, 39, 5087400⟩,
  ⟨39, 40, 5013800⟩,
  ⟨40, 41, 4949200⟩,
  ⟨41, 42, 4892600⟩,
  ⟨42, 43, 4843700⟩,
  ⟨43, 44, 4800900⟩,
  ⟨44, 45, 4764000⟩,
  ⟨45, 46, 4732700⟩,
  ⟨46, 47, 4705700⟩,
  ⟨47, 48, 4683000⟩,
  ⟨48, 49, 4663900⟩,
  ⟨49, 50, 4648200⟩,
  ⟨50, 51, 4634800⟩,
  ⟨51, 52, 4623500⟩,
  ⟨52, 53, 4614600⟩,
  ⟨53, 54, 4606700⟩,
  ⟨54, 55, 4600200⟩,
  ⟨55, 56, 4594900⟩
]
def b2WitnessesSteepOriginBand : List B2IntervalWitness := [
  ⟨[15618, 28211, 25397, 20921, 18277, 14726, 11924, 9561, 6246], [(-2818), 329, 420, 178, 522, (-65), 748, (-442), 1127], 201, 778937⟩,
  ⟨[15463, 28175, 24776, 20456, 17394, 13888, 10949, 8363, 5364], [2232, (-259), (-386), (-108), (-472), 73, (-601), 293, (-774)], 177, 746122⟩,
  ⟨[15291, 28178, 24127, 20023, 16511, 13073, 10003, 7205, 4500], [(-1229), 139, 246, 40, 291, (-50), 328, (-127), 360], 165, 714410⟩,
  ⟨[15186, 28045, 23607, 19493, 15717, 12244, 9065, 6165, 3522], [322, (-16), (-99), (-5), (-79), 7, (-42), 12, (-70)], 259, 683774⟩,
  ⟨[15123, 27824, 23174, 18901, 14986, 11408, 8150, 5193, 2519], [0, 0, 0, 0, 0, 0, 0, 0, 0], 415, 654184⟩,
  ⟨[15064, 27598, 22750, 18315, 14270, 10592, 7261, 4255, 1555], [0, 0, 0, 0, 0, 0, 0, 0, 0], 245, 625614⟩,
  ⟨[15019, 27343, 22360, 17706, 13597, 9763, 6428, 3316, 663], [0, 0, 0, 0, 0, 0, 0, 0, 0], 1940, 598038⟩,
  ⟨[14978, 27077, 21986, 17091, 12951, 8937, 5638, 2391, (-168)], [0, 0, 0, 0, 0, 0, 0, 0, 0], 4904, 571428⟩,
  ⟨[14935, 26820, 21609, 16492, 12311, 8136, 4867, 1500, (-963)], [0, 0, 0, 0, 0, 0, 0, 0, 0], 7003, 545762⟩,
  ⟨[14890, 26567, 21231, 15905, 11678, 7356, 4118, 640, (-1720)], [0, 0, 0, 0, 0, 0, 0, 0, 0], 9520, 521013⟩,
  ⟨[14848, 26319, 20864, 15310, 11086, 6554, 3450, (-269), (-2333)], [(-1490), 339, 209, 349, 75, 380, (-68), 441, (-234)], 178, 497158⟩,
  ⟨[14800, 26078, 20488, 14740, 10479, 5804, 2759, (-1088), (-2991)], [1582, (-376), (-221), (-393), (-62), (-437), 112, (-523), 320], 208, 474174⟩,
  ⟨[14751, 25841, 20113, 14181, 9882, 5074, 2088, (-1877), (-3615)], [(-1657), 411, 232, 434, 49, 491, (-156), 601, (-406)], 197, 452040⟩,
  ⟨[14702, 25607, 19740, 13630, 9294, 4363, 1437, (-2636), (-4208)], [1719, (-444), (-242), (-472), (-35), (-542), 200, (-676), 492], 162, 430732⟩,
  ⟨[14651, 25376, 19368, 13089, 8716, 3670, 806, (-3365), (-4770)], [(-1773), 475, 252, 508, 21, 589, (-242), 747, (-577)], 396, 410231⟩,
  ⟨[14601, 25148, 18999, 12557, 8147, 2997, 194, (-4065), (-5303)], [1820, (-504), (-262), (-541), (-9), (-633), 284, (-815), 661], 134, 390516⟩,
  ⟨[14553, 24917, 18636, 12032, 7586, 2345, (-404), (-4733), (-5809)], [(-1881), 534, 285, 565, 12, 670, (-323), 888, (-751)], 285, 371568⟩,
  ⟨[14572, 24551, 18364, 11500, 6987, 1806, (-1085), (-5303), (-6285)], [2394, (-586), (-605), (-463), (-290), (-653), 291, (-1121), 1033], 146, 353367⟩,
  ⟨[14630, 24111, 18136, 10985, 6342, 1364, (-1813), (-5831), (-6665)], [(-3004), 672, 960, 361, 626, 608, (-219), 1365, (-1369)], 155, 335895⟩,
  ⟨[14656, 23737, 17870, 10485, 5730, 898, (-2481), (-6361), (-7015)], [3372, (-754), (-1160), (-331), (-819), (-581), 169, (-1512), 1614], 196, 319135⟩,
  ⟨[14668, 23390, 17592, 9994, 5139, 430, (-3115), (-6872), (-7343)], [(-3648), 834, 1303, 325, 960, 558, (-125), 1620, (-1826)], 157, 303070⟩,
  ⟨[14154, 24140, 16530, 9793, 4772, (-671), (-2901), (-8089), (-7382)], [285, (-593), 995, (-1342), 1310, (-1149), 747, (-400), 149], 267, 287684⟩,
  ⟨[14097, 23944, 16150, 9358, 4226, (-1194), (-3385), (-8652), (-7632)], [(-166), 599, (-1112), 1426, (-1446), 1222, (-808), 375, (-90)], 140, 272962⟩,
  ⟨[14042, 23746, 15776, 8927, 3692, (-1702), (-3855), (-9184), (-7867)], [67, (-603), 1212, (-1498), 1567, (-1290), 866, (-358), 38], 185, 258889⟩,
  ⟨[13987, 23548, 15408, 8499, 3170, (-2195), (-4311), (-9688), (-8088)], [15, 606, (-1299), 1562, (-1673), 1354, (-919), 346, 9], 166, 245450⟩,
  ⟨[13932, 23350, 15044, 8077, 2660, (-2674), (-4752), (-10163), (-8294)], [(-85), (-607), 1375, (-1619), 1768, (-1413), 969, (-338), (-51)], 243, 232633⟩,
  ⟨[13879, 23153, 14686, 7658, 2161, (-3139), (-5179), (-10611), (-8486)], [(-145), (-606), 1442, (-1669), 1852, (-1467), 1015, (-334), (-88)], 366, 220425⟩,
  ⟨[13825, 22956, 14332, 7245, 1675, (-3590), (-5590), (-11033), (-8665)], [(-196), (-605), 1501, (-1713), 1928, (-1517), 1057, (-332), (-123)], 257, 208815⟩,
  ⟨[13772, 22759, 13983, 6836, 1199, (-4029), (-5987), (-11430), (-8831)], [(-240), (-603), 1553, (-1752), 1995, (-1564), 1095, (-332), (-154)], 99, 197790⟩,
  ⟨[13719, 22564, 13638, 6431, 735, (-4456), (-6369), (-11802), (-8985)], [(-277), (-600), 1599, (-1786), 2055, (-1606), 1130, (-333), (-182)], 172, 187342⟩,
  ⟨[13666, 22370, 13296, 6032, 282, (-4870), (-6736), (-12150), (-9127)], [(-309), (-596), 1639, (-1816), 2107, (-1644), 1161, (-335), (-207)], 56, 177459⟩,
  ⟨[13614, 22176, 12959, 5637, (-160), (-5272), (-7090), (-12474), (-9257)], [(-337), (-592), 1674, (-1842), 2154, (-1678), 1189, (-338), (-229)], 164, 168134⟩,
  ⟨[13561, 21984, 12626, 5246, (-591), (-5662), (-7429), (-12776), (-9376)], [(-360), (-588), 1704, (-1865), 2194, (-1709), 1214, (-342), (-249)], 208, 159356⟩,
  ⟨[13509, 21793, 12297, 4861, (-1011), (-6041), (-7754), (-13057), (-9485)], [(-379), (-583), 1730, (-1884), 2228, (-1736), 1235, (-346), (-266)], 253, 151118⟩,
  ⟨[13457, 21603, 11972, 4480, (-1421), (-6408), (-8065), (-13315), (-9583)], [(-395), (-578), 1753, (-1900), 2258, (-1759), 1253, (-351), (-281)], 245, 143411⟩,
  ⟨[13405, 21413, 11650, 4104, (-1820), (-6764), (-8363), (-13553), (-9671)], [(-407), (-572), 1771, (-1913), 2281, (-1779), 1268, (-355), (-294)], 194, 136227⟩,
  ⟨[13353, 21226, 11332, 3732, (-2210), (-7110), (-8647), (-13771), (-9750)], [(-416), (-567), 1786, (-1923), 2300, (-1795), 1280, (-360), (-304)], 261, 129558⟩,
  ⟨[13301, 21039, 11018, 3365, (-2589), (-7444), (-8919), (-13968), (-9819)], [(-423), (-561), 1797, (-1930), 2315, (-1809), 1289, (-365), (-312)], 125, 123395⟩,
  ⟨[13249, 20853, 10707, 3003, (-2958), (-7768), (-9178), (-14147), (-9879)], [(-427), (-556), 1805, (-1935), 2324, (-1819), 1295, (-369), (-319)], 92, 117728⟩,
  ⟨[13198, 20669, 10399, 2645, (-3318), (-8081), (-9424), (-14307), (-9930)], [(-429), (-550), 1810, (-1937), 2330, (-1825), 1298, (-374), (-323)], 232, 112547⟩
]
theorem b2SteepOriginBand_valid : checkB2IntervalList b2BoundsSteepOriginBand b2WitnessesSteepOriginBand = true := by decide +kernel
def b2BoundsLowerMidSliceBand : List B2IntervalBound := [
  ⟨56, 57, 4590100⟩,
  ⟨57, 58, 4582600⟩,
  ⟨58, 59, 4569500⟩,
  ⟨59, 60, 4551500⟩,
  ⟨60, 61, 4529100⟩,
  ⟨61, 62, 4502500⟩,
  ⟨62, 63, 4472000⟩,
  ⟨63, 64, 4467700⟩,
  ⟨64, 66, 4467700⟩,
  ⟨66, 68, 4380900⟩,
  ⟨68, 70, 4286700⟩,
  ⟨70, 72, 4187500⟩,
  ⟨72, 74, 4085100⟩,
  ⟨74, 76, 3980400⟩,
  ⟨76, 78, 3874900⟩,
  ⟨78, 80, 3769800⟩,
  ⟨80, 82, 3665100⟩,
  ⟨82, 84, 3562600⟩,
  ⟨84, 86, 3462600⟩,
  ⟨86, 88, 3365600⟩,
  ⟨88, 90, 3272300⟩,
  ⟨90, 92, 3183100⟩,
  ⟨92, 94, 3098100⟩,
  ⟨94, 96, 3017700⟩,
  ⟨96, 98, 2942100⟩,
  ⟨98, 100, 2871100⟩,
  ⟨100, 102, 2804800⟩,
  ⟨102, 104, 2742700⟩,
  ⟨104, 106, 2685400⟩,
  ⟨106, 108, 2632200⟩,
  ⟨108, 110, 2583300⟩,
  ⟨110, 112, 2538500⟩,
  ⟨112, 114, 2497700⟩,
  ⟨114, 116, 2460700⟩,
  ⟨116, 118, 2427300⟩,
  ⟨118, 120, 2397400⟩,
  ⟨120, 122, 2370700⟩,
  ⟨122, 124, 2347000⟩,
  ⟨124, 126, 2326100⟩,
  ⟨126, 128, 2307800⟩
]
def b2WitnessesLowerMidSliceBand : List B2IntervalWitness := [
  ⟨[13147, 20488, 10096, 2294, (-3667), (-8385), (-9656), (-14450), (-9972)], [(-453), (-633), 1667, (-2105), 2165, (-1971), 1190, (-443), (-344)], 95, 107839⟩,
  ⟨[13110, 20367, 9870, 2066, (-3806), (-8458), (-9612), (-14195), (-9821)], [(-764), (-1801), (-238), (-4190), (-67), (-3740), (-268), (-1303), (-576)], 141, 103590⟩,
  ⟨[13064, 20234, 9698, 1872, (-3799), (-8404), (-9399), (-13702), (-9563)], [(-833), (-2495), (-1588), (-5493), (-1537), (-4758), (-1207), (-1756), (-610)], 166, 99784⟩,
  ⟨[13941, 18770, 10920, 1153, (-4122), (-7623), (-10715), (-12300), (-10024)], [(-5072), (-551), (-1815), (-3933), (-2902), (-3470), (-2885), 39, (-3647)], 307, 96404⟩,
  ⟨[13865, 18770, 10638, 984, (-4203), (-7706), (-10516), (-12048), (-9785)], [(-4991), (-938), (-2397), (-4558), (-3537), (-3921), (-3278), (-230), (-3523)], 160, 93428⟩,
  ⟨[13780, 18762, 10348, 813, (-4279), (-7788), (-10310), (-11787), (-9539)], [(-4884), (-1281), (-2910), (-5080), (-4080), (-4281), (-3597), (-461), (-3381)], 259, 90834⟩,
  ⟨[13686, 18750, 10051, 641, (-4350), (-7870), (-10100), (-11521), (-9287)], [(-4751), (-1595), (-3377), (-5525), (-4559), (-4571), (-3862), (-665), (-3224)], 79, 88596⟩,
  ⟨[12808, 19432, 8691, 771, (-4153), (-8421), (-8831), (-11783), (-8514)], [(-766), (-4008), (-4557), (-7659), (-4661), (-6267), (-2960), (-2596), (-509)], 144, 86689⟩,
  ⟨[12798, 19199, 8464, 429, (-4282), (-8419), (-8742), (-11209), (-8237)], [(-1497), (-3107), (-6764), (-5547), (-7538), (-4342), (-4662), (-1865), (-963)], 78, 170165⟩,
  ⟨[12614, 18712, 8029, (-13), (-4395), (-8343), (-8492), (-10355), (-7755)], [(-250), (-4748), (-6268), (-8161), (-6202), (-6452), (-3526), (-2897), (-154)], 176, 165321⟩,
  ⟨[12837, 18583, 7900, (-454), (-4722), (-8369), (-8604), (-9764), (-7409)], [(-2867), (-3420), (-6435), (-7023), (-7150), (-5324), (-4671), (-1759), (-1656)], 160, 162197⟩,
  ⟨[12417, 17851, 7258, (-781), (-4859), (-8118), (-8214), (-8953), (-6602)], [209, (-5395), (-7648), (-8437), (-7249), (-6358), (-3746), (-2878), 111], 140, 160353⟩,
  ⟨[12639, 18039, 6996, (-1145), (-5243), (-8282), (-8250), (-8612), (-6143)], [(-2826), (-3903), (-7030), (-7608), (-7434), (-5554), (-4503), (-1862), (-1373)], 220, 159398⟩,
  ⟨[12223, 17320, 6384, (-1445), (-5357), (-8028), (-7871), (-7847), (-5379)], [(-77), (-5692), (-8105), (-8708), (-7452), (-6202), (-3702), (-2506), (-34)], 173, 159004⟩,
  ⟨[12434, 17491, 6103, (-1813), (-5741), (-8182), (-7896), (-7496), (-4900)], [(-2741), (-4302), (-7455), (-7977), (-7470), (-5568), (-4170), (-1828), (-1080)], 143, 158906⟩,
  ⟨[12040, 16815, 5527, (-2086), (-5841), (-7937), (-7537), (-6792), (-4189)], [(-374), (-5872), (-8391), (-8786), (-7455), (-5879), (-3512), (-2072), (-130)], 254, 158900⟩,
  ⟨[12217, 16941, 5217, (-2451), (-6212), (-8066), (-7535), (-6424), (-3687)], [(-2588), (-4662), (-7769), (-8189), (-7343), (-5416), (-3722), (-1685), (-781)], 118, 158833⟩,
  ⟨[11869, 16342, 4684, (-2703), (-6311), (-7846), (-7208), (-5792), (-3033)], [(-719), (-5935), (-8531), (-8713), (-7306), (-5444), (-3218), (-1615), (-184)], 120, 158598⟩,
  ⟨[11980, 16381, 4335, (-3052), (-6648), (-7928), (-7159), (-5401), (-2508)], [(-2311), (-5040), (-8029), (-8292), (-7104), (-5130), (-3196), (-1435), (-484)], 158, 158121⟩,
  ⟨[11732, 15935, 3857, (-3302), (-6783), (-7770), (-6894), (-4862), (-1912)], [(-1267), (-5794), (-8483), (-8497), (-7020), (-4947), (-2845), (-1189), (-206)], 70, 157355⟩,
  ⟨[11693, 15746, 3473, (-3622), (-7003), (-7768), (-6725), (-4452), (-1343)], [(-1676), (-5608), (-8362), (-8341), (-6818), (-4701), (-2625), (-1023), (-192)], 210, 156274⟩,
  ⟨[11607, 15470, 3094, (-3937), (-7168), (-7745), (-6508), (-4049), (-766)], [(-1698), (-5658), (-8374), (-8251), (-6626), (-4445), (-2360), (-816), (-112)], 128, 154869⟩,
  ⟨[11522, 15196, 2721, (-4245), (-7325), (-7717), (-6291), (-3654), (-207)], [(-1718), (-5700), (-8371), (-8144), (-6419), (-4177), (-2089), (-606), (-31)], 75, 153140⟩,
  ⟨[11437, 14924, 2352, (-4546), (-7474), (-7685), (-6075), (-3268), 334], [(-1735), (-5734), (-8355), (-8022), (-6199), (-3899), (-1812), (-394), 51], 118, 151097⟩,
  ⟨[11352, 14655, 1989, (-4839), (-7617), (-7647), (-5859), (-2890), 856], [(-1751), (-5761), (-8327), (-7888), (-5967), (-3613), (-1531), (-182), 132], 109, 148758⟩,
  ⟨[11180, 14185, 1677, (-5118), (-7639), (-7540), (-5590), (-2462), 1304], [(-1065), (-6263), (-8646), (-7777), (-5889), (-3125), (-1352), 338, 125], 143, 146143⟩,
  ⟨[11446, 14198, 1479, (-5620), (-7914), (-7707), (-5538), (-2074), 1731], [(-3010), (-4931), (-7633), (-7525), (-5222), (-3392), (-802), (-364), 455], 142, 143275⟩,
  ⟨[10961, 13274, 1203, (-5752), (-7645), (-7380), (-5109), (-1575), 2024], [(-289), (-6898), (-8927), (-7534), (-5519), (-2315), (-897), 1168, 53], 124, 140180⟩,
  ⟨[11435, 13595, 978, (-6346), (-8097), (-7676), (-5159), (-1213), 2483], [(-3545), (-4522), (-7291), (-7142), (-4671), (-2958), (-194), (-309), 770], 250, 136885⟩,
  ⟨[10787, 12523, 713, (-6343), (-7689), (-7244), (-4662), (-765), 2681], [51, (-7231), (-8942), (-7240), (-4995), (-1618), (-375), 1815, (-13)], 143, 133416⟩,
  ⟨[11376, 12997, 450, (-7006), (-8244), (-7603), (-4753), (-391), 3173], [(-3855), (-4228), (-7033), (-6740), (-4166), (-2459), 371, (-182), 1075], 118, 129801⟩,
  ⟨[10623, 11844, 218, (-6888), (-7730), (-7104), (-4223), (-15), 3275], [260, (-7461), (-8859), (-6909), (-4417), (-955), 161, 2390, (-80)], 221, 126066⟩,
  ⟨[11292, 12415, (-88), (-7615), (-8362), (-7500), (-4333), 388, 3803], [(-4060), (-3978), (-6797), (-6323), (-3674), (-1934), 905, (-24), 1368], 100, 122238⟩,
  ⟨[10463, 11216, (-274), (-7392), (-7760), (-6955), (-3789), 681, 3812], [401, (-7628), (-8717), (-6547), (-3812), (-314), 694, 2910, (-146)], 85, 118342⟩,
  ⟨[10384, 10917, (-519), (-7630), (-7770), (-6876), (-3574), 1009, 4059], [455, (-7693), (-8630), (-6356), (-3505), (-2), 956, 3150, (-178)], 108, 114404⟩,
  ⟨[10305, 10627, (-762), (-7857), (-7777), (-6794), (-3360), 1324, 4293], [500, (-7748), (-8534), (-6160), (-3196), 305, 1214, 3379, (-209)], 170, 110446⟩,
  ⟨[10227, 10346, (-1004), (-8075), (-7781), (-6708), (-3147), 1627, 4514], [539, (-7794), (-8430), (-5958), (-2887), 608, 1467, 3595, (-238)], 83, 106492⟩,
  ⟨[10149, 10072, (-1244), (-8284), (-7780), (-6618), (-2936), 1918, 4723], [571, (-7831), (-8320), (-5752), (-2578), 904, 1714, 3799, (-266)], 200, 102563⟩,
  ⟨[10072, 9805, (-1482), (-8485), (-7777), (-6525), (-2727), 2198, 4919], [598, (-7860), (-8204), (-5542), (-2271), 1195, 1954, 3992, (-292)], 115, 98681⟩,
  ⟨[9996, 9546, (-1718), (-8676), (-7770), (-6428), (-2519), 2466, 5102], [620, (-7882), (-8082), (-5328), (-1966), 1480, 2188, 4173, (-317)], 94, 94864⟩
]
theorem b2LowerMidSliceBand_valid : checkB2IntervalList b2BoundsLowerMidSliceBand b2WitnessesLowerMidSliceBand = true := by decide +kernel
def b2BoundsUpperMidSliceBand : List B2IntervalBound := [
  ⟨128, 130, 2291900⟩,
  ⟨130, 132, 2278100⟩,
  ⟨132, 134, 2266400⟩,
  ⟨134, 136, 2256300⟩,
  ⟨136, 138, 2248100⟩,
  ⟨138, 140, 2241000⟩,
  ⟨140, 142, 2235300⟩,
  ⟨142, 144, 2234300⟩,
  ⟨144, 146, 2234300⟩,
  ⟨146, 148, 2234300⟩,
  ⟨148, 150, 2234300⟩,
  ⟨150, 152, 2234300⟩,
  ⟨152, 154, 2234300⟩,
  ⟨154, 156, 2234300⟩,
  ⟨156, 158, 2234300⟩,
  ⟨158, 160, 2234300⟩,
  ⟨160, 164, 2234300⟩,
  ⟨164, 168, 2203200⟩,
  ⟨168, 172, 2163800⟩,
  ⟨172, 176, 2118800⟩,
  ⟨176, 180, 2069800⟩,
  ⟨180, 184, 2018000⟩,
  ⟨184, 188, 1964600⟩,
  ⟨188, 192, 1910500⟩,
  ⟨192, 196, 1856600⟩,
  ⟨196, 200, 1803600⟩,
  ⟨200, 204, 1752200⟩,
  ⟨204, 208, 1702900⟩,
  ⟨208, 212, 1656100⟩,
  ⟨212, 216, 1612100⟩,
  ⟨216, 220, 1571200⟩,
  ⟨220, 224, 1533300⟩,
  ⟨224, 228, 1498700⟩,
  ⟨228, 232, 1467300⟩,
  ⟨232, 236, 1439100⟩,
  ⟨236, 240, 1414000⟩,
  ⟨240, 244, 1391900⟩,
  ⟨244, 248, 1372600⟩,
  ⟨248, 252, 1355900⟩,
  ⟨252, 256, 1341800⟩
]
def b2WitnessesUpperMidSliceBand : List B2IntervalWitness := [
  ⟨[9919, 9292, (-1952), (-8859), (-7759), (-6327), (-2313), 2724, 5275], [639, (-7898), (-7956), (-5111), (-1664), 1758, 2414, 4342, (-340)], 137, 91133⟩,
  ⟨[9843, 9045, (-2184), (-9033), (-7746), (-6223), (-2109), 2970, 5435], [654, (-7906), (-7826), (-4891), (-1366), 2031, 2632, 4500, (-361)], 85, 87505⟩,
  ⟨[9768, 8803, (-2414), (-9199), (-7728), (-6114), (-1906), 3206, 5585], [666, (-7909), (-7692), (-4669), (-1072), 2296, 2842, 4647, (-381)], 185, 83996⟩,
  ⟨[9693, 8567, (-2642), (-9358), (-7708), (-6002), (-1706), 3432, 5724], [676, (-7906), (-7554), (-4446), (-782), 2555, 3044, 4782, (-399)], 47, 80621⟩,
  ⟨[9618, 8337, (-2868), (-9508), (-7685), (-5887), (-1508), 3648, 5852], [683, (-7898), (-7413), (-4221), (-497), 2806, 3237, 4906, (-415)], 194, 77396⟩,
  ⟨[9544, 8111, (-3092), (-9651), (-7658), (-5768), (-1311), 3854, 5970], [687, (-7884), (-7270), (-3994), (-217), 3051, 3421, 5019, (-430)], 85, 74334⟩,
  ⟨[9471, 7890, (-3314), (-9786), (-7628), (-5645), (-1117), 4051, 6078], [690, (-7865), (-7124), (-3767), 58, 3287, 3596, 5121, (-443)], 150, 71445⟩,
  ⟨[9397, 7674, (-3533), (-9915), (-7596), (-5519), (-924), 4239, 6177], [692, (-7841), (-6976), (-3540), 326, 3516, 3762, 5213, (-455)], 165, 68741⟩,
  ⟨[9325, 7463, (-3751), (-10036), (-7560), (-5389), (-734), 4417, 6266], [691, (-7812), (-6826), (-3312), 588, 3737, 3918, 5294, (-465)], 144, 66228⟩,
  ⟨[9252, 7254, (-3968), (-10152), (-7526), (-5258), (-546), 4586, 6346], [692, (-7777), (-6673), (-3082), 843, 3947, 4064, 5363, (-474)], 125, 63914⟩,
  ⟨[9180, 7059, (-4196), (-10283), (-7510), (-5148), (-373), 4747, 6419], [681, (-7721), (-6485), (-2836), 1091, 4138, 4170, 5409, (-478)], 52, 61803⟩,
  ⟨[9109, 6862, (-4461), (-10466), (-7529), (-5073), (-233), 4894, 6482], [680, (-7611), (-6238), (-2589), 1311, 4307, 4228, 5406, (-488)], 70, 59895⟩,
  ⟨[9046, 6598, (-4805), (-10739), (-7687), (-5075), (-142), 4995, 6534], [769, (-7398), (-5936), (-2288), 1502, 4348, 4206, 5324, (-555)], 188, 58191⟩,
  ⟨[9020, 6207, (-5935), (-12018), (-8924), (-5927), (-693), 4724, 6402], [1157, (-5985), (-4460), (-1623), 1194, 3448, 2988, 4206, (-830)], 2844, 56687⟩,
  ⟨[8993, 5971, (-6673), (-12727), (-9658), (-6353), (-964), 4468, 6177], [1461, (-4928), (-3321), (-1016), 926, 2614, 1933, 3326, (-1004)], 74, 55377⟩,
  ⟨[9176, 5952, (-7401), (-13402), (-10308), (-6636), (-1138), 4347, 6060], [2586, (-1593), 115, 464, 51, 236, (-983), 924, (-1715)], 134, 54251⟩,
  ⟨[8933, 5583, (-7749), (-13444), (-10206), (-6362), (-881), 4423, 5963], [(-2045), 2595, 949, (-37), (-316), (-985), 47, (-1573), 1365], 6027, 106599⟩,
  ⟨[8618, 5323, (-8457), (-13356), (-10418), (-6011), (-920), 4076, 5385], [(-1264), 1646, 606, (-71), (-182), (-656), 50, (-919), 790], 49630, 103735⟩,
  ⟨[8353, 5046, (-9040), (-13302), (-10457), (-5640), (-831), 3833, 4838], [0, 0, 0, 0, 0, 0, 0, 0, 0], 73053, 101923⟩,
  ⟨[8161, 4631, (-9369), (-13407), (-10220), (-5362), (-559), 3656, 4297], [0, 0, 0, 0, 0, 0, 0, 0, 0], 77255, 100908⟩,
  ⟨[7983, 4251, (-9682), (-13454), (-9950), (-5039), (-263), 3486, 3778], [0, 0, 0, 0, 0, 0, 0, 0, 0], 78960, 100440⟩,
  ⟨[7818, 3900, (-9977), (-13452), (-9646), (-4677), 57, 3332, 3281], [0, 0, 0, 0, 0, 0, 0, 0, 0], 78829, 100293⟩,
  ⟨[7666, 3572, (-10251), (-13408), (-9310), (-4282), 397, 3194, 2807], [0, 0, 0, 0, 0, 0, 0, 0, 0], 77494, 100278⟩,
  ⟨[7524, 3264, (-10504), (-13327), (-8945), (-3862), 753, 3074, 2352], [0, 0, 0, 0, 0, 0, 0, 0, 0], 75382, 100246⟩,
  ⟨[7391, 2971, (-10736), (-13213), (-8553), (-3422), 1121, 2969, 1915], [0, 0, 0, 0, 0, 0, 0, 0, 0], 72976, 100083⟩,
  ⟨[7266, 2692, (-10948), (-13070), (-8139), (-2966), 1496, 2878, 1496], [0, 0, 0, 0, 0, 0, 0, 0, 0], 70224, 99709⟩,
  ⟨[7148, 2425, (-11139), (-12901), (-7704), (-2498), 1875, 2799, 1093], [0, 0, 0, 0, 0, 0, 0, 0, 0], 67539, 99072⟩,
  ⟨[7036, 2169, (-11311), (-12709), (-7253), (-2021), 2253, 2730, 706], [0, 0, 0, 0, 0, 0, 0, 0, 0], 64771, 98143⟩,
  ⟨[6930, 1921, (-11463), (-12496), (-6787), (-1539), 2628, 2670, 334], [0, 0, 0, 0, 0, 0, 0, 0, 0], 62199, 96908⟩,
  ⟨[6829, 1682, (-11597), (-12265), (-6309), (-1054), 2996, 2617, (-23)], [0, 0, 0, 0, 0, 0, 0, 0, 0], 59668, 95371⟩,
  ⟨[6732, 1450, (-11712), (-12017), (-5822), (-568), 3356, 2569, (-365)], [0, 0, 0, 0, 0, 0, 0, 0, 0], 57421, 93544⟩,
  ⟨[6639, 1225, (-11810), (-11753), (-5328), (-83), 3705, 2525, (-693)], [0, 0, 0, 0, 0, 0, 0, 0, 0], 55403, 91448⟩,
  ⟨[6550, 1006, (-11891), (-11476), (-4829), 398, 4041, 2484, (-1006)], [0, 0, 0, 0, 0, 0, 0, 0, 0], 53540, 89109⟩,
  ⟨[6463, 793, (-11956), (-11187), (-4325), 875, 4363, 2443, (-1305)], [0, 0, 0, 0, 0, 0, 0, 0, 0], 51992, 86559⟩,
  ⟨[6380, 586, (-12007), (-10887), (-3820), 1344, 4670, 2402, (-1590)], [0, 0, 0, 0, 0, 0, 0, 0, 0], 50446, 83832⟩,
  ⟨[6298, 385, (-12043), (-10576), (-3315), 1806, 4960, 2360, (-1860)], [0, 0, 0, 0, 0, 0, 0, 0, 0], 49321, 80964⟩,
  ⟨[6219, 189, (-12067), (-10258), (-2810), 2257, 5233, 2315, (-2117)], [0, 0, 0, 0, 0, 0, 0, 0, 0], 48099, 77992⟩,
  ⟨[6141, (-1), (-12078), (-9931), (-2308), 2698, 5487, 2267, (-2360)], [0, 0, 0, 0, 0, 0, 0, 0, 0], 47222, 74953⟩,
  ⟨[6065, (-185), (-12079), (-9598), (-1810), 3127, 5724, 2217, (-2589)], [0, 0, 0, 0, 0, 0, 0, 0, 0], 46162, 71886⟩,
  ⟨[5989, (-364), (-12070), (-9259), (-1317), 3542, 5941, 2162, (-2805)], [0, 0, 0, 0, 0, 0, 0, 0, 0], 45289, 68827⟩
]
theorem b2UpperMidSliceBand_valid : checkB2IntervalList b2BoundsUpperMidSliceBand b2WitnessesUpperMidSliceBand = true := by decide +kernel
def b2BoundsTailApproachBand : List B2IntervalBound := [
  ⟨256, 260, 1329900⟩,
  ⟨260, 264, 1320100⟩,
  ⟨264, 268, 1310500⟩,
  ⟨268, 272, 1303800⟩,
  ⟨272, 276, 1298500⟩,
  ⟨276, 280, 1294300⟩,
  ⟨280, 284, 1291200⟩,
  ⟨284, 288, 1288800⟩,
  ⟨288, 292, 1287000⟩,
  ⟨292, 296, 1285600⟩,
  ⟨296, 300, 1282300⟩,
  ⟨300, 304, 1275200⟩,
  ⟨304, 308, 1266100⟩,
  ⟨308, 312, 1254600⟩,
  ⟨312, 316, 1241000⟩,
  ⟨316, 320, 1240800⟩,
  ⟨320, 328, 1240800⟩,
  ⟨328, 336, 1202400⟩,
  ⟨336, 344, 1161600⟩,
  ⟨344, 352, 1119800⟩,
  ⟨352, 360, 1078800⟩,
  ⟨360, 368, 1039500⟩,
  ⟨368, 376, 1002600⟩,
  ⟨376, 384, 969000⟩,
  ⟨384, 392, 951100⟩,
  ⟨392, 400, 951100⟩,
  ⟨400, 408, 951100⟩,
  ⟨408, 416, 951100⟩,
  ⟨416, 424, 951100⟩,
  ⟨424, 432, 951100⟩,
  ⟨432, 440, 951100⟩,
  ⟨440, 448, 951100⟩,
  ⟨448, 456, 951100⟩,
  ⟨456, 464, 951100⟩,
  ⟨464, 472, 951100⟩,
  ⟨472, 480, 951100⟩,
  ⟨480, 488, 951100⟩,
  ⟨488, 496, 951100⟩,
  ⟨496, 504, 951100⟩,
  ⟨504, 512, 951100⟩
]
def b2WitnessesTailApproachBand : List B2IntervalWitness := [
  ⟨[5913, (-538), (-12053), (-8916), (-830), 3943, 6140, 2104, (-3007)], [0, 0, 0, 0, 0, 0, 0, 0, 0], 44260, 65812⟩,
  ⟨[5836, (-706), (-12029), (-8569), (-350), 4329, 6319, 2041, (-3196)], [0, 0, 0, 0, 0, 0, 0, 0, 0], 43239, 62876⟩,
  ⟨[5709, (-894), (-12015), (-8293), 147, 4592, 6561, 1781, (-3215)], [700, (-1510), 146, 311, 724, (-179), 421, (-1007), 394], 24885, 60052⟩,
  ⟨[5626, (-1054), (-11977), (-7949), 617, 4935, 6716, 1693, (-3357)], [716, (-1567), 176, 337, 754, (-204), 431, (-1071), 427], 22202, 57370⟩,
  ⟨[5543, (-1209), (-11931), (-7602), 1078, 5263, 6851, 1603, (-3487)], [726, (-1611), 206, 361, 776, (-228), 436, (-1124), 457], 19929, 54858⟩,
  ⟨[5461, (-1360), (-11878), (-7253), 1529, 5576, 6966, 1510, (-3605)], [731, (-1644), 236, 383, 793, (-251), 437, (-1167), 483], 17921, 52540⟩,
  ⟨[5379, (-1506), (-11818), (-6903), 1969, 5874, 7061, 1416, (-3709)], [731, (-1667), 265, 403, 803, (-272), 434, (-1201), 504], 16301, 50435⟩,
  ⟨[5297, (-1647), (-11752), (-6551), 2396, 6155, 7135, 1318, (-3801)], [727, (-1681), 293, 421, 808, (-292), 426, (-1225), 522], 15232, 48558⟩,
  ⟨[5215, (-1785), (-11680), (-6199), 2808, 6419, 7186, 1217, (-3876)], [(-719), 1684, (-320), (-436), (-806), 308, (-414), 1237, (-535)], 15015, 46917⟩,
  ⟨[5141, (-1923), (-11624), (-5860), 3199, 6671, 7218, 1112, (-3934)], [777, (-1548), 268, 118, 427, (-542), 370, (-1130), 595], 16374, 45513⟩,
  ⟨[5033, (-1772), (-11022), (-5296), 3214, 6216, 6484, 852, (-3709)], [66, 2831, (-1017), (-3511), (-4122), (-1677), (-471), 2092, 49], 11265, 44343⟩,
  ⟨[5591, (-1008), (-10242), (-4473), 3316, 5404, 5337, 77, (-4002)], [2429, 1433, (-502), (-5461), (-5635), (-3704), 722, 1305, 1738], 72, 43395⟩,
  ⟨[5006, (-1398), (-9991), (-4246), 3280, 5396, 5133, 247, (-3429)], [693, 3756, (-1557), (-5765), (-6317), (-2812), (-269), 2671, 475], 66, 42652⟩,
  ⟨[5206, (-1811), (-10932), (-4464), 3683, 5968, 5445, 307, (-3402)], [1810, 345, (-1034), (-4840), (-4912), (-3382), 79, 530, 1182], 47, 42092⟩,
  ⟨[4831, (-1851), (-10345), (-4005), 3604, 5647, 4911, 209, (-3001)], [500, 3041, (-1972), (-5712), (-5996), (-2796), (-439), 1987, 311], 86, 41690⟩,
  ⟨[5000, (-2126), (-10973), (-4022), 3947, 6001, 4967, 148, (-2942)], [1618, 129, (-1395), (-4996), (-5010), (-3320), (-159), 433, 952], 99, 41419⟩,
  ⟨[4650, (-2149), (-10346), (-3433), 3917, 5630, 4279, (-49), (-2501)], [517, 2622, (-2336), (-5984), (-5942), (-2813), (-373), 1544, 278], 95, 82505⟩,
  ⟨[4704, (-2481), (-10790), (-3089), 4352, 5859, 3936, (-289), (-2203)], [1438, 167, (-1897), (-5407), (-5243), (-3079), (-262), 522, 673], 106, 82248⟩,
  ⟨[4391, (-2511), (-10207), (-2416), 4380, 5494, 3177, (-567), (-1741)], [660, 2033, (-2710), (-6252), (-5683), (-2611), (-86), 1041, 262], 137, 82228⟩,
  ⟨[4280, (-2675), (-10147), (-1892), 4612, 5421, 2635, (-854), (-1380)], [783, 1629, (-2793), (-6237), (-5447), (-2421), 65, 839, 252], 52, 82143⟩,
  ⟨[4195, (-2861), (-10107), (-1392), 4890, 5344, 2142, (-1190), (-1021)], [981, 1014, (-2763), (-6058), (-5153), (-2181), 158, 688, 239], 115, 81780⟩,
  ⟨[4071, (-3014), (-9881), (-903), 5132, 5144, 1657, (-1555), (-652)], [973, 940, (-2891), (-6048), (-4902), (-1844), 350, 637, 156], 109, 81007⟩,
  ⟨[3950, (-3156), (-9644), (-419), 5357, 4933, 1183, (-1901), (-304)], [963, 867, (-3000), (-6001), (-4613), (-1482), 550, 589, 74], 46, 79756⟩,
  ⟨[3833, (-3287), (-9397), 59, 5564, 4713, 721, (-2227), 22], [952, 796, (-3093), (-5921), (-4292), (-1103), 754, 544, (-5)], 95, 78012⟩,
  ⟨[3701, (-3389), (-9077), 518, 5720, 4450, 267, (-2511), 321], [863, 945, (-3255), (-5943), (-3909), (-736), 1076, 435, (-75)], 56, 75796⟩,
  ⟨[3529, (-3499), (-8375), 775, 5799, 4021, (-206), (-2572), 528], [531, 1814, (-3741), (-6357), (-3402), (-424), 1761, 37, (-79)], 99, 73158⟩,
  ⟨[3674, (-3984), (-8686), 1200, 6476, 4111, (-690), (-2876), 775], [1437, (-987), (-2551), (-4660), (-3524), 109, 408, 1005, (-303)], 69, 70168⟩,
  ⟨[3293, (-3749), (-7429), 1339, 6058, 3358, (-1034), (-2729), 893], [327, 2262, (-4225), (-6309), (-2547), 375, 2418, (-443), (-89)], 95, 66907⟩,
  ⟨[3521, (-4335), (-8013), 1921, 6906, 3550, (-1596), (-3115), 1162], [1519, (-1539), (-2277), (-4148), (-2878), 772, 457, 1235, (-501)], 105, 63468⟩,
  ⟨[3087, (-3944), (-6648), 1912, 6259, 2738, (-1746), (-2855), 1197], [232, 2403, (-4554), (-5997), (-1688), 1188, 2863, (-832), (-90)], 90, 59945⟩,
  ⟨[2991, (-4023), (-6294), 2198, 6332, 2436, (-2065), (-2903), 1329], [202, 2422, (-4679), (-5789), (-1256), 1579, 3035, (-1000), (-90)], 54, 56434⟩,
  ⟨[2897, (-4090), (-5959), 2481, 6386, 2137, (-2360), (-2940), 1447], [179, 2417, (-4781), (-5558), (-825), 1953, 3177, (-1152), (-90)], 176, 53030⟩,
  ⟨[2808, (-4147), (-5642), 2762, 6421, 1844, (-2633), (-2967), 1554], [162, 2395, (-4862), (-5309), (-398), 2307, 3293, (-1287), (-90)], 106, 49821⟩,
  ⟨[2721, (-4194), (-5339), 3040, 6436, 1554, (-2886), (-2982), 1650], [149, 2358, (-4923), (-5045), 25, 2637, 3383, (-1406), (-90)], 69, 46887⟩,
  ⟨[2637, (-4233), (-5050), 3315, 6433, 1268, (-3118), (-2987), 1736], [139, 2309, (-4964), (-4770), 439, 2942, 3449, (-1510), (-91)], 92, 44296⟩,
  ⟨[2556, (-4265), (-4774), 3587, 6411, 986, (-3332), (-2981), 1813], [131, 2250, (-4986), (-4485), 844, 3220, 3491, (-1598), (-93)], 100, 42093⟩,
  ⟨[2477, (-4290), (-4509), 3855, 6371, 708, (-3529), (-2965), 1881], [126, 2183, (-4991), (-4194), 1235, 3470, 3511, (-1672), (-96)], 62, 40305⟩,
  ⟨[2443, (-3931), (-4411), 2828, 4564, (-450), (-3542), (-2591), 1892], [468, 2131, (-5916), (-4998), 1740, 4604, 4071, (-1737), (-362)], 45, 38929⟩,
  ⟨[3380, (-3841), (-5510), 2587, 2979, (-1541), (-3951), (-2176), 2522], [2455, (-1096), (-4228), (-5178), 912, 5957, 2693, 316, (-1832)], 91, 37938⟩,
  ⟨[2469, (-3314), (-4544), 1702, 1870, (-1828), (-3221), (-1823), 1769], [1032, 1755, (-6606), (-5666), 2296, 5399, 4018, (-1488), (-739)], 570, 37281⟩
]
theorem b2TailApproachBand_valid : checkB2IntervalList b2BoundsTailApproachBand b2WitnessesTailApproachBand = true := by decide +kernel
def allB2IntervalBounds : List B2IntervalBound := b2BoundsSteepOriginBand ++ b2BoundsLowerMidSliceBand ++ b2BoundsUpperMidSliceBand ++ b2BoundsTailApproachBand
theorem allB2MonotoneChain_valid : checkB2MonotoneChain allB2IntervalBounds 16 512 20000000 = true := by decide +kernel

end TruthMines.KrzyzEighthExact.ThreeAtomCert
