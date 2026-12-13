module

/-!
# Mathlib-Free Pure-Kernel Packed-Stream Certificate Verifier for Sum-Free Reciprocal Sums

Defines pure Lean `Init` (`Nat`, `Bool`, `List`) data structures and structurally recursive
(`List.rec`, zero `Nat.brecOn`, zero bignum `Nat.pow`) verifiers over 32-bit word-packed `Nat`
certificate streams for upper-bounding the reciprocal sum of any positive sum-free set.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.SumFreeSequenceReciprocalSum

/-- Fixed-point scale `10^9` used for integer ceiling upper bounds on reciprocals. -/
def certScale : Nat := 1000000000

/-- Asymptotic dyadic tower remainder upper bound `⌈(11 / 1920) * 10^9⌉ = 5,729,167`
valid once `M ≥ 2^17 = 131,072` and `8 * x_n ≥ 32,768 * n` (`x_n ≥ 4,096 * n`). -/
def dyadicTowerRem : Nat := 5729167

/-- 32-bit word mask `2^32 - 1`. -/
def mask32 : Nat := 0xFFFFFFFF

/-- Balanced binary tree of 512-bit (`16` × 32-bit word) packed chunks:
eliminates both deep `List.cons` elaboration spines and quadratic bignum bit-shifting. -/
inductive ChunkTree where
  | leaf (packed16 : Nat) : ChunkTree
  | node (l r : ChunkTree) : ChunkTree

def words15 : List Unit :=
  [(), (), (), (), (), (), (), (), (), (), (), (), (), (), ()]

/-- Amortized `O(1)` word stream cursor over a `ChunkTree`. -/
structure WordStream where
  cur : Nat
  rem : List Unit
  stack : List ChunkTree

def unconsChunk : ChunkTree → List ChunkTree → Nat × List ChunkTree
  | .leaf c, rest => (c, rest)
  | .node l r, rest => unconsChunk l (r :: rest)

def initStream (t : ChunkTree) : WordStream :=
  ⟨0, [], [t]⟩

/-- Pops one 32-bit unsigned word in `O(1)` amortized 512-bit operations. -/
def pop32 (ws : WordStream) : Nat × WordStream :=
  match ws.rem with
  | _ :: more =>
    (Nat.land ws.cur mask32, ⟨Nat.shiftRight ws.cur 32, more, ws.stack⟩)
  | [] =>
    match ws.stack with
    | [] => (0, ⟨0, [], []⟩)
    | t :: rest =>
      let (c, stack') := unconsChunk t rest
      (Nat.land c mask32, ⟨Nat.shiftRight c 32, words15, stack'⟩)

/-- Preallocated `List Unit` fuels for structural recursion without `Nat.brecOn`. -/
def tailFuel8 : List Unit := [(), (), (), (), (), (), (), ()]

def treeFuel16 : List Unit := tailFuel8 ++ tailFuel8

def segFuel16 : List Unit := treeFuel16

def bucketFuel16 : List Unit := treeFuel16

def cliqueFuel128 : List Unit :=
  let f32 := treeFuel16 ++ treeFuel16
  f32 ++ f32 ++ f32 ++ f32

def childFuel256 : List Unit := cliqueFuel128 ++ cliqueFuel128

/-- Ceiling integer division `⌈a / b⌉` for `b > 0`. -/
def ceilDiv (a b : Nat) : Nat := (a + b - 1) / b

/-- Ceiling scaled reciprocal `⌈certScale / x⌉` for `x > 0`. -/
def recipUpper (x : Nat) : Nat := (certScale + x - 1) / x

/-- Primitive maximum on `Nat`. -/
def maxNat (a b : Nat) : Nat := if Nat.ble a b then b else a

/-- Primitive bit test `((mask >>> z) &&& 1) == 1`. -/
def bitIsSet (mask z : Nat) : Bool :=
  Nat.beq (Nat.land (Nat.shiftRight mask z) 1) 1

/-- Checks in `O(1)` bit-operations that every `y ∈ [lo, hi)` has bit `y` set in `mask`. -/
def allRangeInMask (mask lo hi : Nat) : Bool :=
  if Nat.ble hi lo then true
  else
    let len := hi - lo
    let ones := Nat.shiftLeft 1 len - 1
    Nat.beq (Nat.land (Nat.shiftRight mask lo) ones) ones

/-- Certified floor table `⌊1024 * (33 / 32)^r⌋` for `0 ≤ r ≤ 22`. -/
def pow33Ratio1024 : Nat → Nat
  | 0 => 1024 | 1 => 1056 | 2 => 1089 | 3 => 1123 | 4 => 1158 | 5 => 1194
  | 6 => 1231 | 7 => 1270 | 8 => 1309 | 9 => 1350 | 10 => 1392 | 11 => 1436
  | 12 => 1481 | 13 => 1527 | 14 => 1575 | 15 => 1624 | 16 => 1675 | 17 => 1727
  | 18 => 1781 | 19 => 1837 | 20 => 1894 | 21 => 1953 | _ => 2014

/-- Zero-bignum power check certifying `num * 32^L ≤ den * 33^L` via `L = 23 * k + r`
(`2 * 32^23 ≤ 33^23` and `pow33Ratio1024 r * 32^r ≤ 1024 * 33^r`). -/
def checkPow33_32 (num den L : Nat) : Bool :=
  let k := L / 23
  let r := L % 23
  Nat.ble (1024 * num) (pow33Ratio1024 r * Nat.shiftLeft den k)

/-- Structural `List` indexing without `Fin` bounds synthesis. -/
def listGetOpt {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, i + 1 => listGetOpt xs i

/-- Checks that `d - x` has its bit set in `sumMask` for every `x` in `prev`. -/
def allDiffsInMask (sumMask d : Nat) : List Nat → Bool
  | [] => true
  | x :: xs =>
    if Nat.blt x d && bitIsSet sumMask (d - x) then
      allDiffsInMask sumMask d xs
    else
      false

/-- Decodes `rem` strictly increasing positive clique elements from `s`, verifying pairwise
differences in `sumMask` and returning `(cliqueLen, cspan, restStream)`. -/
def decodeCliqueRest :
    List Unit → Nat → Nat → Nat → List Nat → WordStream → Option (Nat × Nat × WordStream)
  | [], _, rem, prevMax, seen, s =>
    if Nat.beq rem 0 then some (seen.length, prevMax, s) else none
  | _ :: more, sumMask, rem, prevMax, seen, s =>
    if Nat.beq rem 0 then some (seen.length, prevMax, s)
    else
      let (d, s1) := pop32 s
      if Nat.blt prevMax d && allDiffsInMask sumMask d seen then
        decodeCliqueRest more sumMask (rem - 1) d (d :: seen) s1
      else
        none

/-- Decodes a packed difference-clique header (`cLen`, followed by `0, d₁, …, d_{cLen-1}` if `cLen > 0`). -/
def decodePackedClique (kLen sumMask : Nat) (s : WordStream) : Option (Nat × Nat × WordStream) :=
  let (cLen, s1) := pop32 s
  if Nat.beq cLen 0 then
    some (2, 0, s1)
  else if Nat.ble 1 kLen then
    let (d0, s2) := pop32 s1
    if Nat.beq d0 0 then
      decodeCliqueRest cliqueFuel128 sumMask (cLen - 1) 0 [0] s2
    else
      none
  else
    none

/-- Unsigned affine lower bound `L(n) = (a * n + addC) - subD` on `x_n`. -/
structure LinBound where
  a : Nat
  addC : Nat
  subD : Nat

/-- Evaluates `(L.a * n + L.addC) - L.subD` in `Nat` (saturating at `0`). -/
def linEval (L : LinBound) (n : Nat) : Nat :=
  let lhs := L.a * n + L.addC
  if Nat.blt L.subD lhs then lhs - L.subD else 0

/-- Maximum of `floorVal + (n - nLo)` and `linEval L n` across `L ∈ env`. -/
def envValAux : List LinBound → Nat → Nat → Nat
  | [], _, best => best
  | L :: Ls, n, best => envValAux Ls n (maxNat best (linEval L n))

def envVal (env : List LinBound) (n nLo floorVal : Nat) : Nat :=
  envValAux env n (floorVal + (n - nLo))

/-- Looks up line `0` (`floorVal + (n - nLo)`) or `i + 1` (`env[i]`). -/
def getEnvLine (env : List LinBound) (nLo floorVal : Nat) : Nat → Option LinBound
  | 0 => some { a := 1, addC := floorVal, subD := nLo }
  | i + 1 => listGetOpt env i

/-- Evaluates one trapezoid segment `[p, q)` (`p + 1 < q`) on affine lower bound `L`. -/
def trapLineCost (L : LinBound) (p q : Nat) : Option Nat :=
  if Nat.ble 1 L.a then
    let u0 := linEval L p
    if Nat.ble 1 u0 then
      let u1 := linEval L (q - 1)
      let len := q - p
      some (ceilDiv (certScale * len) (2 * u0) + ceilDiv (certScale * len) (2 * u1))
    else none
  else none

/-- Decodes and evaluates `rem` harmonic segments covering `[p, nHi)` from packed stream `s`,
returning `(totalCost, restStream)`. -/
def evalPackedSegsAux (env : List LinBound) (nLo nHi floorVal : Nat) :
    List Unit → Nat → Nat → Nat → WordStream → Option (Nat × WordStream)
  | [], rem, p, acc, s =>
    if Nat.beq rem 0 && Nat.ble nHi p then some (acc, s) else none
  | _ :: more, rem, p, acc, s =>
    if Nat.beq rem 0 then
      if Nat.ble nHi p then some (acc, s) else none
    else
      let (kind, s1) := pop32 s
      if Nat.beq kind 0 then
        let cost := recipUpper (envVal env p nLo floorVal)
        evalPackedSegsAux env nLo nHi floorVal more (rem - 1) (p + 1) (acc + cost) s1
      else if Nat.beq kind 1 then
        let (q, s2) := pop32 s1
        let (lineIdx, s3) := pop32 s2
        if Nat.blt (p + 1) q then
          match getEnvLine env nLo floorVal lineIdx with
          | none => none
          | some L =>
            match trapLineCost L p q with
            | none => none
            | some cost =>
              evalPackedSegsAux env nLo nHi floorVal more (rem - 1) q (acc + cost) s3
        else none
      else if Nat.beq kind 2 then
        let (q, s2) := pop32 s1
        let (lineIdx, s3) := pop32 s2
        let (stepsL, s4) := pop32 s3
        if Nat.blt p q then
          match getEnvLine env nLo floorVal lineIdx with
          | none => none
          | some L =>
            if Nat.ble 1 L.a then
              let u0 := linEval L p
              if Nat.blt L.a (2 * u0) then
                let a := 2 * u0 - L.a
                let b := a + 2 * L.a * (q - p)
                if checkPow33_32 (2 * b - 1) (2 * a - 1) stepsL then
                  let cost := ceilDiv (certScale * stepsL * 2079) (65536 * L.a)
                  evalPackedSegsAux env nLo nHi floorVal more (rem - 1) q (acc + cost) s4
                else none
              else none
            else none
        else none
      else none

/-- Pops `nSegs` and evaluates `nSegs` packed segments covering `[nLo, nHi)`. -/
def evalPackedSegs (env : List LinBound) (nLo nHi floorVal : Nat) (s : WordStream) :
    Option (Nat × WordStream) :=
  let (nSegs, s1) := pop32 s
  evalPackedSegsAux env nLo nHi floorVal segFuel16 nSegs nLo 0 s1

/-- Verifies and bounds one `(33/32, 17/16)` floor-grid crossing stage (`m ≥ 128`, `s8 ≥ 14`). -/
def oneStageCostWords (m s8 aMMin l1 l0 lm0 : Nat) : Option Nat :=
  if Nat.ble 128 m && Nat.ble 14 s8 then
    let sm := s8 * m
    let a8 := 8 * aMMin
    let hasBigAM := Nat.blt (4 * sm) a8
    let b0 := if hasBigAM then maxNat 4 ((a8 - 1) / sm) else 4
    if checkPow33_32 (64 * (s8 + 2)) 459 l1 &&
       checkPow33_32 (28 * (m + 1)) 27 lm0 then
      let preR := ceilDiv (certScale * 17) (4 * b0 * s8)
      let flatR := ceilDiv (certScale * 8) s8 + ceilDiv (certScale * 8) sm
      let rampR1 := ceilDiv (certScale * l1 * 2079 * 8) (65536 * s8)
      let costR1 := preR + flatR + rampR1
      let worstOpt : Option Nat :=
        if hasBigAM then some costR1
        else if checkPow33_32 (128 * (s8 + 2)) 255 l0 then
          let costR0 := ceilDiv (certScale * l0 * 2079 * 8) (65536 * s8)
          some (maxNat costR1 costR0)
        else none
      match worstOpt with
      | none => none
      | some worst =>
        let lm := lm0 + 23
        let mp1 := m + 1
        let postSlope := ceilDiv (certScale * 15) (14 * mp1) +
                         ceilDiv (certScale * lm * 2079) (65536 * mp1)
        some (worst + postSlope)
    else none
  else none

/-- Decodes and verifies a base tail certificate (`[nCur, m0)` + infinite tail `[m0, ∞)`)
from packed stream `s`, popping `w1`/`w2` only when needed. -/
def verifyPackedBase (nCur : Nat) (env : List LinBound) (minVal budget : Nat) (s : WordStream) :
    Option WordStream :=
  if Nat.beq budget 0 then none
  else
    let (m0, s1) := pop32 s
    let (s8, s2) := pop32 s1
    let (slopeIdx, s3) := pop32 s2
    let (w0_l1, s4) := pop32 s3
    let (w0_l0, s5) := pop32 s4
    let (w0_lm0, s6) := pop32 s5
    if Nat.ble 128 m0 && Nat.ble nCur m0 && Nat.ble 14 s8 then
      match listGetOpt env slopeIdx with
      | none => none
      | some L =>
        if Nat.ble s8 (8 * L.a) &&
           Nat.ble (s8 * m0 + 8 * L.subD) (8 * L.a * m0 + 8 * L.addC) then
          match evalPackedSegs env nCur m0 minVal s6 with
          | none => none
          | some (sFin, sRest) =>
            if Nat.blt sFin budget then
              let aM0Min := envVal env m0 nCur minVal
              match oneStageCostWords m0 s8 aM0Min w0_l1 w0_l0 w0_lm0 with
              | none => none
              | some c0 =>
                if Nat.ble 16384 m0 then
                  if Nat.blt (sFin + c0 + dyadicTowerRem) budget then some sRest else none
                else
                  let (w1_l1, s7) := pop32 sRest
                  let (w1_l0, s8w) := pop32 s7
                  let (w1_lm0, s9) := pop32 s8w
                  let m1 := 16 * m0
                  let s8_1 := 4 * m0
                  match oneStageCostWords m1 s8_1 0 w1_l1 w1_l0 w1_lm0 with
                  | none => none
                  | some c1 =>
                    if Nat.ble 8192 m1 then
                      if Nat.blt (sFin + c0 + c1 + dyadicTowerRem) budget then some s9 else none
                    else
                      let (w2_l1, s10) := pop32 s9
                      let (w2_l0, s11) := pop32 s10
                      let (w2_lm0, s12) := pop32 s11
                      let m2 := 512 * m1
                      let s8_2 := 4 * m1
                      match oneStageCostWords m2 s8_2 0 w2_l1 w2_l0 w2_lm0 with
                      | none => none
                      | some c2 =>
                        if Nat.blt (sFin + c0 + c1 + c2 + dyadicTowerRem) budget then
                          some s12
                        else none
            else none
        else none
    else none

/-- Decodes and verifies `rem` consecutive `[bLo, bHi]` buckets followed by the trailing
`[bLoFinal, ∞)` child certificate. -/
def verifyPackedBuckets
    (recVerify : Nat → List LinBound → Nat → Nat → WordStream → Option WordStream)
    (env : List LinBound) (k remBud : Nat) :
    List Unit → Nat → Nat → WordStream → Option WordStream
  | [], rem, bLo, s =>
    if Nat.beq rem 0 then recVerify k env bLo remBud s else none
  | _ :: more, rem, bLo, s =>
    if Nat.beq rem 0 then
      recVerify k env bLo remBud s
    else
      let (bHi, s1) := pop32 s
      if Nat.ble bLo bHi then
        let termK := recipUpper bLo
        if Nat.blt termK remBud then
          let bNew := (k - 1) * bHi + (k * (k + 3)) / 2
          let nextEnv := env ++ [{ a := k + 1, addC := 0, subD := bNew }]
          let mvNext := envVal nextEnv (k + 1) k bLo
          match recVerify (k + 1) nextEnv mvNext (remBud - termK) s1 with
          | none => none
          | some sAfterChild =>
            verifyPackedBuckets recVerify env k remBud more (rem - 1) (bHi + 1) sAfterChild
        else none
      else none

/-- Structurally recursive packed-stream tail certificate verifier (`List.rec`). -/
def verifyPackedTail :
    List Unit → Nat → List LinBound → Nat → Nat → WordStream → Option WordStream
  | [], _, _, _, _, _ => none
  | _ :: fuel, nCur, env, minVal, budget, s =>
    let (tag, s1) := pop32 s
    if Nat.beq tag 0 then
      verifyPackedBase nCur env minVal budget s1
    else if Nat.beq tag 1 then
      let (kJump, s2) := pop32 s1
      if Nat.blt nCur kJump then
        match evalPackedSegs env nCur kJump minVal s2 with
        | none => none
        | some (jcost, s3) =>
          if Nat.blt jcost budget then
            verifyPackedTail fuel kJump env (envVal env kJump nCur minVal) (budget - jcost) s3
          else none
      else none
    else if Nat.beq tag 2 then
      let (k, s2) := pop32 s1
      if Nat.blt nCur k then
        match evalPackedSegs env nCur k minVal s2 with
        | none => none
        | some (pre, s3) =>
          if Nat.blt pre budget then
            let remBud := budget - pre
            let bLo0 := envVal env k nCur minVal
            let (nBuckets, s4) := pop32 s3
            verifyPackedBuckets (verifyPackedTail fuel) env k remBud bucketFuel16 nBuckets bLo0 s4
          else none
      else none
    else none

/-- Pre-verified Pareto envelope template specification. -/
structure TmplSpec where
  nStart : Nat
  csz : Nat
  x0 : Nat
  addC0 : Nat
  subD0 : Nat
  bud0 : Nat

/-- Verifies a single `(TmplSpec, ChunkTree)` pair. -/
def verifyPackedTemplate (t : TmplSpec) (packedTree : ChunkTree) : Bool :=
  Nat.ble 2 t.nStart &&
  Nat.ble 1 t.x0 &&
  let baseL : LinBound := { a := 2, addC := 0, subD := 2 }
  let env : List LinBound :=
    if Nat.blt 2 t.csz then
      [baseL, { a := t.csz, addC := t.addC0, subD := t.subD0 }]
    else
      [baseL]
  match verifyPackedTail tailFuel8 t.nStart env t.x0 t.bud0 (initStream packedTree) with
  | some _ => true
  | none => false

/-- Verifies paired lists of `TmplSpec` and `ChunkTree` certificate streams. -/
def verifyPackedTemplateBatch : List TmplSpec → List ChunkTree → Bool
  | [], [] => true
  | t :: ts, c :: cs => verifyPackedTemplate t c && verifyPackedTemplateBatch ts cs
  | _, _ => false

/-- Propositional certificate predicate: every `TmplSpec` in `ts` has a verified `ChunkTree`. -/
def AllTemplatesVerified : List TmplSpec → Prop
  | [] => True
  | t :: ts => (∃ c : ChunkTree, verifyPackedTemplate t c = true) ∧ AllTemplatesVerified ts

theorem allTemplatesVerified_of_batch :
    ∀ {ts : List TmplSpec} {cs : List ChunkTree},
      verifyPackedTemplateBatch ts cs = true → AllTemplatesVerified ts
  | [], [], _ => trivial
  | _ :: _, c :: _, h =>
    have hboth := Bool.and_eq_true_iff.mp h
    ⟨⟨c, hboth.1⟩, allTemplatesVerified_of_batch hboth.2⟩

theorem allTemplatesVerified_append :
    ∀ {xs ys : List TmplSpec},
      AllTemplatesVerified xs → AllTemplatesVerified ys → AllTemplatesVerified (xs ++ ys)
  | [], _, _, hy => hy
  | _ :: _, _, ⟨hx, hxs⟩, hy => ⟨hx, allTemplatesVerified_append hxs hy⟩

/-- Balanced binary lookup tree of verified `TmplSpec` records for `O(log N)` leaf lookup. -/
inductive TmplBTree where
  | empty : TmplBTree
  | leaf (t : TmplSpec) : TmplBTree
  | node (l r : TmplBTree) : TmplBTree

def lookupTmpl : TmplBTree → Nat → Option TmplSpec
  | .empty, _ => none
  | .leaf t, 0 => some t
  | .leaf _, _ + 1 => none
  | .node l r, idx =>
    if Nat.beq (Nat.land idx 1) 0 then
      lookupTmpl l (Nat.shiftRight idx 1)
    else
      lookupTmpl r (Nat.shiftRight idx 1)

def splitEvenOdd {α : Type} : List α → List α × List α
  | [] => ([], [])
  | [a] => ([a], [])
  | a :: b :: rest =>
    let p := splitEvenOdd rest
    (a :: p.1, b :: p.2)

def buildTmplBTree : List Unit → List TmplSpec → TmplBTree
  | _, [] => .empty
  | _, [t] => .leaf t
  | [], t :: _ => .leaf t
  | _ :: fuel, a :: b :: rest =>
    let p := splitEvenOdd (a :: b :: rest)
    .node (buildTmplBTree fuel p.1) (buildTmplBTree fuel p.2)

/-- Decodes and verifies a packed leaf witness (`0` = direct `Base`, `1` = template index). -/
def checkPackedLeafWitness (tmpls : TmplBTree)
    (recScaled kLen csz cspan xMin target : Nat) (s : WordStream) : Option WordStream :=
  if Nat.ble target recScaled || Nat.beq xMin 0 then none
  else
    let bud := target - recScaled
    let nStart := if Nat.ble 1 kLen then kLen + 1 else 2
    let effCsz := if Nat.ble 1 kLen && Nat.blt 2 csz then csz else 2
    let addC := if Nat.blt 2 effCsz then xMin else 0
    let subD := if Nat.blt 2 effCsz then effCsz * kLen + cspan + 1 else 0
    let (wKind, s1) := pop32 s
    if Nat.beq wKind 0 then
      let baseL : LinBound := { a := 2, addC := 0, subD := 2 }
      let env : List LinBound :=
        if Nat.blt 2 effCsz then
          [baseL, { a := effCsz, addC := addC, subD := subD }]
        else
          [baseL]
      verifyPackedBase nStart env xMin bud s1
    else if Nat.beq wKind 1 then
      let (idx, s2) := pop32 s1
      match lookupTmpl tmpls idx with
      | none => none
      | some t =>
        if Nat.beq t.nStart nStart &&
           Nat.beq t.csz effCsz &&
           Nat.ble t.x0 xMin &&
           Nat.ble t.bud0 bud &&
           (Nat.ble effCsz 2 || Nat.ble (t.addC0 + subD) (addC + t.subD0)) then
          some s2
        else none
    else none

/-- Decodes and verifies `rem` active children across `[xCur, xCut)` from packed stream `s`. -/
def verifyPackedChildren
    (recVerify : Nat → Nat → Nat → Nat → WordStream → Option WordStream)
    (kLen sumMask recScaled xCut : Nat) :
    List Unit → Nat → Nat → WordStream → Option WordStream
  | [], rem, xCur, s =>
    if Nat.beq rem 0 then
      if Nat.ble xCut xCur || (Nat.ble 1 kLen && allRangeInMask sumMask xCur xCut) then
        some s
      else none
    else none
  | _ :: more, rem, xCur, s =>
    if Nat.beq rem 0 then
      if Nat.ble xCut xCur || (Nat.ble 1 kLen && allRangeInMask sumMask xCur xCut) then
        some s
      else none
    else
      let (xChild, s1) := pop32 s
      if Nat.ble xCur xChild &&
         Nat.blt xChild xCut &&
         (Nat.beq xCur xChild || (Nat.ble 1 kLen && allRangeInMask sumMask xCur xChild)) then
        let nextMask := Nat.lor sumMask (Nat.shiftLeft sumMask xChild)
        let nextRec := recScaled + recipUpper xChild
        match recVerify (kLen + 1) nextMask nextRec (xChild + 1) s1 with
        | none => none
        | some sAfterChild =>
          verifyPackedChildren recVerify kLen sumMask recScaled xCut more (rem - 1)
            (xChild + 1) sAfterChild
      else none

/-- Decodes and verifies a prefix branch-and-bound subtree from packed stream `s`. -/
def verifyPackedNode (tmpls : TmplBTree) (target : Nat) :
    List Unit → Nat → Nat → Nat → Nat → WordStream → Option WordStream
  | [], _, _, _, _, _ => none
  | _ :: fuel, kLen, sumMask, recScaled, xStart, s =>
    let (nodeTag, s1) := pop32 s
    if Nat.beq nodeTag 0 then
      let (nf, s2) := pop32 s1
      if Nat.ble 1 kLen &&
         Nat.ble 1 xStart &&
         Nat.blt recScaled target &&
         Nat.ble xStart nf &&
         allRangeInMask sumMask xStart nf then
        match decodePackedClique kLen sumMask s2 with
        | none => none
        | some (csz, cspan, s3) =>
          checkPackedLeafWitness tmpls recScaled kLen csz cspan nf target s3
      else none
    else if Nat.beq nodeTag 1 then
      let (xCut, s2) := pop32 s1
      if Nat.ble 1 xStart &&
         Nat.blt recScaled target &&
         Nat.ble xStart xCut then
        match decodePackedClique kLen sumMask s2 with
        | none => none
        | some (csz, cspan, s3) =>
          let tailOpt : Option WordStream :=
            if Nat.ble 1 kLen then
              checkPackedLeafWitness tmpls recScaled kLen csz cspan xCut target s3
            else
              checkPackedLeafWitness tmpls (recipUpper xCut) 0 2 0 (xCut + 1) target s3
          match tailOpt with
          | none => none
          | some s4 =>
            let (nChildren, s5) := pop32 s4
            verifyPackedChildren (verifyPackedNode tmpls target fuel) kLen sumMask recScaled xCut
              childFuel256 nChildren xStart s5
      else none
    else none

/-- Top-level packed-stream tree verifier against a list of pre-verified `TmplSpec` records. -/
def verifyPackedSumFreeTree (tmpls : List TmplSpec) (target xStart : Nat)
    (packedTree : ChunkTree) : Bool :=
  let btree := buildTmplBTree treeFuel16 tmpls
  match verifyPackedNode btree target treeFuel16 0 1 0 xStart (initStream packedTree) with
  | some _ => true
  | none => false

/-- Sharded root-children verifier allowing a large root `BRANCH` to verify slices `[xLo, xHi)`
of root children in parallel threads and compose them cleanly. -/
def verifyRootSlice (tmpls : List TmplSpec) (target nChildren xLo xHi : Nat)
    (packedSlice : ChunkTree) : Bool :=
  let btree := buildTmplBTree treeFuel16 tmpls
  match verifyPackedChildren (verifyPackedNode btree target treeFuel16) 0 1 0 xHi
      childFuel256 nChildren xLo (initStream packedSlice) with
  | some _ => true
  | none => false

/-- Root tail-cutoff check (`x₁ ≥ xCut`) against `tmpls`. -/
def verifyRootTail (tmpls : List TmplSpec) (target xStart xCut : Nat)
    (packedTailW : ChunkTree) : Bool :=
  Nat.ble 1 xStart &&
  Nat.ble xStart xCut &&
  let btree := buildTmplBTree treeFuel16 tmpls
  match checkPackedLeafWitness btree (recipUpper xCut) 0 2 0 (xCut + 1) target
      (initStream packedTailW) with
  | some _ => true
  | none => false

end TruthMines.SumFreeSequenceReciprocalSum
