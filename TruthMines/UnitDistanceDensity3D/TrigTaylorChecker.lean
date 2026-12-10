/-!
# Computable Fixed-Point Trigonometric and Macro-Block Taylor Certificate Checker

Pure Lean 4 core (`Nat` / `Bool` / `List`, zero external imports, zero `Int` or `Decidable` proof
terms in kernel reduction) verifier for the 3D unit-distance-avoiding radial-derivative dual
certificate:

1. Exact Boolean quadric cut nonnegativity on `{0, 1}^m`, exact squared-distance cross-multiplication
   on shifted nonnegative integer point coordinates, and exact rational multiplier aggregation over
   common denominator `W_DEN = 10^14`.
2. Certified zero-frequency bound `H(0) ≥ 1`, near-origin Lipschitz bound on `(0, 1/4]`, and
   asymptotic tail bound on `[10432, ∞)`.
3. Certified `2^48`-scale square-root enclosures `rHi ≤ 2^48 r_k ≤ rHi + 1` and `2^36`-scale
   derivative weight enclosures `we0..we4`, `wo0..wo4`, `wr10Ub`.
4. Range-reduced `2^31`-scale `Nat` Horner `(sin, cos)` evaluator and degree-9 normalized
   macro-block Taylor polynomial verifier with dyadic Taylor-shift subdivision on `[-1, 1]`.
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity3D

/-- Common denominator `10^14` for rational dual multipliers `(B, a, b, y_j)`. -/
def W_DEN : Nat := 100000000000000

/-- High-precision angle scale `2^48`. -/
def B_HI : Nat := 281474976710656

/-- Square of `B_HI`, i.e. `2^96`. -/
def B_HI_SQ : Nat := 79228162514264337593543950336

/-- Polynomial weight and accumulator scale `2^36`. -/
def B_W : Nat := 68719476736

/-- Trigonometric Horner scale `2^31`. -/
def B_LO : Nat := 2147483648

/-- Scale ratio `B_HI / B_LO = 2^17`. -/
def HI_TO_LO : Nat := 131072

/-- Certified floor `⌊(π / 2) * 2^48⌋` (`PI_HALF_HI < (π / 2) * 2^48 < PI_HALF_HI + 1`). -/
def PI_HALF_HI : Nat := 442139859501777

/-- Half of `PI_HALF_HI` (`⌊PI_HALF_HI / 2⌋`). -/
def PI_FOURTH_HI : Nat := 221069929750888

/-- Dyadic grid denominator `64` for block midpoints `t0 = t0Num / 64` and half-widths `h = hNum / 64`. -/
def T_GRID : Nat := 64

/-- Asymptotic tail cutoff `T = 10432` (`T_TAIL_NUM = 10432 * 64 = 667648`). -/
def T_TAIL : Nat := 10432
def T_TAIL_NUM : Nat := 667648

/-- Sign-magnitude integer `(-1)^neg * mag` built purely from `Bool` and `Nat` primitives for fast
kernel reduction without `Int` typeclass or `Decidable` proof-term overhead. -/
structure SInt where
  neg : Bool
  mag : Nat

/-- Single upper-triangular entry `(i, j, ±cMag)` of a Boolean quadric cut, tagged with `radIdx`
(`0` for diagonal/zero distance, `k + 1` for entry `k` of the positive-radii table). -/
structure RawCutEntry where
  i : Nat
  j : Nat
  cPos : Bool
  cMag : Nat
  radIdx : Nat

/-- Shifted nonnegative integer-coordinate Boolean quadric cut with denominator `divisor` for
squared Euclidean distances and rational multiplier `weightNum / W_DEN`. -/
structure RawCut where
  arity : Nat
  divisor : Nat
  pts : List (Nat × Nat × Nat)
  weightNum : Nat
  entries : List RawCutEntry

/-- Positive radius record `r_k = √(r2Num / r2Den)` with certified `2^48` angle enclosure and
`2^36` derivative weight enclosures. -/
structure RadiusEntry where
  r2Num : Nat
  r2Den : Nat
  rHi : Nat
  dPos : Bool
  dMag : Nat
  we0 : Nat
  we1 : Nat
  we2 : Nat
  we3 : Nat
  we4 : Nat
  wo0 : Nat
  wo1 : Nat
  wo2 : Nat
  wo3 : Nat
  wo4 : Nat
  wr10Ub : Nat

/-- Prefix radius tier of size `keepCount` with certified tail and rounding error budgets. -/
structure TierSpec where
  keepCount : Nat
  remDrop : Nat
  prefWr10 : Nat
  delta0 : Nat
  delta1 : Nat
  delta2 : Nat
  delta3 : Nat
  delta4 : Nat
  delta5 : Nat
  delta6 : Nat
  delta7 : Nat
  delta8 : Nat
  delta9 : Nat

/-- Global scalar parameters of the dual certificate. -/
structure GlobalCertHeader where
  bBoundNum : Nat
  unitNum : Nat
  cosIsNeg : Bool
  cosAbsNum : Nat
  zNum : Nat
  bScaled : Nat
  zMinusBAbsScaled : Nat

/-- Single macro-block covering `[loNum / 64, (loNum + 2 * hNum) / 64]` with tier index `tierIdx`
and dyadic polynomial subdivision depth `subDepth ∈ {0..6}`. -/
structure MacroBlock where
  loNum : Nat
  hNum : Nat
  tierIdx : Nat
  subDepth : Nat

/-! ### Pure `Nat` and `SInt` arithmetic helpers -/

@[inline] def cdivNat (a b : Nat) : Nat :=
  Nat.div (Nat.add a (Nat.sub b 1)) b

@[inline] def natAbsDiff (a b : Nat) : Nat :=
  Nat.add (Nat.sub a b) (Nat.sub b a)

@[inline] def sZero : SInt := ⟨false, 0⟩

@[inline] def sOfNat (n : Nat) : SInt := ⟨false, n⟩

@[inline] def sSigned (pos : Bool) (n : Nat) : SInt := ⟨!pos, n⟩

@[inline] def sNeg (a : SInt) : SInt := ⟨!a.neg, a.mag⟩

@[inline] def sAdd (a b : SInt) : SInt :=
  if Bool.beq a.neg b.neg then ⟨a.neg, Nat.add a.mag b.mag⟩
  else if Nat.ble b.mag a.mag then ⟨a.neg, Nat.sub a.mag b.mag⟩
  else ⟨b.neg, Nat.sub b.mag a.mag⟩

@[inline] def sMul (a b : SInt) : SInt :=
  ⟨!(Bool.beq a.neg b.neg), Nat.mul a.mag b.mag⟩

@[inline] def sMulNat (a : SInt) (n : Nat) : SInt :=
  ⟨a.neg, Nat.mul a.mag n⟩

@[inline] def sTdivNat (a : SInt) (b : Nat) : SInt :=
  ⟨a.neg, Nat.div a.mag b⟩

@[inline] def sMinZero (a : SInt) : SInt :=
  if a.neg then a else ⟨false, 0⟩

@[inline] def sSubAbs (acc z : SInt) : SInt :=
  sAdd acc ⟨true, z.mag⟩

@[inline] def sGeNat (a : SInt) (target : Nat) : Bool :=
  if a.neg then Nat.beq target 0 && Nat.beq a.mag 0
  else Nat.ble target a.mag

def powNat (base : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => Nat.mul base (powNat base k)

def factNat : Nat → Nat
  | 0 => 1
  | k + 1 => Nat.mul (Nat.add k 1) (factNat k)

def listLenNat {α : Type} : List α → Nat → Nat
  | [], acc => acc
  | _ :: xs, acc => listLenNat xs (Nat.add acc 1)

def listNthNat {α : Type} : List α → Nat → Nat → Option α
  | [], _, _ => none
  | x :: xs, cur, target =>
    if Nat.beq cur target then some x else listNthNat xs (Nat.add cur 1) target

/-- Depth-10 binary radix trie (`0 .. 1023`) for `O(log N)` pure-`Nat` table lookup and weight
accumulation in `checkGlobalData`. -/
def TRIE_DEPTH : Nat := 10

inductive NatTrie (α : Type) where
  | empty : NatTrie α
  | leaf : α → NatTrie α
  | branch : NatTrie α → NatTrie α → NatTrie α

def trieGet {α : Type} : Nat → NatTrie α → Nat → Option α
  | 0, .leaf v, idx => if Nat.beq idx 0 then some v else none
  | 0, _, _ => none
  | d + 1, .branch l r, idx =>
    if Nat.beq (Nat.mod idx 2) 0 then trieGet d l (Nat.div idx 2)
    else trieGet d r (Nat.div idx 2)
  | _ + 1, _, _ => none

def trieSet {α : Type} : Nat → Nat → α → NatTrie α → NatTrie α
  | 0, idx, v, t => if Nat.beq idx 0 then .leaf v else t
  | d + 1, idx, v, t =>
    let l := match t with | .branch l _ => l | _ => .empty
    let r := match t with | .branch _ r => r | _ => .empty
    if Nat.beq (Nat.mod idx 2) 0 then .branch (trieSet d (Nat.div idx 2) v l) r
    else .branch l (trieSet d (Nat.div idx 2) v r)

def buildRadTrie : List RadiusEntry → Nat → NatTrie RadiusEntry → NatTrie RadiusEntry
  | [], _, t => t
  | r :: rs, idx, t => buildRadTrie rs (Nat.add idx 1) (trieSet TRIE_DEPTH idx r t)

/-! ### Cut & radius table verification -/

def sqDistNatPt (a b : Nat × Nat × Nat) : Nat :=
  let dx := natAbsDiff a.1 b.1
  let dy := natAbsDiff a.2.1 b.2.1
  let dz := natAbsDiff a.2.2 b.2.2
  Nat.add (Nat.mul dx dx) (Nat.add (Nat.mul dy dy) (Nat.mul dz dz))

def maskBit (mask idx : Nat) : Bool :=
  Nat.beq (Nat.mod (Nat.div mask (powNat 2 idx)) 2) 1

def checkCutMask (entries : List RawCutEntry) (mask : Nat) : Bool :=
  let rec loop : List RawCutEntry → Nat → Nat → Bool
    | [], posSum, negSum => Nat.ble negSum posSum
    | e :: es, posSum, negSum =>
      if maskBit mask e.i && maskBit mask e.j then
        if e.cPos then loop es (Nat.add posSum e.cMag) negSum
        else loop es posSum (Nat.add negSum e.cMag)
      else loop es posSum negSum
  loop entries 0 0

def checkAllMasks (entries : List RawCutEntry) : Nat → Bool
  | 0 => checkCutMask entries 0
  | m + 1 => checkCutMask entries (Nat.add m 1) && checkAllMasks entries m

def checkCutEntriesGeom (arity divisor : Nat) (pts : List (Nat × Nat × Nat))
    (radTrie : NatTrie RadiusEntry) : List RawCutEntry → Bool
  | [] => true
  | e :: es =>
    let okIdx := Nat.ble e.i e.j && Nat.ble (Nat.add e.j 1) arity
    let okGeom :=
      match listNthNat pts 0 e.i, listNthNat pts 0 e.j with
      | some pi, some pj =>
        let sqd := sqDistNatPt pi pj
        if Nat.beq e.radIdx 0 then Nat.beq sqd 0
        else
          match trieGet TRIE_DEPTH radTrie (Nat.sub e.radIdx 1) with
          | some r => Nat.beq (Nat.mul sqd r.r2Den) (Nat.mul divisor r.r2Num)
          | none => false
      | _, _ => false
    okIdx && okGeom && checkCutEntriesGeom arity divisor pts radTrie es

def checkSingleCut (radTrie : NatTrie RadiusEntry) (c : RawCut) : Bool :=
  Nat.ble 1 c.arity &&
  Nat.ble 1 c.divisor &&
  Nat.beq (listLenNat c.pts 0) c.arity &&
  checkAllMasks c.entries (Nat.sub (powNat 2 c.arity) 1) &&
  checkCutEntriesGeom c.arity c.divisor c.pts radTrie c.entries

def checkAllCuts (radTrie : NatTrie RadiusEntry) : List RawCut → Bool
  | [] => true
  | c :: cs => checkSingleCut radTrie c && checkAllCuts radTrie cs

def accumEntriesTrie (weightNum : Nat) :
    List RawCutEntry → NatTrie (Nat × Nat) → NatTrie (Nat × Nat)
  | [], acc => acc
  | e :: es, acc =>
    let (pOld, nOld) := match trieGet TRIE_DEPTH acc e.radIdx with
      | some p => p
      | none => (0, 0)
    let term := Nat.mul weightNum e.cMag
    let nextPair := if e.cPos then (Nat.add pOld term, nOld) else (pOld, Nat.add nOld term)
    accumEntriesTrie weightNum es (trieSet TRIE_DEPTH e.radIdx nextPair acc)

def buildAccTrie : List RawCut → NatTrie (Nat × Nat) → NatTrie (Nat × Nat)
  | [], acc => acc
  | c :: cs, acc => buildAccTrie cs (accumEntriesTrie c.weightNum c.entries acc)

def getAccAt (acc : NatTrie (Nat × Nat)) (radIdx : Nat) : Nat × Nat :=
  match trieGet TRIE_DEPTH acc radIdx with
  | some p => p
  | none => (0, 0)

def checkAggregationAtRadii (unitNum : Nat) (acc : NatTrie (Nat × Nat)) :
    Nat → List RadiusEntry → Bool
  | _, [] => true
  | idx, r :: rs =>
    let (cutPos, cutNeg) := getAccAt acc (Nat.add idx 1)
    let isUnit := Nat.beq r.r2Num r.r2Den
    let lhs := Nat.add (if isUnit then unitNum else 0) cutNeg
    let rhs := Nat.add cutPos (if r.dPos then r.dMag else 0)
    let okEq :=
      if r.dPos then Nat.beq lhs rhs
      else Nat.beq (Nat.add lhs r.dMag) cutPos
    okEq && checkAggregationAtRadii unitNum acc (Nat.add idx 1) rs

def checkEvenOddBounds (r2Num r2Den rHi dMag : Nat) :
    Nat → Nat → Nat → Bool
  | j, we, wo =>
    let numJ := powNat r2Num j
    let denJ := powNat r2Den j
    let lhsE := Nat.mul (Nat.mul (Nat.mul we W_DEN) denJ) (Nat.add rHi 1)
    let midE := Nat.mul (Nat.mul (Nat.mul B_W dMag) numJ) B_HI
    let rhsE := Nat.mul (Nat.mul (Nat.mul (Nat.add we 2) W_DEN) denJ) rHi
    let lhsO := Nat.mul (Nat.mul wo W_DEN) denJ
    let midO := Nat.mul (Nat.mul B_W dMag) numJ
    let rhsO := Nat.mul (Nat.mul (Nat.add wo 1) W_DEN) denJ
    Nat.ble lhsE midE && Nat.ble midE rhsE && Nat.ble lhsO midO && Nat.ble midO rhsO

def checkRadiusEntry (e : RadiusEntry) : Bool :=
  let rHi1 := Nat.add e.rHi 1
  let okPos := Nat.ble 1 e.r2Num && Nat.ble 1 e.r2Den && Nat.ble 1 e.rHi &&
    Nat.ble rHi1 (Nat.mul 2 B_HI)
  let lhsSq := Nat.mul (Nat.mul e.rHi e.rHi) e.r2Den
  let midSq := Nat.mul e.r2Num B_HI_SQ
  let rhsSq := Nat.mul (Nat.mul rHi1 rHi1) e.r2Den
  let okSq := Nat.ble lhsSq midSq && Nat.ble midSq rhsSq
  let ok0 := checkEvenOddBounds e.r2Num e.r2Den e.rHi e.dMag 0 e.we0 e.wo0
  let ok1 := checkEvenOddBounds e.r2Num e.r2Den e.rHi e.dMag 1 e.we1 e.wo1
  let ok2 := checkEvenOddBounds e.r2Num e.r2Den e.rHi e.dMag 2 e.we2 e.wo2
  let ok3 := checkEvenOddBounds e.r2Num e.r2Den e.rHi e.dMag 3 e.we3 e.wo3
  let ok4 := checkEvenOddBounds e.r2Num e.r2Den e.rHi e.dMag 4 e.we4 e.wo4
  let num5 := powNat e.r2Num 5
  let den5 := powNat e.r2Den 5
  let ok10 := Nat.ble (Nat.mul (Nat.mul (Nat.mul B_W e.dMag) num5) B_HI)
                      (Nat.mul (Nat.mul (Nat.mul e.wr10Ub W_DEN) den5) e.rHi)
  okPos && okSq && ok0 && ok1 && ok2 && ok3 && ok4 && ok10

def checkAllRadii : List RadiusEntry → Bool
  | [] => true
  | r :: rs => checkRadiusEntry r && checkAllRadii rs

def sumWe0Drop : List RadiusEntry → Nat
  | [] => 0
  | r :: rs => Nat.add (Nat.add r.we0 2) (sumWe0Drop rs)

def sumWe0DropAfter : List RadiusEntry → Nat → Nat
  | [], _ => 0
  | r :: rs, skip =>
    if Nat.beq skip 0 then Nat.add (Nat.add r.we0 2) (sumWe0Drop rs)
    else sumWe0DropAfter rs (Nat.sub skip 1)

def sumWr10Take : List RadiusEntry → Nat → Nat
  | [], _ => 0
  | r :: rs, rem =>
    if Nat.beq rem 0 then 0
    else Nat.add r.wr10Ub (sumWr10Take rs (Nat.sub rem 1))

def sumWeJTake (j : Nat) : List RadiusEntry → Nat → Nat
  | [], _ => 0
  | r :: rs, rem =>
    if Nat.beq rem 0 then 0
    else
      let v := match j with | 0 => r.we0 | 1 => r.we1 | 2 => r.we2 | 3 => r.we3 | _ => r.we4
      Nat.add (Nat.add v 2) (sumWeJTake j rs (Nat.sub rem 1))

def sumWoJTake (j : Nat) : List RadiusEntry → Nat → Nat
  | [], _ => 0
  | r :: rs, rem =>
    if Nat.beq rem 0 then 0
    else
      let v := match j with | 0 => r.wo0 | 1 => r.wo1 | 2 => r.wo2 | 3 => r.wo3 | _ => r.wo4
      Nat.add (Nat.add v 1) (sumWoJTake j rs (Nat.sub rem 1))

def checkTierSpec (nRads : Nat) (allRads : List RadiusEntry) (ts : TierSpec) : Bool :=
  let k := ts.keepCount
  Nat.ble k nRads &&
  Nat.beq ts.remDrop (sumWe0DropAfter allRads k) &&
  Nat.beq ts.prefWr10 (sumWr10Take allRads k) &&
  Nat.beq ts.delta0 (Nat.add (Nat.mul 3 k) (cdivNat (Nat.mul 5 (sumWeJTake 0 allRads k)) B_LO)) &&
  Nat.beq ts.delta1 (Nat.add (Nat.mul 2 k) (cdivNat (Nat.mul 5 (sumWoJTake 0 allRads k)) B_LO)) &&
  Nat.beq ts.delta2 (Nat.add (Nat.mul 3 k) (cdivNat (Nat.mul 5 (sumWeJTake 1 allRads k)) B_LO)) &&
  Nat.beq ts.delta3 (Nat.add (Nat.mul 2 k) (cdivNat (Nat.mul 5 (sumWoJTake 1 allRads k)) B_LO)) &&
  Nat.beq ts.delta4 (Nat.add (Nat.mul 3 k) (cdivNat (Nat.mul 5 (sumWeJTake 2 allRads k)) B_LO)) &&
  Nat.beq ts.delta5 (Nat.add (Nat.mul 2 k) (cdivNat (Nat.mul 5 (sumWoJTake 2 allRads k)) B_LO)) &&
  Nat.beq ts.delta6 (Nat.add (Nat.mul 3 k) (cdivNat (Nat.mul 5 (sumWeJTake 3 allRads k)) B_LO)) &&
  Nat.beq ts.delta7 (Nat.add (Nat.mul 2 k) (cdivNat (Nat.mul 5 (sumWoJTake 3 allRads k)) B_LO)) &&
  Nat.beq ts.delta8 (Nat.add (Nat.mul 3 k) (cdivNat (Nat.mul 5 (sumWeJTake 4 allRads k)) B_LO)) &&
  Nat.beq ts.delta9 (Nat.add (Nat.mul 2 k) (cdivNat (Nat.mul 5 (sumWoJTake 4 allRads k)) B_LO))

def checkAllTiers (nRads : Nat) (allRads : List RadiusEntry) : List TierSpec → Bool
  | [] => true
  | t :: ts => checkTierSpec nRads allRads t && checkAllTiers nRads allRads ts

def sumZeroRadiiPos : List RadiusEntry → Nat
  | [] => 0
  | r :: rs => Nat.add (if r.dPos then r.dMag else 0) (sumZeroRadiiPos rs)

def sumZeroRadiiNeg : List RadiusEntry → Nat
  | [] => 0
  | r :: rs => Nat.add (if r.dPos then 0 else r.dMag) (sumZeroRadiiNeg rs)

def sumOriginLipschitz : List RadiusEntry → Nat
  | [] => 0
  | r :: rs => Nat.add (Nat.mul r.dMag (Nat.add r.rHi 1)) (sumOriginLipschitz rs)

def countUnitRadii : List RadiusEntry → Nat
  | [] => 0
  | r :: rs => Nat.add (if Nat.beq r.r2Num r.r2Den then 1 else 0) (countUnitRadii rs)

/-- Master one-time check of the header, 96 Boolean cuts, 702 positive radii, `H(0) ≥ 1`,
`(0, 1/4]` near-origin Lipschitz positivity, `[10432, ∞)` asymptotic tail positivity, and
tier tables. -/
def checkGlobalData (hdr : GlobalCertHeader) (cuts : List RawCut)
    (rads : List RadiusEntry) (tiers : List TierSpec) : Bool :=
  let nRads := listLenNat rads 0
  let okLen := Nat.ble (Nat.add nRads 1) (powNat 2 TRIE_DEPTH)
  let radTrie := buildRadTrie rads 0 .empty
  let accTrie := buildAccTrie cuts .empty
  let (cutPos0, cutNeg0) := getAccAt accTrie 0
  let okZ := Nat.beq (Nat.add hdr.bBoundNum cutNeg0) (Nat.add hdr.zNum cutPos0)
  let okUnit := Nat.beq (countUnitRadii rads) 1
  let okAgg := checkAggregationAtRadii hdr.unitNum accTrie 0 rads
  let okCuts := checkAllCuts radTrie cuts
  let okRads := checkAllRadii rads
  let okTiers := checkAllTiers nRads rads tiers
  -- H(0) >= 1
  let pos0 := Nat.add hdr.zNum (Nat.add (if hdr.cosIsNeg then 0 else hdr.cosAbsNum) (sumZeroRadiiPos rads))
  let neg0 := Nat.add W_DEN (Nat.add (if hdr.cosIsNeg then hdr.cosAbsNum else 0) (sumZeroRadiiNeg rads))
  let okH0 := Nat.ble neg0 pos0
  -- Near-origin (0, 1/4]: cosAbsNum * B_HI + sum dMag * (rHi + 1) <= 4 * W_DEN * B_HI
  let okOrigin := Nat.ble (Nat.add (Nat.mul hdr.cosAbsNum B_HI) (sumOriginLipschitz rads))
                          (Nat.mul (Nat.mul 4 W_DEN) B_HI)
  -- Cosine bScaled enclosure
  let okBScaled := Nat.ble (Nat.mul hdr.bScaled W_DEN) (Nat.mul B_W hdr.cosAbsNum) &&
                   Nat.ble (Nat.mul B_W hdr.cosAbsNum) (Nat.mul (Nat.add hdr.bScaled 1) W_DEN)
  -- Tail [10432, inf)
  let okTail := Nat.ble hdr.cosAbsNum hdr.zNum &&
                Nat.ble (Nat.mul hdr.zMinusBAbsScaled W_DEN)
                        (Nat.mul B_W (Nat.sub hdr.zNum hdr.cosAbsNum)) &&
                Nat.ble (sumWe0Drop rads) (Nat.mul hdr.zMinusBAbsScaled T_TAIL)
  okLen && okZ && okUnit && okAgg && okCuts && okRads && okTiers && okH0 && okOrigin && okBScaled && okTail

/-! ### Fast `Nat` range-reduced `(sin, cos)` and Macro-Block Taylor polynomial verifier -/

structure SinCosVal where
  ok : Bool
  sinNeg : Bool
  sinMag : Nat
  cosNeg : Bool
  cosMag : Nat

def evalFromU (quad : Nat) (yNeg : Bool) (yAbs u : Nat) : SinCosVal :=
  if !(Nat.ble yAbs 1687000000) then ⟨false, false, 0, false, 0⟩ else
  let c4 := Nat.sub B_LO (Nat.div u 90)
  let c3 := Nat.sub B_LO (Nat.div (Nat.mul u c4) 120259084288)
  let c2 := Nat.sub B_LO (Nat.div (Nat.mul u c3) 64424509440)
  let c1 := Nat.sub B_LO (Nat.div (Nat.mul u c2) 25769803776)
  let c0 := Nat.sub B_LO (Nat.div (Nat.mul u c1) 4294967296)
  let s4 := Nat.sub B_LO (Nat.div u 110)
  let s3 := Nat.sub B_LO (Nat.div (Nat.mul u s4) 154618822656)
  let s2 := Nat.sub B_LO (Nat.div (Nat.mul u s3) 90194313216)
  let s1 := Nat.sub B_LO (Nat.div (Nat.mul u s2) 42949672960)
  let s0 := Nat.sub B_LO (Nat.div (Nat.mul u s1) 12884901888)
  let sVal := Nat.div (Nat.mul yAbs s0) B_LO
  match quad with
  | 0 => ⟨true, yNeg, sVal, false, c0⟩
  | 1 => ⟨true, false, c0, !yNeg, sVal⟩
  | 2 => ⟨true, !yNeg, sVal, true, c0⟩
  | _ => ⟨true, true, c0, yNeg, sVal⟩

def evalFromQ (xHi q qpi : Nat) : SinCosVal :=
  if !(Nat.ble q 7000) then ⟨false, false, 0, false, 0⟩ else
  let yNeg := !(Nat.ble qpi xHi)
  let yAbs := Nat.div (if yNeg then Nat.sub qpi xHi else Nat.sub xHi qpi) HI_TO_LO
  evalFromU (Nat.mod q 4) yNeg yAbs (Nat.div (Nat.mul yAbs yAbs) B_LO)

def evalSinCosNat (rHi t0Num : Nat) : SinCosVal :=
  let xHi := Nat.div (Nat.mul rHi t0Num) T_GRID
  let q := Nat.div (Nat.add xHi PI_FOURTH_HI) PI_HALF_HI
  evalFromQ xHi q (Nat.mul q PI_HALF_HI)

structure Poly10 where
  ok : Bool
  c0 : SInt
  c1 : SInt
  c2 : SInt
  c3 : SInt
  c4 : SInt
  c5 : SInt
  c6 : SInt
  c7 : SInt
  c8 : SInt
  c9 : SInt

def zeroPoly10 : Poly10 :=
  ⟨true, sZero, sZero, sZero, sZero, sZero, sZero, sZero, sZero, sZero, sZero⟩

def badPoly10 : Poly10 :=
  ⟨false, sZero, sZero, sZero, sZero, sZero, sZero, sZero, sZero, sZero, sZero⟩

def Poly10.coeff (p : Poly10) : Nat → SInt
  | 0 => p.c0 | 1 => p.c1 | 2 => p.c2 | 3 => p.c3 | 4 => p.c4
  | 5 => p.c5 | 6 => p.c6 | 7 => p.c7 | 8 => p.c8 | _ => p.c9

def TierSpec.delta (ts : TierSpec) : Nat → Nat
  | 0 => ts.delta0 | 1 => ts.delta1 | 2 => ts.delta2 | 3 => ts.delta3 | 4 => ts.delta4
  | 5 => ts.delta5 | 6 => ts.delta6 | 7 => ts.delta7 | 8 => ts.delta8 | _ => ts.delta9

def buildRadiusPoly (e : RadiusEntry) (sc : SinCosVal) : Poly10 :=
  if !sc.ok then badPoly10 else
  let ePos := Bool.beq e.dPos (!sc.sinNeg)
  let oPos := Bool.beq e.dPos (!sc.cosNeg)
  let sm := sc.sinMag
  let cm := sc.cosMag
  ⟨true,
    sSigned ePos    (Nat.div (Nat.mul sm e.we0) B_LO),
    sSigned oPos    (Nat.div (Nat.mul cm e.wo0) B_LO),
    sSigned (!ePos) (Nat.div (Nat.mul sm e.we1) B_LO),
    sSigned (!oPos) (Nat.div (Nat.mul cm e.wo1) B_LO),
    sSigned ePos    (Nat.div (Nat.mul sm e.we2) B_LO),
    sSigned oPos    (Nat.div (Nat.mul cm e.wo2) B_LO),
    sSigned (!ePos) (Nat.div (Nat.mul sm e.we3) B_LO),
    sSigned (!oPos) (Nat.div (Nat.mul cm e.wo3) B_LO),
    sSigned ePos    (Nat.div (Nat.mul sm e.we4) B_LO),
    sSigned oPos    (Nat.div (Nat.mul cm e.wo4) B_LO)⟩

def addPoly10 (a b : Poly10) : Poly10 :=
  ⟨a.ok && b.ok,
   sAdd a.c0 b.c0, sAdd a.c1 b.c1, sAdd a.c2 b.c2, sAdd a.c3 b.c3, sAdd a.c4 b.c4,
   sAdd a.c5 b.c5, sAdd a.c6 b.c6, sAdd a.c7 b.c7, sAdd a.c8 b.c8, sAdd a.c9 b.c9⟩

def sumRadiiPolyCount (t0Num : Nat) : List RadiusEntry → Nat → Poly10
  | [], _ => zeroPoly10
  | e :: es, rem =>
    if Nat.beq rem 0 then zeroPoly10
    else addPoly10 (buildRadiusPoly e (evalSinCosNat e.rHi t0Num))
                   (sumRadiiPolyCount t0Num es (Nat.sub rem 1))

/-- Exact closed-form Ruffini-Horner Taylor shift of a degree-9 polynomial
`R_0 + R_1 X + ... + R_9 X^9` to `X = c + σ`, returning `(Q_0, ..., Q_9)`. -/
def taylorShiftPoly10 (r : Poly10) (c : SInt) : Poly10 :=
  -- Pass 0
  let a8 := sAdd r.c8 (sMul c r.c9)
  let a7 := sAdd r.c7 (sMul c a8)
  let a6 := sAdd r.c6 (sMul c a7)
  let a5 := sAdd r.c5 (sMul c a6)
  let a4 := sAdd r.c4 (sMul c a5)
  let a3 := sAdd r.c3 (sMul c a4)
  let a2 := sAdd r.c2 (sMul c a3)
  let a1 := sAdd r.c1 (sMul c a2)
  let q0 := sAdd r.c0 (sMul c a1)
  -- Pass 1
  let b8 := sAdd a8 (sMul c r.c9)
  let b7 := sAdd a7 (sMul c b8)
  let b6 := sAdd a6 (sMul c b7)
  let b5 := sAdd a5 (sMul c b6)
  let b4 := sAdd a4 (sMul c b5)
  let b3 := sAdd a3 (sMul c b4)
  let b2 := sAdd a2 (sMul c b3)
  let q1 := sAdd a1 (sMul c b2)
  -- Pass 2
  let d8 := sAdd b8 (sMul c r.c9)
  let d7 := sAdd b7 (sMul c d8)
  let d6 := sAdd b6 (sMul c d7)
  let d5 := sAdd b5 (sMul c d6)
  let d4 := sAdd b4 (sMul c d5)
  let d3 := sAdd b3 (sMul c d4)
  let q2 := sAdd b2 (sMul c d3)
  -- Pass 3
  let e8 := sAdd d8 (sMul c r.c9)
  let e7 := sAdd d7 (sMul c e8)
  let e6 := sAdd d6 (sMul c e7)
  let e5 := sAdd d5 (sMul c e6)
  let e4 := sAdd d4 (sMul c e5)
  let q3 := sAdd d3 (sMul c e4)
  -- Pass 4
  let f8 := sAdd e8 (sMul c r.c9)
  let f7 := sAdd e7 (sMul c f8)
  let f6 := sAdd e6 (sMul c f7)
  let f5 := sAdd e5 (sMul c f6)
  let q4 := sAdd e4 (sMul c f5)
  -- Pass 5
  let g8 := sAdd f8 (sMul c r.c9)
  let g7 := sAdd f7 (sMul c g8)
  let g6 := sAdd f6 (sMul c g7)
  let q5 := sAdd f5 (sMul c g6)
  -- Pass 6
  let h8 := sAdd g8 (sMul c r.c9)
  let h7 := sAdd g7 (sMul c h8)
  let q6 := sAdd g6 (sMul c h7)
  -- Pass 7
  let i8 := sAdd h8 (sMul c r.c9)
  let q7 := sAdd h7 (sMul c i8)
  -- Pass 8
  let q8 := sAdd i8 (sMul c r.c9)
  ⟨true, q0, q1, q2, q3, q4, q5, q6, q7, q8, r.c9⟩

def polyLowerBoundUnit (q : Poly10) : SInt :=
  let v1 := sSubAbs q.c0 q.c1
  let v2 := sAdd v1 (sMinZero q.c2)
  let v3 := sSubAbs v2 q.c3
  let v4 := sAdd v3 (sMinZero q.c4)
  let v5 := sSubAbs v4 q.c5
  let v6 := sAdd v5 (sMinZero q.c6)
  let v7 := sSubAbs v6 q.c7
  let v8 := sAdd v7 (sMinZero q.c8)
  sSubAbs v8 q.c9

def checkSubdivCells (rScaled : Poly10) (nSub target : Nat) : Nat → Bool
  | 0 => true
  | k + 1 =>
    let ci : SInt := sAdd ⟨true, nSub⟩ ⟨false, Nat.add (Nat.mul 2 k) 1⟩
    let q := taylorShiftPoly10 rScaled ci
    sGeNat (polyLowerBoundUnit q) target && checkSubdivCells rScaled nSub target k

def buildBlockPolyAndErr (hdr : GlobalCertHeader) (rads : List RadiusEntry)
    (ts : TierSpec) (loNum hNum : Nat) : Poly10 × Nat :=
  let t0Num := Nat.add loNum hNum
  let aPoly := sumRadiiPolyCount t0Num rads ts.keepCount
  let sc0 := evalSinCosNat B_HI t0Num
  if !(aPoly.ok && sc0.ok) then (badPoly10, 0) else
  let bInt : SInt := sSigned (!hdr.cosIsNeg) hdr.bScaled
  let c0Int : SInt := sSigned (!sc0.cosNeg) sc0.cosMag
  let s0Int : SInt := sSigned (!sc0.sinNeg) sc0.sinMag
  let betaC : SInt := sTdivNat (sMul bInt c0Int) B_LO
  let betaS : SInt := sTdivNat (sMul bInt s0Int) B_LO
  let gam : Nat → SInt
    | 0 => betaC | 1 => sNeg betaS | 2 => sNeg betaC | 3 => betaS | 4 => betaC
    | 5 => sNeg betaS | 6 => sNeg betaC | 7 => betaS | 8 => betaC | _ => sNeg betaS
  let cosScaledUb := Nat.add hdr.bScaled 1
  let deltaBeta := Nat.add 2 (cdivNat (Nat.mul 5 cosScaledUb) B_LO)
  let lin0 : SInt := sOfNat (Nat.div (Nat.mul (Nat.mul B_W hdr.zNum) t0Num) (Nat.mul 64 W_DEN))
  let lin1 : SInt := sOfNat (Nat.div (Nat.mul (Nat.mul B_W hdr.zNum) hNum) (Nat.mul 64 W_DEN))
  let termCoeff (m : Nat) : SInt :=
    let hm := powNat hNum m
    let denM := Nat.mul (powNat 64 m) (factNat m)
    let radM := sTdivNat (sMulNat (aPoly.coeff m) hm) denM
    let cosM :=
      if Nat.beq m 0 then
        sTdivNat (sMulNat (gam 0) t0Num) 64
      else
        let denC := Nat.mul (powNat 64 (Nat.add m 1)) (factNat m)
        let numC := sAdd (sMulNat (gam m) t0Num) (sMulNat (gam (Nat.sub m 1)) (Nat.mul 64 m))
        sTdivNat (sMulNat numC hm) denC
    let linM := if Nat.beq m 0 then lin0 else if Nat.beq m 1 then lin1 else sZero
    sAdd (sAdd radM cosM) linM
  let termErr (m : Nat) : Nat :=
    let hm := powNat hNum m
    let denM := Nat.mul (powNat 64 m) (factNat m)
    let eRad := Nat.add (cdivNat (Nat.mul (ts.delta m) hm) denM) 1
    let eCos :=
      if Nat.beq m 0 then
        Nat.add (cdivNat (Nat.mul deltaBeta t0Num) 64) 1
      else
        let denC := Nat.mul (powNat 64 (Nat.add m 1)) (factNat m)
        Nat.add (cdivNat (Nat.mul (Nat.mul deltaBeta (Nat.add t0Num (Nat.mul 64 m))) hm) denC) 1
    Nat.add eRad eCos
  let pPoly : Poly10 :=
    ⟨true, termCoeff 0, termCoeff 1, termCoeff 2, termCoeff 3, termCoeff 4,
           termCoeff 5, termCoeff 6, termCoeff 7, termCoeff 8, termCoeff 9⟩
  let errCoeffs :=
    Nat.add 2
      (Nat.add (termErr 0) (Nat.add (termErr 1) (Nat.add (termErr 2) (Nat.add (termErr 3)
      (Nat.add (termErr 4) (Nat.add (termErr 5) (Nat.add (termErr 6) (Nat.add (termErr 7)
      (Nat.add (termErr 8) (termErr 9))))))))))
  let h10 := powNat hNum 10
  let fact10 := factNat 10
  let eTayRad := cdivNat (Nat.mul ts.prefWr10 h10) (Nat.mul (powNat 64 10) fact10)
  let eTayCos := cdivNat (Nat.mul (Nat.mul cosScaledUb (Nat.add 640 (Nat.add t0Num hNum))) h10)
                         (Nat.mul (powNat 64 11) fact10)
  let errTotal := Nat.add ts.remDrop (Nat.add eTayRad (Nat.add eTayCos errCoeffs))
  (pPoly, errTotal)

def checkMacroBlock (hdr : GlobalCertHeader) (rads : List RadiusEntry)
    (tiers : List TierSpec) (blk : MacroBlock) : Bool :=
  let hiNum := Nat.add blk.loNum (Nat.mul 2 blk.hNum)
  if !(Nat.ble 16 blk.loNum && Nat.ble 1 blk.hNum && Nat.ble hiNum T_TAIL_NUM &&
       Nat.ble blk.subDepth 6) then false
  else
    match listNthNat tiers 0 blk.tierIdx with
    | none => false
    | some ts =>
      let (pPoly, errTotal) := buildBlockPolyAndErr hdr rads ts blk.loNum blk.hNum
      if !pPoly.ok then false else
      let nSub := powNat 2 blk.subDepth
      let rScaled : Poly10 :=
        ⟨true,
          sMulNat pPoly.c0 (powNat nSub 9),
          sMulNat pPoly.c1 (powNat nSub 8),
          sMulNat pPoly.c2 (powNat nSub 7),
          sMulNat pPoly.c3 (powNat nSub 6),
          sMulNat pPoly.c4 (powNat nSub 5),
          sMulNat pPoly.c5 (powNat nSub 4),
          sMulNat pPoly.c6 (powNat nSub 3),
          sMulNat pPoly.c7 (powNat nSub 2),
          sMulNat pPoly.c8 nSub,
          pPoly.c9⟩
      let target : Nat := Nat.mul (powNat nSub 9) errTotal
      checkSubdivCells rScaled nSub target nSub

/-- Verifies a contiguous chain of macro-blocks covering `[startLo / 64, endHi / 64]`. -/
def checkBlockChain (hdr : GlobalCertHeader) (rads : List RadiusEntry)
    (tiers : List TierSpec) : Nat → Nat → List MacroBlock → Bool
  | curLo, endHi, [] => Nat.beq curLo endHi
  | curLo, endHi, b :: bs =>
    Nat.beq b.loNum curLo &&
    checkMacroBlock hdr rads tiers b &&
    checkBlockChain hdr rads tiers (Nat.add b.loNum (Nat.mul 2 b.hNum)) endHi bs

theorem checkBlockChain_append {hdr : GlobalCertHeader} {rads : List RadiusEntry}
    {tiers : List TierSpec} {a b c : Nat} {xs ys : List MacroBlock}
    (hx : checkBlockChain hdr rads tiers a b xs = true)
    (hy : checkBlockChain hdr rads tiers b c ys = true) :
    checkBlockChain hdr rads tiers a c (xs ++ ys) = true := by
  induction xs generalizing a with
  | nil =>
    simp only [checkBlockChain, Nat.beq_eq] at hx
    subst hx
    simpa using hy
  | cons blk rest ih =>
    simp only [checkBlockChain, Bool.and_eq_true] at hx
    rcases hx with ⟨⟨h1, h2⟩, h3⟩
    simp only [List.cons_append, checkBlockChain, Bool.and_eq_true]
    exact ⟨⟨h1, h2⟩, ih h3⟩

end TruthMines.UnitDistanceDensity3D
