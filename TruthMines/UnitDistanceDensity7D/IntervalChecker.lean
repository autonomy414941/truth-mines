/-!
# Computable Fixed-Point Planar-Hypermetric and Second-Order Taylor Interval Checker for `ℝ⁷`

Pure Lean 4 core (`Nat` / `Bool` / `List`, zero external imports, zero `Int` or `Decidable` proof
terms in kernel reduction) verifier for the 7D unit-distance-avoiding dual certificate:

1. Exact rational planar coordinates `(x_i, y_i) / coordDen ∈ ℚ²` and exact rational pairwise
   Euclidean distances `rNum / rDen` checked by cross-multiplied integer equality
   `(dx² + dy²) * rDen² = coordDen² * rNum²`.
2. Exact aggregation of `(B, c7, c5, c3)` (`cCos = 0`) and planar hypermetric weights at scale
   `W2_DEN = 2 * 10^12`, zero-frequency normalization `H(0) ≥ 1`, near-origin `(0, 1]` quadratic
   positivity, and asymptotic tail `[tTail, ∞)` positivity.
3. Range-reduced `2^31`-scale `Nat` Horner `(sin, cos)` evaluator (`evalSinCosNat`), degree-10
   small-argument (`0 < y < 2`) `Nat` Horner evaluators for `omega5` and `omega7` avoiding `1 / y⁵`
   cancellation, exact-rational algebraic evaluation for `y ≥ 2`, and contiguous dyadic midpoint
   Taylor verification across `[1, tTail]`.
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity7D

/-- Common denominator `10^12` for rational dual multipliers `(B, c7, c5, c3, w_C)`. -/
def W_DEN : Nat := 1000000000000

/-- Doubled denominator `2 * 10^12` clearing the `1 / 2` factor in `Q_{i,j} = b_i b_j / 2`. -/
def W2_DEN : Nat := 2000000000000

/-- High-precision angle scale `2^48`. -/
def B_HI : Nat := 281474976710656

/-- Fixed-point trigonometric and Bessel Horner scale `2^31`. -/
def B_LO : Nat := 2147483648

/-- Scale ratio `B_HI / B_LO = 2^17`. -/
def HI_TO_LO : Nat := 131072

/-- Certified floor `⌊(π / 2) * 2^48⌋` (`PI_HALF_HI < (π / 2) * 2^48 < PI_HALF_HI + 1`). -/
def PI_HALF_HI : Nat := 442139859501777

/-- Half of `PI_HALF_HI` (`⌊PI_HALF_HI / 2⌋`). -/
def PI_FOURTH_HI : Nat := 221069929750888

/-- Dyadic grid denominator `1024` (`2^10`) for interval endpoints and midpoints `t = tNum / 1024`. -/
def T_GRID : Nat := 1024

/-- Maximum admissible tail cutoff `512` (`T_TAIL_MAX_NUM = 512 * 1024 = 524288`). -/
def T_TAIL_MAX : Nat := 512
def T_TAIL_MAX_NUM : Nat := 524288

/-- Sign-magnitude integer `(-1)^neg * mag` built purely from `Bool` and `Nat` primitives for fast
kernel reduction without `Int` typeclass or `Decidable` proof-term overhead. -/
structure SInt where
  neg : Bool
  mag : Nat

@[inline] def cdivNat (a b : Nat) : Nat :=
  Nat.div (Nat.add a (Nat.sub b 1)) b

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

@[inline] def sEq (a b : SInt) : Bool :=
  (Nat.beq a.mag 0 && Nat.beq b.mag 0) ||
  (Bool.beq a.neg b.neg && Nat.beq a.mag b.mag)

@[inline] def sGeNat (a : SInt) (target : Nat) : Bool :=
  if a.neg then Nat.beq target 0 && Nat.beq a.mag 0
  else Nat.ble target a.mag

def listLenNat {α : Type} : List α → Nat → Nat
  | [], acc => acc
  | _ :: xs, acc => listLenNat xs (Nat.add acc 1)

def listNthNat {α : Type} : List α → Nat → Nat → Option α
  | [], _, _ => none
  | x :: xs, cur, target =>
    if Nat.beq cur target then some x else listNthNat xs (Nat.add cur 1) target

/-! ### Certificate Data Structures -/

/-- Exact rational planar integer hypermetric cut with common coordinate denominator `coordDen`,
planar coordinates `pts : List (SInt × SInt)`, integer hypermetric weights `bs : List SInt`,
nonnegative dual multiplier `weightNum / W_DEN`, and `arity × arity` radius-index matrix
`distIdxMat` (`0` for zero distance, `k + 1` for entry `k` of `rads`). -/
structure RawPlanarCut where
  arity : Nat
  coordDen : Nat
  pts : List (SInt × SInt)
  bs : List SInt
  weightNum : Nat
  distIdxMat : List (List Nat)

/-- Positive rational radius `r_k = rNum / rDen` with certified `2^48`-scale floor `rHi` and
exact `W2_DEN`-scaled aggregated multiplier `alpha`. -/
structure RationalRadius where
  rNum : Nat
  rDen : Nat
  rHi : Nat
  alpha : SInt

/-- Complete global dual certificate parameters for `m₁(ℝ⁷) ≤ bBoundNum / W_DEN`. -/
structure GlobalCert7D where
  bBoundNum : Nat
  c7 : SInt
  c5 : SInt
  c3 : SInt
  z0_2 : Nat
  mQuadUb : Nat
  errG : Nat
  errL : Nat
  tTail : Nat
  cuts : List RawPlanarCut
  rads : List RationalRadius

/-! ### Global Certificate Verification (`checkGlobalCert7D`) -/

def checkRationalRadius (r : RationalRadius) : Bool :=
  Nat.ble 1 r.rNum &&
  Nat.ble 1 r.rDen &&
  Nat.ble 1 r.rHi &&
  Nat.ble (Nat.mul r.rHi r.rDen) (Nat.mul B_HI r.rNum) &&
  Nat.ble (Nat.mul B_HI r.rNum) (Nat.mul (Nat.add r.rHi 1) r.rDen)

def checkAllRadii7D : List RationalRadius → Bool
  | [] => true
  | r :: rs => checkRationalRadius r && checkAllRadii7D rs

def countUnitRadii7D : List RationalRadius → Nat
  | [] => 0
  | r :: rs => Nat.add (if Nat.beq r.rNum r.rDen then 1 else 0) (countUnitRadii7D rs)

def checkCutPairDist (coordDen : Nat) (pi : SInt × SInt) (pj : SInt × SInt)
    (rIdx : Nat) (rads : List RationalRadius) : Bool :=
  let dx := (sAdd pj.1 (sNeg pi.1)).mag
  let dy := (sAdd pj.2 (sNeg pi.2)).mag
  let sqd := Nat.add (Nat.mul dx dx) (Nat.mul dy dy)
  if Nat.beq rIdx 0 then Nat.beq sqd 0
  else
    match listNthNat rads 0 (Nat.sub rIdx 1) with
    | some r =>
      Nat.beq (Nat.mul sqd (Nat.mul r.rDen r.rDen))
              (Nat.mul (Nat.mul coordDen coordDen) (Nat.mul r.rNum r.rNum))
    | none => false

def checkCutRowGeom (coordDen : Nat) (pi : SInt × SInt) (rads : List RationalRadius) :
    List (SInt × SInt) → List Nat → Bool
  | [], [] => true
  | pj :: pRest, rIdx :: idxRest =>
    checkCutPairDist coordDen pi pj rIdx rads &&
    checkCutRowGeom coordDen pi rads pRest idxRest
  | _, _ => false

def checkCutMatGeom (coordDen : Nat) (allPts : List (SInt × SInt)) (rads : List RationalRadius) :
    List (SInt × SInt) → List (List Nat) → Bool
  | [], [] => true
  | pi :: pRest, row :: mRest =>
    checkCutRowGeom coordDen pi rads allPts row &&
    checkCutMatGeom coordDen allPts rads pRest mRest
  | _, _ => false

def checkSinglePlanarCut (rads : List RationalRadius) (c : RawPlanarCut) : Bool :=
  Nat.ble 1 c.coordDen &&
  Nat.beq (listLenNat c.pts 0) c.arity &&
  Nat.beq (listLenNat c.bs 0) c.arity &&
  Nat.beq (listLenNat c.distIdxMat 0) c.arity &&
  checkCutMatGeom c.coordDen c.pts rads c.pts c.distIdxMat

def checkAllPlanarCuts (rads : List RationalRadius) : List RawPlanarCut → Bool
  | [] => true
  | c :: cs => checkSinglePlanarCut rads c && checkAllPlanarCuts rads cs

@[inline] def twoCoeffSInt (i j : Nat) (bi bj : SInt) : SInt :=
  if Nat.beq i j then sAdd (sMul bi bi) (sNeg bi)
  else sMul bi bj

def cutRowSum (weightNum i : Nat) (bi : SInt) (targetIdx : Nat) :
    Nat → List SInt → List Nat → SInt
  | _, [], _ => sZero
  | _, _, [] => sZero
  | j, bj :: bRest, rIdx :: rRest =>
    let rest := cutRowSum weightNum i bi targetIdx (Nat.add j 1) bRest rRest
    if Nat.beq rIdx targetIdx then
      sAdd (sNeg (sMulNat (twoCoeffSInt i j bi bj) weightNum)) rest
    else rest

def cutMatSum (weightNum : Nat) (allBs : List SInt) (targetIdx : Nat) :
    Nat → List SInt → List (List Nat) → SInt
  | _, [], _ => sZero
  | _, _, [] => sZero
  | i, bi :: bRest, row :: mRest =>
    sAdd (cutRowSum weightNum i bi targetIdx 0 allBs row)
         (cutMatSum weightNum allBs targetIdx (Nat.add i 1) bRest mRest)

def allCutsSumAt (targetIdx : Nat) : List RawPlanarCut → SInt
  | [] => sZero
  | c :: cs =>
    sAdd (cutMatSum c.weightNum c.bs targetIdx 0 c.bs c.distIdxMat)
         (allCutsSumAt targetIdx cs)

def checkRadiiAggregation (c7_2 : SInt) (cuts : List RawPlanarCut) :
    Nat → List RationalRadius → Bool
  | _, [] => true
  | idx, r :: rs =>
    let base := if Nat.beq r.rNum r.rDen then c7_2 else sZero
    sEq (sAdd base (allCutsSumAt (Nat.add idx 1) cuts)) r.alpha &&
    checkRadiiAggregation c7_2 cuts (Nat.add idx 1) rs

def sumAlpha : List RationalRadius → SInt
  | [] => sZero
  | r :: rs => sAdd r.alpha (sumAlpha rs)

def sumAlphaMag : List RationalRadius → Nat
  | [] => 0
  | r :: rs => Nat.add r.alpha.mag (sumAlphaMag rs)

def sumRadiiQuadUb : List RationalRadius → Nat
  | [] => 0
  | r :: rs =>
    Nat.add (cdivNat (Nat.mul r.alpha.mag (Nat.mul r.rNum r.rNum))
                     (Nat.mul 14 (Nat.mul r.rDen r.rDen)))
            (sumRadiiQuadUb rs)

def calcMQuadUb (c3Mag c5Mag : Nat) (rads : List RationalRadius) : Nat :=
  Nat.add (cdivNat c3Mag 6) (Nat.add (cdivNat c5Mag 10) (sumRadiiQuadUb rads))

def sumRadiiTailUb (tTail : Nat) : List RationalRadius → Nat
  | [] => 0
  | r :: rs =>
    let pt := Nat.mul r.rNum tTail
    let q := r.rDen
    let q2 := Nat.mul q q
    let q3 := Nat.mul q2 q
    let poly := Nat.add (Nat.mul pt pt) (Nat.add (Nat.mul 3 (Nat.mul pt q)) (Nat.mul 3 q2))
    let num := Nat.mul r.alpha.mag (Nat.mul (Nat.mul 15 q3) poly)
    let pt2 := Nat.mul pt pt
    let den := Nat.mul (Nat.mul pt2 pt2) pt
    Nat.add (cdivNat num den) (sumRadiiTailUb tTail rs)

def calcTailUb (c3Mag c5Mag tTail : Nat) (rads : List RationalRadius) : Nat :=
  let t3 := Nat.mul (Nat.mul tTail tTail) tTail
  Nat.add (cdivNat c3Mag tTail)
    (Nat.add (cdivNat (Nat.mul c5Mag (Nat.mul 3 (Nat.add tTail 1))) t3)
             (sumRadiiTailUb tTail rads))

/-- Master one-time check of the 7D rational planar hypermetric certificate:
rational cut distances, radial aggregation (`cCos = 0`), `H(0) ≥ 1`, near-origin `(0, 1]`
positivity, midpoint error budgets `(errG, errL)`, and `[tTail, ∞)` asymptotic tail positivity. -/
def checkGlobalCert7D (cert : GlobalCert7D) : Bool :=
  let c7_2 := sMulNat cert.c7 2
  let c5_2 := sMulNat cert.c5 2
  let c3_2 := sMulNat cert.c3 2
  let okTailRange := Nat.ble 1 cert.tTail && Nat.ble cert.tTail T_TAIL_MAX
  let okRads := checkAllRadii7D cert.rads && Nat.beq (countUnitRadii7D cert.rads) 1
  let okCuts := checkAllPlanarCuts cert.rads cert.cuts
  let okZ0 := sEq (sAdd (sOfNat (Nat.mul 2 cert.bBoundNum)) (allCutsSumAt 0 cert.cuts))
                  (sOfNat cert.z0_2)
  let okAgg := checkRadiiAggregation c7_2 cert.cuts 0 cert.rads
  let g0 := sAdd (sOfNat cert.z0_2) (sAdd c3_2 (sAdd c5_2 (sumAlpha cert.rads)))
  let okH0 := sGeNat g0 W2_DEN
  let okQuad := Nat.ble (calcMQuadUb c3_2.mag c5_2.mag cert.rads) cert.mQuadUb &&
                Nat.ble cert.mQuadUb W2_DEN
  let sumAMag := sumAlphaMag cert.rads
  let okErrG := Nat.ble (Nat.add (Nat.mul 6 c3_2.mag)
                          (Nat.add (Nat.mul 290 c5_2.mag) (Nat.mul 90 sumAMag))) cert.errG
  let okErrL := Nat.ble (Nat.add (Nat.mul 11 c3_2.mag)
                          (Nat.add (Nat.mul 888 c5_2.mag) (Nat.mul 1900 sumAMag))) cert.errL
  let okTail := Nat.ble (calcTailUb c3_2.mag c5_2.mag cert.tTail cert.rads) cert.z0_2
  okTailRange && okRads && okCuts && okZ0 && okAgg && okH0 && okQuad && okErrG && okErrL && okTail

/-! ### Fixed-Point Trigonometric, Spherical-Bessel, and Midpoint Interval Verifier -/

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

/-- Degree-10 `Nat` Horner evaluation of `(B_LO * omega5 y, B_LO * omega7 y)` for `0 ≤ y < 2`
using `u = ⌊B_LO * y²⌋ ≤ 4 * B_LO` (`188978561024 = 88 * B_LO`, `115964116992 = 54 * B_LO`,
`60129542144 = 28 * B_LO`, `21474836480 = 10 * B_LO`, `223338299392 = 104 * B_LO`,
`141733920768 = 66 * B_LO`, `77309411328 = 36 * B_LO`, `30064771072 = 14 * B_LO`). -/
def evalOm5Om7SmallFromU (u : Nat) : SInt × SInt :=
  let p4 := Nat.sub B_LO (Nat.div u 130)
  let p3 := Nat.sub B_LO (Nat.div (Nat.mul u p4) 188978561024)
  let p2 := Nat.sub B_LO (Nat.div (Nat.mul u p3) 115964116992)
  let p1 := Nat.sub B_LO (Nat.div (Nat.mul u p2) 60129542144)
  let om5 := Nat.sub B_LO (Nat.div (Nat.mul u p1) 21474836480)
  let q4 := Nat.sub B_LO (Nat.div u 150)
  let q3 := Nat.sub B_LO (Nat.div (Nat.mul u q4) 223338299392)
  let q2 := Nat.sub B_LO (Nat.div (Nat.mul u q3) 141733920768)
  let q1 := Nat.sub B_LO (Nat.div (Nat.mul u q2) 77309411328)
  let om7 := Nat.sub B_LO (Nat.div (Nat.mul u q1) 30064771072)
  (sOfNat om5, sOfNat om7)

/-- Certified `2^31`-scale evaluation of `(omega5(r * t0), omega7(r * t0))` for exact rational
radius `r = rNum / rDen` and midpoint `t0 = t0Num / 1024`: uses `evalOm5Om7SmallFromU` when
`y = r * t0 < 2` (`rNum * t0Num < 2 * 1024 * rDen`) and `evalSinCosNat` with exact rational
Bessel recurrence coefficients when `y ≥ 2`. -/
def evalOm5Om7Nat (rNum rDen rHi t0Num : Nat) : Bool × SInt × SInt :=
  let n := Nat.mul rNum t0Num
  let dy := Nat.mul T_GRID rDen
  if !(Nat.ble (Nat.mul 2 dy) n) then
    let u := Nat.div (Nat.mul B_LO (Nat.mul n n)) (Nat.mul dy dy)
    let (om5, om7) := evalOm5Om7SmallFromU u
    (true, om5, om7)
  else
    let sc := evalSinCosNat rHi t0Num
    if !sc.ok then (false, sZero, sZero) else
    let sVal := sSigned (!sc.sinNeg) sc.sinMag
    let cVal := sSigned (!sc.cosNeg) sc.cosMag
    let dy2 := Nat.mul dy dy
    let dy3 := Nat.mul dy2 dy
    let n2 := Nat.mul n n
    let n3 := Nat.mul n2 n
    let n5 := Nat.mul n3 n2
    let inner5 := sAdd (sMulNat sVal dy) (sNeg (sMulNat cVal n))
    let om5 := sTdivNat (sMulNat inner5 (Nat.mul 3 dy2)) n3
    let inner7 := sAdd (sNeg (sMulNat sVal (Nat.sub n2 (Nat.mul 3 dy2))))
                       (sNeg (sMulNat cVal (Nat.mul 3 (Nat.mul n dy))))
    let om7 := sTdivNat (sMulNat inner7 (Nat.mul 15 dy3)) n5
    (true, om5, om7)

def accumRadiiMidpoint (t0Num : Nat) :
    List RationalRadius → SInt → SInt → Bool × SInt × SInt
  | [], gAcc, lAcc => (true, gAcc, lAcc)
  | r :: rs, gAcc, lAcc =>
    let (ok, om5, om7) := evalOm5Om7Nat r.rNum r.rDen r.rHi t0Num
    if !ok then (false, sZero, sZero) else
    let gNext := sAdd gAcc (sMul r.alpha om7)
    let lNext := sAdd lAcc (sMul (sMulNat r.alpha 5) (sAdd om5 (sNeg om7)))
    accumRadiiMidpoint t0Num rs gNext lNext

/-- Verifies `0 ≤ dualProfile ... t` on `[(t0Num - hNum) / 1024, (t0Num + hNum) / 1024]`. -/
def checkMidpointAt (cert : GlobalCert7D) (t0Num hNum : Nat) : Bool :=
  if !(Nat.ble 1 hNum && Nat.ble T_GRID t0Num &&
       Nat.ble (Nat.add t0Num hNum) (Nat.mul cert.tTail T_GRID)) then false
  else
    let sc1 := evalSinCosNat B_HI t0Num
    if !sc1.ok then false else
    let s1 := sSigned (!sc1.sinNeg) sc1.sinMag
    let c1 := sSigned (!sc1.cosNeg) sc1.cosMag
    let sinc1 := sTdivNat (sMulNat s1 T_GRID) t0Num
    let (om5Ok, om5_1, _) := evalOm5Om7Nat 1 1 B_HI t0Num
    if !om5Ok then false else
    let c3_2 := sMulNat cert.c3 2
    let c5_2 := sMulNat cert.c5 2
    let gInit := sAdd (sOfNat (Nat.mul cert.z0_2 B_LO))
                      (sAdd (sMul c3_2 sinc1) (sMul c5_2 om5_1))
    let lInit := sAdd (sMul c3_2 (sAdd c1 (sNeg sinc1)))
                      (sMul (sMulNat c5_2 3) (sAdd sinc1 (sNeg om5_1)))
    let (radsOk, gApp, lApp) := accumRadiiMidpoint t0Num cert.rads gInit lInit
    if !radsOk || gApp.neg then false else
    let quadTerm := cdivNat
      (Nat.mul (Nat.mul (Nat.mul (Nat.mul B_LO t0Num) cert.mQuadUb) hNum) hNum)
      (Nat.mul T_GRID T_GRID)
    let rhs := Nat.add (Nat.mul t0Num cert.errG)
                 (Nat.add (Nat.mul hNum (Nat.add lApp.mag cert.errL)) quadTerm)
    Nat.ble rhs (Nat.mul t0Num gApp.mag)

/-- Verifies a contiguous sequence of half-widths `hs` covering `[cur / 1024, targetEnd / 1024]`. -/
def checkBandChain (cert : GlobalCert7D) : Nat → Nat → List Nat → Bool
  | cur, targetEnd, [] => Nat.beq cur targetEnd
  | cur, targetEnd, h :: hs =>
    Nat.ble T_GRID cur &&
    checkMidpointAt cert (Nat.add cur h) h &&
    checkBandChain cert (Nat.add cur (Nat.mul 2 h)) targetEnd hs

end TruthMines.UnitDistanceDensity7D
