module

public import TruthMines.Core.Verification.KernelFixedPoint

/-!
# Dimension-Generic Pure-Kernel Spherical Bessel & Radial Dual LP Checker

Zero-Mathlib Lean 4 core (importing only `TruthMines.Core.Verification.KernelFixedPoint`, using pure
`Nat` / `Bool` / `List` primitives) shared across spherical Bessel and radial dual LP
certificates:

1. **High-precision scale constants**: `W_DEN = 10^13`, `W2_DEN = 2 * 10^13`,
   `B_EVAL = 2^40`, `B_SER = 2^136`, `SER_TO_EVAL = 2^96`, `HANKEL_AMP_HI = ⌊√(1/π) * 2^48⌋`.
2. **Dimension-generic positive Horner series evaluator**: `omEvenDensFrom`, `omOddDensFrom`,
   `evalPosHorner`, `evalSeriesUW`, and `Nat` error envelope helpers `rphUbNat`, `errUbNat`.
3. **Shared radial dual LP certificate primitives and checkers**: `RationalRadius`, `RawPlanarCut`,
   `checkRationalRadius`, `checkAllRadii`, `countUnitRadii`, `checkCutPairDist`,
   `checkCutRowGeom`, `checkCutMatGeom`, `checkSinglePlanarCut`, `checkAllPlanarCuts`,
   `twoCoeffSInt`, `cutRowSum`, `cutMatSum`, `allCutsSumAt`, `checkRadiiAggregation`, `sumAlpha`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Verification.SphericalBesselChecker

open TruthMines.Core.Verification.KernelFixedPoint

/-! ### High-Precision Fixed-Point Scale Constants -/

/-- Common denominator `10^13` for rational dual multipliers. -/
def W_DEN : Nat := 10000000000000

/-- Doubled denominator `2 * 10^13` clearing the `1 / 2` factor in `Q_{i,j} = b_i b_j / 2`. -/
def W2_DEN : Nat := 20000000000000

/-- Fixed-point evaluation scale `2^40 = 512 * B_LO`. -/
def B_EVAL : Nat := 1099511627776

/-- High-precision internal scale `2^136` for positive even/odd Bessel series evaluation. -/
def B_SER : Nat := 87112285931760246646623899502532662132736

/-- Scale ratio `B_SER / B_EVAL = 2^96`. -/
def SER_TO_EVAL : Nat := 79228162514264337593543950336

/-- Exact `2^48`-scaled Hankel amplitude numerator (`⌊√(1 / π) * 2^48⌋`). -/
def HANKEL_AMP_HI : Nat := 158805249889499

/-! ### Dimension-Generic Positive Horner Series Evaluator -/

/-- Recursive nested-ratio denominator generator for the even branch of `sphericalOmega d`. -/
def omEvenDensFrom (d : Nat) : Nat → Nat → List Nat
  | _, 0 => []
  | m, n + 1 =>
    ((2 * m + 1) * (2 * m + 2) * (4 * m + d) * (4 * m + 2 + d)) :: omEvenDensFrom d (m + 1) n

/-- Recursive nested-ratio denominator generator for the odd branch of `sphericalOmega d`. -/
def omOddDensFrom (d : Nat) : Nat → Nat → List Nat
  | _, 0 => []
  | m, n + 1 =>
    ((2 * m + 2) * (2 * m + 3) * (4 * m + 2 + d) * (4 * m + 4 + d)) :: omOddDensFrom d (m + 1) n

/-- Positive Horner evaluation of `1 + (w / d₀) * (1 + (w / d₁) * ...)` at scale `B_SER`. -/
def evalPosHorner (w : Nat) : List Nat → Nat
  | [] => B_SER
  | d :: ds =>
    let acc := evalPosHorner w ds
    Nat.add B_SER (Nat.div (Nat.mul w acc) (Nat.mul d B_SER))

/-- Combines even and odd positive Horner branches `ev - (u / nuPlus1) * od` scaled to `B_EVAL`. -/
def evalSeriesUW (nuPlus1 : Nat) (evenDens oddDens : List Nat) (u w : Nat) : SInt :=
  let ev := evalPosHorner w evenDens
  let od := Nat.div (Nat.mul u (evalPosHorner w oddDens)) (Nat.mul nuPlus1 B_SER)
  if Nat.ble od ev then sOfNat (Nat.div (Nat.sub ev od) SER_TO_EVAL)
  else ⟨true, Nat.div (Nat.sub od ev) SER_TO_EVAL⟩

/-- Fast pure-`Nat` ceiling envelope on `realPosHorner ζMax ds`. -/
def rphUbNat (ζMax : Nat) : List Nat → Nat
  | [] => 1
  | d :: ds => Nat.add 1 (cdivNat (Nat.mul ζMax (rphUbNat ζMax ds)) d)

/-- Fast pure-`Nat` ceiling envelope on `errPosHorner ζMax hwErr ds`. -/
def errUbNat (ζMax hwErr : Nat) : List Nat → Nat
  | [] => 0
  | d :: ds =>
    Nat.add 1
      (cdivNat
        (Nat.add (Nat.mul hwErr (rphUbNat ζMax ds)) (Nat.mul ζMax (errUbNat ζMax hwErr ds))) d)

/-! ### Shared LP Certificate Data Structures and Checkers -/

/-- Rational radius `r = rNum / rDen` with precomputed `2^48`-scale floor `rHi` and `W2_DEN`-scaled
multiplier `alpha`. -/
structure RationalRadius where
  rNum : Nat
  rDen : Nat
  rHi : Nat
  alpha : SInt

/-- Exact integer-grid planar hypermetric cut record (`pts` scaled by `1 / coordDen`, `weightNum`
scaled by `1 / W_DEN`). -/
structure RawPlanarCut where
  arity : Nat
  coordDen : Nat
  pts : List (SInt × SInt)
  bs : List SInt
  weightNum : Nat
  distIdxMat : List (List Nat)

def checkRationalRadius (r : RationalRadius) : Bool :=
  Nat.ble 1 r.rNum &&
  Nat.ble 1 r.rDen &&
  Nat.ble 1 r.rHi &&
  Nat.ble (Nat.mul r.rHi r.rDen) (Nat.mul B_HI r.rNum) &&
  Nat.ble (Nat.mul B_HI r.rNum) (Nat.mul (Nat.add r.rHi 1) r.rDen)

def checkAllRadii : List RationalRadius → Bool
  | [] => true
  | r :: rs => checkRationalRadius r && checkAllRadii rs

def countUnitRadii : List RationalRadius → Nat
  | [] => 0
  | r :: rs => Nat.add (if Nat.beq r.rNum r.rDen then 1 else 0) (countUnitRadii rs)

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
    checkCutPairDist coordDen pi pj rIdx rads && checkCutRowGeom coordDen pi rads pRest idxRest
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
  | j, bj :: bRest, rIdx :: idxRest =>
    let rest := cutRowSum weightNum i bi targetIdx (Nat.add j 1) bRest idxRest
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

def checkRadiiAggregation (cUnitScaled : SInt) (cuts : List RawPlanarCut) :
    Nat → List RationalRadius → Bool
  | _, [] => true
  | idx, r :: rs =>
    let base := if Nat.beq r.rNum r.rDen then cUnitScaled else sZero
    let expected := sAdd base (allCutsSumAt (Nat.add idx 1) cuts)
    sEq expected r.alpha && checkRadiiAggregation cUnitScaled cuts (Nat.add idx 1) rs

def sumAlpha : List RationalRadius → SInt
  | [] => sZero
  | r :: rs => sAdd r.alpha (sumAlpha rs)

end TruthMines.Core.Verification.SphericalBesselChecker
