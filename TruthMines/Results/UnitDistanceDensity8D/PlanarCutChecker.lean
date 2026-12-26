module

public import TruthMines.Core.Verification.KernelFixedPoint

/-!
# Shared Planar Hypermetric Cut Checker Primitives for `ℝ⁸`

Pure Lean 4 core (`Nat` / `Bool` / `List`, zero Mathlib imports) helpers for checking exact
rational radii, planar integer hypermetric cuts, and multiplier aggregation, reused from the
shared `TruthMines.Core.Verification.KernelFixedPoint` arithmetic layer.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.UnitDistanceDensity8D

export TruthMines.KernelFixedPoint (
  B_HI B_LO HI_TO_LO PI_HALF_HI PI_FOURTH_HI
  SInt cdivNat minNat
  sZero sOfNat sSigned sNeg sAdd sMul sMulNat sTdivNat sEq sGeNat
  listLenNat listNthNat
  SinCosVal evalFromU evalFromQ
)

/-- Specialize `evalSinCosNat` to the 8D/11D dyadic grid `T_GRID = 1024`. -/
def evalSinCosNat (rHi t0Num : Nat) : SinCosVal :=
  TruthMines.KernelFixedPoint.evalSinCosNat 1024 rHi t0Num

/-- Common denominator `10^12` for rational dual multipliers `(B, c11, c9, c7, c5, c3, w_C)`. -/
def W_DEN : Nat := 1000000000000

/-- Doubled denominator `2 * 10^12` clearing the `1 / 2` factor in `Q_{i,j} = b_i b_j / 2`. -/
def W2_DEN : Nat := 2000000000000

/-- Dyadic grid denominator `1024` (`2^10`) for interval endpoints and midpoints `t = tNum / 1024`. -/
def T_GRID : Nat := 1024

/-- Maximum admissible tail cutoff `2048` (`T_TAIL_MAX_NUM = 2048 * 1024 = 2097152`). -/
def T_TAIL_MAX : Nat := 2048
def T_TAIL_MAX_NUM : Nat := 2097152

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

/-- Complete global dual certificate parameters for `m₁(ℝ¹¹) ≤ bBoundNum / W_DEN`. -/
structure GlobalCert11D where
  bBoundNum : Nat
  c11 : SInt
  c9 : SInt
  c7 : SInt
  c5 : SInt
  c3 : SInt
  z0_2 : Nat
  mQuadUb : Nat
  mDecayC2 : Nat
  errG : Nat
  errL : Nat
  tTail : Nat
  cuts : List RawPlanarCut
  rads : List RationalRadius

/-! ### Global Certificate Verification (`checkGlobalCert11D`) -/

def checkRationalRadius (r : RationalRadius) : Bool :=
  Nat.ble 1 r.rNum &&
  Nat.ble 1 r.rDen &&
  Nat.ble 1 r.rHi &&
  Nat.ble (Nat.mul r.rHi r.rDen) (Nat.mul B_HI r.rNum) &&
  Nat.ble (Nat.mul B_HI r.rNum) (Nat.mul (Nat.add r.rHi 1) r.rDen)

def checkAllRadii11D : List RationalRadius → Bool
  | [] => true
  | r :: rs => checkRationalRadius r && checkAllRadii11D rs

def countUnitRadii11D : List RationalRadius → Nat
  | [] => 0
  | r :: rs => Nat.add (if Nat.beq r.rNum r.rDen then 1 else 0) (countUnitRadii11D rs)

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

def checkRadiiAggregation (c11_2 : SInt) (cuts : List RawPlanarCut) :
    Nat → List RationalRadius → Bool
  | _, [] => true
  | idx, r :: rs =>
    let base := if Nat.beq r.rNum r.rDen then c11_2 else sZero
    sEq (sAdd base (allCutsSumAt (Nat.add idx 1) cuts)) r.alpha &&
    checkRadiiAggregation c11_2 cuts (Nat.add idx 1) rs

def sumAlpha : List RationalRadius → SInt
  | [] => sZero
  | r :: rs => sAdd r.alpha (sumAlpha rs)

def sumAlphaMag : List RationalRadius → Nat
  | [] => 0
  | r :: rs => Nat.add r.alpha.mag (sumAlphaMag rs)


end TruthMines.Results.UnitDistanceDensity8D
