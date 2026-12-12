import TruthMines.Core.KernelFixedPoint

/-!
# Computable Fixed-Point Planar-Hypermetric and Bessel-Hankel Interval Checker for `ℝ¹⁸`

Zero-Mathlib Lean 4 verifier (importing only `TruthMines.Core.KernelFixedPoint`, using pure
`Nat` / `Bool` / `List` primitives) for the 20D unit-distance-avoiding dual certificate:

1. Exact rational planar coordinates `(x_i, y_i) / coordDen ∈ ℚ²` and exact rational pairwise
   Euclidean distances `rNum / rDen` checked by cross-multiplied integer equality.
2. Evaluates `(J₁, J₂, Ω₄, Ω₆, Ω₈, Ω₁₀, Ω₁₂, Ω₁₄, Ω₁₆, Ω₁₈)` across `(0, ∞)` at scale `B_EVAL = 2^37`
   by combining positive 14-step even/odd nested-ratio Horner series at scale `2^60` on `[0, 16)`
   with range-reduced `2^31`-scale `(sin, cos)` Horner evaluation lifted to `2^37` + Hankel `M = 3`
   WKB evaluation and exact algebraic Bessel recurrences on `[16, ∞)`.
3. Certifies zero-frequency normalization `H(0) ≥ 1`, near-origin `(0, 1]` positivity,
   contiguous dyadic midpoint Taylor verification across `[1, sTail²]` at grid resolution `1 / 65536`
   with decaying curvatures, and `[sTail², ∞)` asymptotic tail positivity.
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity20D

export TruthMines.KernelFixedPoint (
  B_HI B_LO HI_TO_LO PI_HALF_HI PI_FOURTH_HI
  SInt cdivNat minNat
  sZero sOfNat sSigned sNeg sAdd sMul sMulNat sTdivNat sEq sGeNat
  listLenNat listNthNat
  SinCosVal evalFromU evalFromQ evalSinCosNat
)

/-- Common denominator `10^12` for rational dual multipliers. -/
def W_DEN : Nat := 1000000000000

/-- Doubled denominator `2 * 10^12` clearing the `1 / 2` factor in `Q_{i,j} = b_i b_j / 2`. -/
def W2_DEN : Nat := 2000000000000

/-- Exact doubling relation between `W2_DEN` and `W_DEN`. -/
theorem w2_den_eq_two_mul_w_den : W2_DEN = 2 * W_DEN := rfl

/-- Dyadic grid denominator `65536` (`2^16`) for interval endpoints and midpoints `t = tNum / 65536`. -/
def T_GRID : Nat := 65536

/-- Maximum admissible tail cutoff `4096` (`T_TAIL_MAX_NUM = 4096 * 65536 = 268435456`). -/
def T_TAIL_MAX : Nat := 4096
def T_TAIL_MAX_NUM : Nat := 268435456

/-- Fixed-point evaluation scale `2^37 = 64 * B_LO` for all 20D Bessel and spherical profile evaluators. -/
def B_EVAL : Nat := 137438953472

/-- Exact scale multiplier `B_EVAL / B_LO = 64`. -/
def LO_TO_EVAL : Nat := 64

/-- High-precision internal scale `2^60` for positive even/odd Bessel series evaluation on `[0, 16)`. -/
def B_SER : Nat := 1152921504606846976

/-- Scale ratio `B_SER / B_EVAL = 2^23`. -/
def SER_TO_EVAL : Nat := 8388608

/-- Exact `2^48`-scaled Hankel amplitude numerator (`hankelAmp = HANKEL_AMP_HI / B_HI`). -/
def HANKEL_AMP_HI : Nat := 158805249889499

def j0EvenDens   : List Nat := [4, 144, 900, 3136, 8100, 17424, 33124, 57600, 93636, 144400, 213444, 304704, 422500, 571536]
def j0OddDens    : List Nat := [36, 400, 1764, 5184, 12100, 24336, 44100, 73984, 116964, 176400, 256036, 360000, 492804, 659344]
def om4EvenDens  : List Nat := [12, 240, 1260, 4032, 9900, 20592, 38220, 65280, 104652, 159600, 233772, 331200, 456300, 613872]
def om4OddDens   : List Nat := [72, 600, 2352, 6480, 14520, 28392, 50400, 83232, 129960, 194040, 279312, 390000, 530712, 706440]
def om6EvenDens  : List Nat := [24, 360, 1680, 5040, 11880, 24024, 43680, 73440, 116280, 175560, 255024, 358800, 491400, 657720]
def om6OddDens   : List Nat := [120, 840, 3024, 7920, 17160, 32760, 57120, 93024, 143640, 212520, 303600, 421200, 570024, 755160]
def om8EvenDens  : List Nat := [40, 504, 2160, 6160, 14040, 27720, 49504, 82080, 128520, 192280, 277200, 387504, 527800, 703080]
def om8OddDens   : List Nat := [180, 1120, 3780, 9504, 20020, 37440, 64260, 103360, 158004, 231840, 328900, 453600, 610740, 805504]
def om10EvenDens : List Nat := [60, 672, 2700, 7392, 16380, 31680, 55692, 91200, 141372, 209760, 300300, 417312, 565500, 749952]
def om10OddDens  : List Nat := [252, 1440, 4620, 11232, 23100, 42432, 71820, 114240, 173052, 252000, 355212, 487200, 652860, 857472]
def om12EvenDens : List Nat := [84, 864, 3300, 8736, 18900, 35904, 62244, 100800, 154836, 228000, 324324, 448224, 604500, 798336]
def om12OddDens  : List Nat := [336, 1800, 5544, 13104, 26400, 47736, 79800, 125664, 188784, 273000, 382536, 522000, 696384, 911064]
def om14EvenDens : List Nat := [112, 1080, 3960, 10192, 21600, 40392, 69160, 110880, 168912, 247000, 349272, 480240, 644800, 848232]
def om14OddDens  : List Nat := [432, 2200, 6552, 15120, 29920, 53352, 88200, 137632, 205200, 294840, 410872, 558000, 741312, 966280]
def om16EvenDens : List Nat := [144, 1320, 4680, 11760, 24480, 45144, 76440, 121440, 183600, 266760, 375144, 513360, 686400, 899640]
def om16OddDens  : List Nat := [540, 2640, 7644, 17280, 33660, 59280, 97020, 150144, 222300, 317520, 440220, 595200, 787644, 1023120]
def om18EvenDens : List Nat := [180, 1584, 5460, 13440, 27540, 50160, 84084, 132480, 198900, 287280, 401940, 547584, 729300, 952560]
def om20EvenDens : List Nat := [220, 1872, 6300, 15232, 30780, 55440, 92092, 144000, 214812, 308560, 429660, 582912, 773500, 1006992]
def om20OddDens  : List Nat := [792, 3640, 10080, 22032, 41800, 72072, 115920, 176800, 258552, 365400, 501952, 673200, 884520, 1141672]
def om18OddDens  : List Nat := [660, 3120, 8820, 19584, 37620, 65520, 106260, 163200, 240084, 341040, 470580, 633600, 835380, 1081584]

/-! ### Certificate Data Structures -/

structure RawPlanarCut where
  arity : Nat
  coordDen : Nat
  pts : List (SInt × SInt)
  bs : List SInt
  weightNum : Nat
  distIdxMat : List (List Nat)

structure RationalRadius where
  rNum : Nat
  rDen : Nat
  rHi : Nat
  alpha : SInt

structure GlobalCert20D where
  bBoundNum : Nat
  cTwenty : SInt
  cEighteen : SInt
  cSixteen : SInt
  cFourteen : SInt
  cTwelve : SInt
  cTen : SInt
  cEight : SInt
  cSix : SInt
  cFour : SInt
  cBesselTwo : SInt
  zZeroScaled : Nat
  mQuadUb : Nat
  errG : Nat
  errL : Nat
  sTail : Nat
  cuts : List RawPlanarCut
  rads : List RationalRadius

/-! ### Global Certificate Verification (`checkGlobalCert20D`) -/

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

def checkRadiiAggregation (cTwentyScaled : SInt) (cuts : List RawPlanarCut) :
    Nat → List RationalRadius → Bool
  | _, [] => true
  | idx, r :: rs =>
    let base := if Nat.beq r.rNum r.rDen then cTwentyScaled else sZero
    sEq (sAdd base (allCutsSumAt (Nat.add idx 1) cuts)) r.alpha &&
    checkRadiiAggregation cTwentyScaled cuts (Nat.add idx 1) rs

def sumAlpha : List RationalRadius → SInt
  | [] => sZero
  | r :: rs => sAdd r.alpha (sumAlpha rs)

def sumAlphaMag : List RationalRadius → Nat
  | [] => 0
  | r :: rs => Nat.add r.alpha.mag (sumAlphaMag rs)

def sumRadiiQuadUb20D : List RationalRadius → Nat
  | [] => 0
  | r :: rs =>
    Nat.add (cdivNat (Nat.mul r.alpha.mag (Nat.mul r.rNum r.rNum))
                     (Nat.mul 40 (Nat.mul r.rDen r.rDen)))
            (sumRadiiQuadUb20D rs)

def calcMQuadUb20D (cJ2Mag cFourMag cSixMag cEightMag cTenMag cTwelveMag cFourteenMag cSixteenMag cEighteenMag : Nat)
    (rads : List RationalRadius) : Nat :=
  Nat.add (cdivNat cJ2Mag 8)
    (Nat.add (cdivNat cFourMag 8)
      (Nat.add (cdivNat cSixMag 12)
        (Nat.add (cdivNat cEightMag 16)
          (Nat.add (cdivNat cTenMag 20)
            (Nat.add (cdivNat cTwelveMag 24)
              (Nat.add (cdivNat cFourteenMag 28)
                (Nat.add (cdivNat cSixteenMag 32)
                  (Nat.add (cdivNat cEighteenMag 36)
                    (sumRadiiQuadUb20D rads)))))))))

def sumRadiiTailUb20D (tTail : Nat) : List RationalRadius → Nat
  | [] => 0
  | r :: rs =>
    let pt := Nat.mul r.rNum tTail
    let q := r.rDen
    let term :=
      if Nat.ble (Nat.mul 4 q) pt then
        let q2 := Nat.mul q q
        let q4 := Nat.mul q2 q2
        let q9 := Nat.mul (Nat.mul q4 q4) q
        let pt2 := Nat.mul pt pt
        let pt4 := Nat.mul pt2 pt2
        let pt9 := Nat.mul (Nat.mul pt4 pt4) pt
        minNat r.alpha.mag (cdivNat (Nat.mul r.alpha.mag (Nat.mul 185794560 q9)) pt9)
      else r.alpha.mag
    Nat.add term (sumRadiiTailUb20D tTail rs)

def calcTailUb20D (cJ2Mag cFourMag cSixMag cEightMag cTenMag cTwelveMag cFourteenMag cSixteenMag cEighteenMag sTail : Nat)
    (rads : List RationalRadius) : Nat :=
  let tTail := Nat.mul sTail sTail
  let s3 := Nat.mul tTail sTail
  let s5 := Nat.mul (Nat.mul tTail tTail) sTail
  let t3 := Nat.mul (Nat.mul tTail tTail) tTail
  let t4 := Nat.mul t3 tTail
  let t5 := Nat.mul t4 tTail
  let t6 := Nat.mul t5 tTail
  let t7 := Nat.mul t6 tTail
  let t8 := Nat.mul t7 tTail
  Nat.add (cdivNat cJ2Mag sTail)
    (Nat.add (cdivNat (Nat.mul 2 cFourMag) s3)
      (Nat.add (cdivNat (Nat.mul 8 cSixMag) s5)
        (Nat.add (cdivNat (Nat.mul 24 cEightMag) t3)
          (Nat.add (cdivNat (Nat.mul 384 cTenMag) t4)
            (Nat.add (cdivNat (Nat.mul 3840 cTwelveMag) t5)
              (Nat.add (cdivNat (Nat.mul 46080 cFourteenMag) t6)
                (Nat.add (cdivNat (Nat.mul 645120 cSixteenMag) t7)
                  (Nat.add (cdivNat (Nat.mul 10321920 cEighteenMag) t8)
                    (sumRadiiTailUb20D tTail rads)))))))))

def checkGlobalCert20D (cert : GlobalCert20D) : Bool :=
  let cTwentyScaled := sMulNat cert.cTwenty 2
  let cEighteenScaled := sMulNat cert.cEighteen 2
  let cSixteenScaled := sMulNat cert.cSixteen 2
  let cFourteenScaled := sMulNat cert.cFourteen 2
  let cTwelveScaled := sMulNat cert.cTwelve 2
  let cTenScaled := sMulNat cert.cTen 2
  let cEightScaled := sMulNat cert.cEight 2
  let cSixScaled := sMulNat cert.cSix 2
  let cFourScaled := sMulNat cert.cFour 2
  let cJ2Scaled := sMulNat cert.cBesselTwo 2
  let sMag := sumAlphaMag cert.rads
  let gZero :=
    sAdd (sOfNat cert.zZeroScaled)
      (sAdd cEighteenScaled
        (sAdd cSixteenScaled
        (sAdd cFourteenScaled
          (sAdd cTwelveScaled
            (sAdd cTenScaled
              (sAdd cEightScaled
                (sAdd cSixScaled
                  (sAdd cFourScaled (sumAlpha cert.rads)))))))))
  Nat.ble 4 cert.sTail &&
  Nat.ble (Nat.mul cert.sTail cert.sTail) T_TAIL_MAX &&
  checkAllRadii cert.rads &&
  Nat.beq (countUnitRadii cert.rads) 1 &&
  checkAllPlanarCuts cert.rads cert.cuts &&
  sEq (sAdd (sOfNat (Nat.mul 2 cert.bBoundNum)) (allCutsSumAt 0 cert.cuts))
      (sOfNat cert.zZeroScaled) &&
  checkRadiiAggregation cTwentyScaled cert.cuts 0 cert.rads &&
  sGeNat gZero W2_DEN &&
  Nat.ble (calcMQuadUb20D cJ2Scaled.mag cFourScaled.mag cSixScaled.mag cEightScaled.mag
            cTenScaled.mag cTwelveScaled.mag cFourteenScaled.mag cSixteenScaled.mag cEighteenScaled.mag cert.rads)
          cert.mQuadUb &&
  Nat.ble cert.mQuadUb W2_DEN &&
  Nat.ble (Nat.add (Nat.mul 56000 cJ2Scaled.mag)
            (Nat.add (Nat.mul 680 cFourScaled.mag)
              (Nat.add (Nat.mul 250 cSixScaled.mag)
                (Nat.add (Nat.mul 100 cEightScaled.mag)
                  (Nat.add (Nat.mul 80 cTenScaled.mag)
                    (Nat.add (Nat.mul 70 cTwelveScaled.mag)
                      (Nat.add (Nat.mul 80 cFourteenScaled.mag)
                        (Nat.add (Nat.mul 100 cSixteenScaled.mag)
                          (Nat.add (Nat.mul 132 cEighteenScaled.mag)
                                   (Nat.mul 250 sMag))))))))))
          cert.errG &&
  Nat.ble (Nat.add (Nat.mul 43200000 cJ2Scaled.mag)
            (Nat.add (Nat.mul 112000 cFourScaled.mag)
              (Nat.add (Nat.mul 3720 cSixScaled.mag)
                (Nat.add (Nat.mul 2100 cEightScaled.mag)
                  (Nat.add (Nat.mul 1440 cTenScaled.mag)
                    (Nat.add (Nat.mul 1500 cTwelveScaled.mag)
                      (Nat.add (Nat.mul 1800 cFourteenScaled.mag)
                        (Nat.add (Nat.mul 2520 cSixteenScaled.mag)
                          (Nat.add (Nat.mul 3712 cEighteenScaled.mag)
                                   (Nat.mul 6876 sMag))))))))))
          cert.errL &&
  Nat.ble (calcTailUb20D cJ2Scaled.mag cFourScaled.mag cSixScaled.mag cEightScaled.mag
            cTenScaled.mag cTwelveScaled.mag cFourteenScaled.mag cSixteenScaled.mag cEighteenScaled.mag
            cert.sTail cert.rads)
          cert.zZeroScaled

/-! ### Bessel & Spherical Profile Fixed-Point Evaluators at Scale `B_EVAL = 2^37` -/

def evalPosHorner (w : Nat) : List Nat → Nat
  | [] => B_SER
  | d :: ds =>
    let acc := evalPosHorner w ds
    Nat.add B_SER (Nat.div (Nat.mul w acc) (Nat.mul d B_SER))

def evalSeriesUW (nuPlus1 : Nat) (evenDens oddDens : List Nat) (u w : Nat) : SInt :=
  let ev := evalPosHorner w evenDens
  let od := Nat.div (Nat.mul u (evalPosHorner w oddDens)) (Nat.mul nuPlus1 B_SER)
  if Nat.ble od ev then sOfNat (Nat.div (Nat.sub ev od) SER_TO_EVAL)
  else ⟨true, Nat.div (Nat.sub od ev) SER_TO_EVAL⟩

def evalHankelLarge20D (rHi t0Num n dy : Nat) :
    Bool × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt :=
  let sc := evalSinCosNat T_GRID rHi t0Num
  if !sc.ok then (false, sZero, sZero, sZero, sZero, sZero, sZero, sZero, sZero, sZero, sZero, sZero) else
  let sVal := sMulNat (sSigned (!sc.sinNeg) sc.sinMag) LO_TO_EVAL
  let cVal := sMulNat (sSigned (!sc.cosNeg) sc.cosMag) LO_TO_EVAL
  let invY := Nat.div (Nat.mul B_EVAL dy) n
  let invY2 := Nat.div (Nat.mul invY invY) B_EVAL
  let invY3 := Nat.div (Nat.mul invY2 invY) B_EVAL
  let invY4 := Nat.div (Nat.mul invY2 invY2) B_EVAL
  let invY5 := Nat.div (Nat.mul invY4 invY) B_EVAL
  let invSqrtY := Nat.sqrt (Nat.div (Nat.mul (Nat.mul B_EVAL B_EVAL) dy) n)
  let p1 := sAdd (sOfNat (Nat.add B_EVAL (Nat.div (Nat.mul 15 invY2) 128)))
                 (sNeg (sOfNat (Nat.div (Nat.mul 4725 invY4) 32768)))
  let q1 := sAdd (sOfNat (Nat.add (Nat.div (Nat.mul 3 invY) 8)
                                  (Nat.div (Nat.mul 72765 invY5) 262144)))
                 (sNeg (sOfNat (Nat.div (Nat.mul 105 invY3) 1024)))
  let p2 := sAdd (sOfNat (Nat.add B_EVAL (Nat.div (Nat.mul 10395 invY4) 32768)))
                 (sNeg (sOfNat (Nat.div (Nat.mul 105 invY2) 128)))
  let q2 := sAdd (sOfNat (Nat.add (Nat.div (Nat.mul 15 invY) 8)
                                  (Nat.div (Nat.mul 315 invY3) 1024)))
                 (sNeg (sOfNat (Nat.div (Nat.mul 135135 invY5) 262144)))
  let h1Inner := sAdd (sMul (sAdd (sNeg p1) q1) cVal) (sMul (sAdd p1 q1) sVal)
  let h2Inner := sAdd (sMul (sAdd (sNeg p2) (sNeg q2)) cVal) (sMul (sAdd (sNeg p2) q2) sVal)
  let h1 := sTdivNat (sMulNat h1Inner HANKEL_AMP_HI) (Nat.mul B_HI B_EVAL)
  let h2 := sTdivNat (sMulNat h2Inner HANKEL_AMP_HI) (Nat.mul B_HI B_EVAL)
  let j1 := sTdivNat (sMulNat h1 invSqrtY) B_EVAL
  let j2 := sTdivNat (sMulNat h2 invSqrtY) B_EVAL
  let om4 := sTdivNat (sMulNat h1 (Nat.mul 2 (Nat.mul invY invSqrtY))) (Nat.mul B_EVAL B_EVAL)
  let om6 := sTdivNat (sMulNat h2 (Nat.mul 8 (Nat.mul invY2 invSqrtY))) (Nat.mul B_EVAL B_EVAL)
  let om8 := sTdivNat (sMulNat (sAdd om6 (sNeg om4)) (Nat.mul 24 invY2)) B_EVAL
  let om10 := sTdivNat (sMulNat (sAdd om8 (sNeg om6)) (Nat.mul 48 invY2)) B_EVAL
  let om12 := sTdivNat (sMulNat (sAdd om10 (sNeg om8)) (Nat.mul 80 invY2)) B_EVAL
  let om14 := sTdivNat (sMulNat (sAdd om12 (sNeg om10)) (Nat.mul 120 invY2)) B_EVAL
  let om16 := sTdivNat (sMulNat (sAdd om14 (sNeg om12)) (Nat.mul 168 invY2)) B_EVAL
  let om18 := sTdivNat (sMulNat (sAdd om16 (sNeg om14)) (Nat.mul 224 invY2)) B_EVAL
  let om20 := sTdivNat (sMulNat (sAdd om18 (sNeg om16)) (Nat.mul 288 invY2)) B_EVAL
  (true, j1, j2, om4, om6, om8, om10, om12, om14, om16, om18, om20)

def evalUnitBessel20D (t0Num : Nat) :
    Bool × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt :=
  if !(Nat.ble (Nat.mul 16 T_GRID) t0Num) then
    let u := Nat.div (Nat.mul B_SER (Nat.mul t0Num t0Num)) (Nat.mul 4 (Nat.mul T_GRID T_GRID))
    let w := Nat.div (Nat.mul u u) B_SER
    let j0 := evalSeriesUW 1 j0EvenDens j0OddDens u w
    let om4 := evalSeriesUW 2 om4EvenDens om4OddDens u w
    let om6 := evalSeriesUW 3 om6EvenDens om6OddDens u w
    let om8 := evalSeriesUW 4 om8EvenDens om8OddDens u w
    let om10 := evalSeriesUW 5 om10EvenDens om10OddDens u w
    let om12 := evalSeriesUW 6 om12EvenDens om12OddDens u w
    let om14 := evalSeriesUW 7 om14EvenDens om14OddDens u w
    let om16 := evalSeriesUW 8 om16EvenDens om16OddDens u w
    let om18 := evalSeriesUW 9 om18EvenDens om18OddDens u w
    let j1 := sTdivNat (sMulNat om4 t0Num) (Nat.mul 2 T_GRID)
    (true, j1, sAdd om4 (sNeg j0), om4, om6, om8, om10, om12, om14, om16, om18)
  else
    let (ok, j1, j2, om4, om6, om8, om10, om12, om14, om16, om18, _) := evalHankelLarge20D B_HI t0Num t0Num T_GRID
    (ok, j1, j2, om4, om6, om8, om10, om12, om14, om16, om18)

/-- Certified `2^37`-scale evaluation of `(Ω₁₈(r * t₀), Ω₂₀(r * t₀))` for `r = rNum / rDen`. -/
def evalOm18Om20Nat (rNum rDen rHi t0Num : Nat) : Bool × SInt × SInt :=
  let n := Nat.mul rNum t0Num
  let dy := Nat.mul T_GRID rDen
  if !(Nat.ble (Nat.mul 16 dy) n) then
    let u := Nat.div (Nat.mul B_SER (Nat.mul n n)) (Nat.mul 4 (Nat.mul dy dy))
    let w := Nat.div (Nat.mul u u) B_SER
    let om18 := evalSeriesUW 9 om18EvenDens om18OddDens u w
    let om20 := evalSeriesUW 10 om20EvenDens om20OddDens u w
    (true, om18, om20)
  else
    let (ok, _, _, _, _, _, _, _, _, _, om18, om20) := evalHankelLarge20D rHi t0Num n dy
    (ok, om18, om20)

/-! ### Midpoint Taylor Verifier (`checkMidpointAt20D`, `checkBandChain20D`) -/

def accumRadiiMidpoint20D (t0Num tLoNum : Nat) :
    List RationalRadius → SInt → SInt → Nat → Nat → Bool × SInt × SInt × Nat × Nat
  | [], gAcc, lAcc, constAcc, decayAcc => (true, gAcc, lAcc, constAcc, decayAcc)
  | r :: rs, gAcc, lAcc, constAcc, decayAcc =>
    let (ok, om18, om20) := evalOm18Om20Nat r.rNum r.rDen r.rHi t0Num
    if !ok then (false, sZero, sZero, 0, 0) else
    let gNext := sAdd gAcc (sMul r.alpha om20)
    let lNext := sAdd lAcc (sMul (sMulNat r.alpha 18) (sAdd om18 (sNeg om20)))
    if Nat.ble (Nat.mul (Nat.mul 16 T_GRID) r.rDen) (Nat.mul r.rNum tLoNum) then
      accumRadiiMidpoint20D t0Num tLoNum rs gNext lNext constAcc
        (Nat.add decayAcc (Nat.mul 2 r.alpha.mag))
    else
      let rCurv := cdivNat (Nat.mul r.alpha.mag (Nat.mul r.rNum r.rNum))
                           (Nat.mul 4 (Nat.mul r.rDen r.rDen))
      accumRadiiMidpoint20D t0Num tLoNum rs gNext lNext (Nat.add constAcc rCurv) decayAcc

def checkMidpointAt20D (cert : GlobalCert20D) (t0Num hNum : Nat) : Bool :=
  let tTail := Nat.mul cert.sTail cert.sTail
  if !(Nat.ble 1 hNum && Nat.ble (Nat.add T_GRID hNum) t0Num &&
       Nat.ble (Nat.add t0Num hNum) (Nat.mul tTail T_GRID)) then false
  else
    let tLoNum := Nat.sub t0Num hNum
    let sLo := Nat.sqrt (Nat.div tLoNum T_GRID)
    let (uOk, j1Val, j2Val, om4Val, om6Val, om8Val, om10Val, om12Val, om14Val, om16Val, om18Val) :=
      evalUnitBessel20D t0Num
    if !uOk then false else
    let cJ2Scaled := sMulNat cert.cBesselTwo 2
    let cFourScaled := sMulNat cert.cFour 2
    let cSixScaled := sMulNat cert.cSix 2
    let cEightScaled := sMulNat cert.cEight 2
    let cTenScaled := sMulNat cert.cTen 2
    let cTwelveScaled := sMulNat cert.cTwelve 2
    let cFourteenScaled := sMulNat cert.cFourteen 2
    let cSixteenScaled := sMulNat cert.cSixteen 2
    let cEighteenScaled := sMulNat cert.cEighteen 2
    let gInit := sAdd (sOfNat (Nat.mul cert.zZeroScaled B_EVAL))
                   (sAdd (sMul cJ2Scaled j2Val)
                     (sAdd (sMul cFourScaled om4Val)
                       (sAdd (sMul cSixScaled om6Val)
                         (sAdd (sMul cEightScaled om8Val)
                           (sAdd (sMul cTenScaled om10Val)
                             (sAdd (sMul cTwelveScaled om12Val)
                               (sAdd (sMul cFourteenScaled om14Val)
                                 (sAdd (sMul cSixteenScaled om16Val)
                                       (sMul cEighteenScaled om18Val)))))))))
    let tj1 := sTdivNat (sMulNat j1Val t0Num) T_GRID
    let lJ2 := sAdd tj1 (sNeg (sMulNat j2Val 2))
    let lInit := sAdd (sMul cJ2Scaled lJ2)
                   (sAdd (sMul (sNeg (sMulNat cFourScaled 2)) j2Val)
                     (sAdd (sMul (sMulNat cSixScaled 4) (sAdd om4Val (sNeg om6Val)))
                       (sAdd (sMul (sMulNat cEightScaled 6) (sAdd om6Val (sNeg om8Val)))
                         (sAdd (sMul (sMulNat cTenScaled 8) (sAdd om8Val (sNeg om10Val)))
                           (sAdd (sMul (sMulNat cTwelveScaled 10) (sAdd om10Val (sNeg om12Val)))
                             (sAdd (sMul (sMulNat cFourteenScaled 12) (sAdd om12Val (sNeg om14Val)))
                               (sAdd (sMul (sMulNat cSixteenScaled 14) (sAdd om14Val (sNeg om16Val)))
                                     (sMul (sMulNat cEighteenScaled 16) (sAdd om16Val (sNeg om18Val))))))))))
    let j2Curv :=
      if Nat.ble (Nat.mul 4 T_GRID) tLoNum then
        cdivNat (Nat.mul 5 cJ2Scaled.mag) (Nat.mul 8 sLo)
      else cdivNat cJ2Scaled.mag 2
    let om4Curv :=
      if Nat.ble (Nat.mul 4 T_GRID) tLoNum then
        cdivNat (Nat.mul (Nat.mul T_GRID cFourScaled.mag) (Nat.add tLoNum (Nat.mul 3 T_GRID)))
                (Nat.mul sLo (Nat.mul tLoNum tLoNum))
      else cdivNat cFourScaled.mag 8
    let initConst :=
      Nat.add j2Curv
        (if Nat.ble (Nat.mul 16 T_GRID) tLoNum then 0
         else Nat.add (cdivNat cSixScaled.mag 4)
                (Nat.add (cdivNat cEightScaled.mag 4)
                  (Nat.add (cdivNat cTenScaled.mag 4)
                    (Nat.add (cdivNat cTwelveScaled.mag 4)
                      (Nat.add (cdivNat cFourteenScaled.mag 4)
                        (Nat.add (cdivNat cSixteenScaled.mag 4)
                                 (cdivNat cEighteenScaled.mag 4)))))))
    let initDecay :=
      if Nat.ble (Nat.mul 16 T_GRID) tLoNum then
        Nat.add (Nat.mul 2 cSixScaled.mag)
          (Nat.add cEightScaled.mag
            (Nat.add cTenScaled.mag
              (Nat.add cTwelveScaled.mag
                (Nat.add (Nat.mul 2 cFourteenScaled.mag)
                  (Nat.add (Nat.mul 2 cSixteenScaled.mag)
                           (Nat.mul 2 cEighteenScaled.mag))))))
      else 0
    let (radsOk, gApp, lApp, constCurv, decayCurv) :=
      accumRadiiMidpoint20D t0Num tLoNum cert.rads gInit lInit initConst initDecay
    if !radsOk || gApp.neg then false else
    let mEff := Nat.add om4Curv
      (Nat.add constCurv
        (cdivNat (Nat.mul (Nat.mul T_GRID T_GRID) decayCurv) (Nat.mul tLoNum tLoNum)))
    let quadTerm := cdivNat
      (Nat.mul (Nat.mul (Nat.mul (Nat.mul B_EVAL t0Num) mEff) hNum) hNum)
      (Nat.mul T_GRID T_GRID)
    let rhs := Nat.add (Nat.mul t0Num cert.errG)
                 (Nat.add (Nat.mul hNum (Nat.add lApp.mag cert.errL)) quadTerm)
    Nat.ble rhs (Nat.mul t0Num gApp.mag)

def checkBandChain20D (cert : GlobalCert20D) : Nat → Nat → List Nat → Bool
  | cur, targetEnd, [] => Nat.beq cur targetEnd
  | cur, targetEnd, h :: hs =>
    Nat.ble T_GRID cur &&
    checkMidpointAt20D cert (Nat.add cur h) h &&
    checkBandChain20D cert (Nat.add cur (Nat.mul 2 h)) targetEnd hs

end TruthMines.UnitDistanceDensity20D
