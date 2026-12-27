import TruthMines.Results.UnitDistanceDensity6D.BesselFixedPoint
import TruthMines.Core.Verification.KernelFixedPoint

/-!
# Computable Fixed-Point Planar-Hypermetric and Bessel-Hankel Interval Checker for `ℝ¹⁸`

Zero-Mathlib Lean 4 verifier (importing only `TruthMines.Core.Verification.KernelFixedPoint`, using pure
`Nat` / `Bool` / `List` primitives) for the 18D unit-distance-avoiding dual certificate:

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

namespace TruthMines.UnitDistanceDensity18D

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

/-- Fixed-point evaluation scale `2^37 = 64 * B_LO` for all 18D Bessel and spherical profile evaluators. -/
def B_EVAL : Nat := 137438953472

/-- Exact scale multiplier `B_EVAL / B_LO = 64`. -/
def LO_TO_EVAL : Nat := 64

export TruthMines.BesselFixedPoint (
  B_SER HANKEL_AMP_HI evalPosHorner
  j0EvenDens j0OddDens om4EvenDens om4OddDens om6EvenDens om6OddDens om8EvenDens om8OddDens
)
def SER_TO_EVAL : Nat := 8388608

def om10EvenDens : List Nat := [60, 672, 2700, 7392, 16380, 31680, 55692, 91200, 141372, 209760, 300300, 417312, 565500, 749952]
def om10OddDens  : List Nat := [252, 1440, 4620, 11232, 23100, 42432, 71820, 114240, 173052, 252000, 355212, 487200, 652860, 857472]
def om12EvenDens : List Nat := [84, 864, 3300, 8736, 18900, 35904, 62244, 100800, 154836, 228000, 324324, 448224, 604500, 798336]
def om12OddDens  : List Nat := [336, 1800, 5544, 13104, 26400, 47736, 79800, 125664, 188784, 273000, 382536, 522000, 696384, 911064]
def om14EvenDens : List Nat := [112, 1080, 3960, 10192, 21600, 40392, 69160, 110880, 168912, 247000, 349272, 480240, 644800, 848232]
def om14OddDens  : List Nat := [432, 2200, 6552, 15120, 29920, 53352, 88200, 137632, 205200, 294840, 410872, 558000, 741312, 966280]
def om16EvenDens : List Nat := [144, 1320, 4680, 11760, 24480, 45144, 76440, 121440, 183600, 266760, 375144, 513360, 686400, 899640]
def om16OddDens  : List Nat := [540, 2640, 7644, 17280, 33660, 59280, 97020, 150144, 222300, 317520, 440220, 595200, 787644, 1023120]
def om18EvenDens : List Nat := [180, 1584, 5460, 13440, 27540, 50160, 84084, 132480, 198900, 287280, 401940, 547584, 729300, 952560]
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

structure GlobalCert18D where
  bBoundNum : Nat
  c18 : SInt
  c16 : SInt
  c14 : SInt
  c12 : SInt
  c10 : SInt
  c8 : SInt
  c6 : SInt
  c4 : SInt
  cBesselTwo : SInt
  zZeroScaled : Nat
  mQuadUb : Nat
  errG : Nat
  errL : Nat
  sTail : Nat
  cuts : List RawPlanarCut
  rads : List RationalRadius

/-! ### Global Certificate Verification (`checkGlobalCert18D`) -/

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

def checkRadiiAggregation (c18Scaled : SInt) (cuts : List RawPlanarCut) :
    Nat → List RationalRadius → Bool
  | _, [] => true
  | idx, r :: rs =>
    let base := if Nat.beq r.rNum r.rDen then c18Scaled else sZero
    sEq (sAdd base (allCutsSumAt (Nat.add idx 1) cuts)) r.alpha &&
    checkRadiiAggregation c18Scaled cuts (Nat.add idx 1) rs

def sumAlpha : List RationalRadius → SInt
  | [] => sZero
  | r :: rs => sAdd r.alpha (sumAlpha rs)

def sumAlphaMag : List RationalRadius → Nat
  | [] => 0
  | r :: rs => Nat.add r.alpha.mag (sumAlphaMag rs)

def sumRadiiQuadUb18D : List RationalRadius → Nat
  | [] => 0
  | r :: rs =>
    Nat.add (cdivNat (Nat.mul r.alpha.mag (Nat.mul r.rNum r.rNum))
                     (Nat.mul 36 (Nat.mul r.rDen r.rDen)))
            (sumRadiiQuadUb18D rs)

def calcMQuadUb18D (cJ2Mag c4Mag c6Mag c8Mag c10Mag c12Mag c14Mag c16Mag : Nat)
    (rads : List RationalRadius) : Nat :=
  Nat.add (cdivNat cJ2Mag 8)
    (Nat.add (cdivNat c4Mag 8)
      (Nat.add (cdivNat c6Mag 12)
        (Nat.add (cdivNat c8Mag 16)
          (Nat.add (cdivNat c10Mag 20)
            (Nat.add (cdivNat c12Mag 24)
              (Nat.add (cdivNat c14Mag 28)
                (Nat.add (cdivNat c16Mag 32)
                  (sumRadiiQuadUb18D rads))))))))

def sumRadiiTailUb18D (tTail : Nat) : List RationalRadius → Nat
  | [] => 0
  | r :: rs =>
    let pt := Nat.mul r.rNum tTail
    let q := r.rDen
    let term :=
      if Nat.ble (Nat.mul 4 q) pt then
        let q2 := Nat.mul q q
        let q4 := Nat.mul q2 q2
        let q8 := Nat.mul q4 q4
        let pt2 := Nat.mul pt pt
        let pt4 := Nat.mul pt2 pt2
        let pt8 := Nat.mul pt4 pt4
        minNat r.alpha.mag (cdivNat (Nat.mul r.alpha.mag (Nat.mul 10321920 q8)) pt8)
      else r.alpha.mag
    Nat.add term (sumRadiiTailUb18D tTail rs)

def calcTailUb18D (cJ2Mag c4Mag c6Mag c8Mag c10Mag c12Mag c14Mag c16Mag sTail : Nat)
    (rads : List RationalRadius) : Nat :=
  let tTail := Nat.mul sTail sTail
  let s3 := Nat.mul tTail sTail
  let s5 := Nat.mul (Nat.mul tTail tTail) sTail
  let t3 := Nat.mul (Nat.mul tTail tTail) tTail
  let t4 := Nat.mul t3 tTail
  let t5 := Nat.mul t4 tTail
  let t6 := Nat.mul t5 tTail
  let t7 := Nat.mul t6 tTail
  Nat.add (cdivNat cJ2Mag sTail)
    (Nat.add (cdivNat (Nat.mul 2 c4Mag) s3)
      (Nat.add (cdivNat (Nat.mul 8 c6Mag) s5)
        (Nat.add (cdivNat (Nat.mul 24 c8Mag) t3)
          (Nat.add (cdivNat (Nat.mul 384 c10Mag) t4)
            (Nat.add (cdivNat (Nat.mul 3840 c12Mag) t5)
              (Nat.add (cdivNat (Nat.mul 46080 c14Mag) t6)
                (Nat.add (cdivNat (Nat.mul 645120 c16Mag) t7)
                  (sumRadiiTailUb18D tTail rads))))))))

def checkGlobalCert18D (cert : GlobalCert18D) : Bool :=
  let c18Scaled := sMulNat cert.c18 2
  let c16Scaled := sMulNat cert.c16 2
  let c14Scaled := sMulNat cert.c14 2
  let c12Scaled := sMulNat cert.c12 2
  let c10Scaled := sMulNat cert.c10 2
  let c8Scaled := sMulNat cert.c8 2
  let c6Scaled := sMulNat cert.c6 2
  let c4Scaled := sMulNat cert.c4 2
  let cJ2Scaled := sMulNat cert.cBesselTwo 2
  let sMag := sumAlphaMag cert.rads
  let gZero :=
    sAdd (sOfNat cert.zZeroScaled)
      (sAdd c16Scaled
        (sAdd c14Scaled
          (sAdd c12Scaled
            (sAdd c10Scaled
              (sAdd c8Scaled
                (sAdd c6Scaled
                  (sAdd c4Scaled (sumAlpha cert.rads))))))))
  Nat.ble 4 cert.sTail &&
  Nat.ble (Nat.mul cert.sTail cert.sTail) T_TAIL_MAX &&
  checkAllRadii cert.rads &&
  Nat.beq (countUnitRadii cert.rads) 1 &&
  checkAllPlanarCuts cert.rads cert.cuts &&
  sEq (sAdd (sOfNat (Nat.mul 2 cert.bBoundNum)) (allCutsSumAt 0 cert.cuts))
      (sOfNat cert.zZeroScaled) &&
  checkRadiiAggregation c18Scaled cert.cuts 0 cert.rads &&
  sGeNat gZero W2_DEN &&
  Nat.ble (calcMQuadUb18D cJ2Scaled.mag c4Scaled.mag c6Scaled.mag c8Scaled.mag
            c10Scaled.mag c12Scaled.mag c14Scaled.mag c16Scaled.mag cert.rads)
          cert.mQuadUb &&
  Nat.ble cert.mQuadUb W2_DEN &&
  Nat.ble (Nat.add (Nat.mul 56000 cJ2Scaled.mag)
            (Nat.add (Nat.mul 680 c4Scaled.mag)
              (Nat.add (Nat.mul 250 c6Scaled.mag)
                (Nat.add (Nat.mul 100 c8Scaled.mag)
                  (Nat.add (Nat.mul 80 c10Scaled.mag)
                    (Nat.add (Nat.mul 70 c12Scaled.mag)
                      (Nat.add (Nat.mul 80 c14Scaled.mag)
                        (Nat.add (Nat.mul 100 c16Scaled.mag)
                                 (Nat.mul 160 sMag)))))))))
          cert.errG &&
  Nat.ble (Nat.add (Nat.mul 43200000 cJ2Scaled.mag)
            (Nat.add (Nat.mul 112000 c4Scaled.mag)
              (Nat.add (Nat.mul 3720 c6Scaled.mag)
                (Nat.add (Nat.mul 2100 c8Scaled.mag)
                  (Nat.add (Nat.mul 1440 c10Scaled.mag)
                    (Nat.add (Nat.mul 1500 c12Scaled.mag)
                      (Nat.add (Nat.mul 1800 c14Scaled.mag)
                        (Nat.add (Nat.mul 2520 c16Scaled.mag)
                                 (Nat.mul 4160 sMag)))))))))
          cert.errL &&
  Nat.ble (calcTailUb18D cJ2Scaled.mag c4Scaled.mag c6Scaled.mag c8Scaled.mag
            c10Scaled.mag c12Scaled.mag c14Scaled.mag c16Scaled.mag
            cert.sTail cert.rads)
          cert.zZeroScaled

/-! ### Bessel & Spherical Profile Fixed-Point Evaluators at Scale `B_EVAL = 2^37` -/

def evalSeriesUW (nuPlus1 : Nat) (evenDens oddDens : List Nat) (u w : Nat) : SInt :=
  let ev := evalPosHorner w evenDens
  let od := Nat.div (Nat.mul u (evalPosHorner w oddDens)) (Nat.mul nuPlus1 B_SER)
  if Nat.ble od ev then sOfNat (Nat.div (Nat.sub ev od) SER_TO_EVAL)
  else ⟨true, Nat.div (Nat.sub od ev) SER_TO_EVAL⟩

def evalHankelLarge18D (rHi t0Num n dy : Nat) :
    Bool × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt :=
  let sc := evalSinCosNat T_GRID rHi t0Num
  if !sc.ok then (false, sZero, sZero, sZero, sZero, sZero, sZero, sZero, sZero, sZero, sZero) else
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
  (true, j1, j2, om4, om6, om8, om10, om12, om14, om16, om18)

def evalUnitBessel18D (t0Num : Nat) :
    Bool × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt :=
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
    let j1 := sTdivNat (sMulNat om4 t0Num) (Nat.mul 2 T_GRID)
    (true, j1, sAdd om4 (sNeg j0), om4, om6, om8, om10, om12, om14, om16)
  else
    let (ok, j1, j2, om4, om6, om8, om10, om12, om14, om16, _) := evalHankelLarge18D B_HI t0Num t0Num T_GRID
    (ok, j1, j2, om4, om6, om8, om10, om12, om14, om16)

/-- Certified `2^37`-scale evaluation of `(Ω₁₆(r * t₀), Ω₁₈(r * t₀))` for `r = rNum / rDen`. -/
def evalOm16Om18Nat (rNum rDen rHi t0Num : Nat) : Bool × SInt × SInt :=
  let n := Nat.mul rNum t0Num
  let dy := Nat.mul T_GRID rDen
  if !(Nat.ble (Nat.mul 16 dy) n) then
    let u := Nat.div (Nat.mul B_SER (Nat.mul n n)) (Nat.mul 4 (Nat.mul dy dy))
    let w := Nat.div (Nat.mul u u) B_SER
    let om16 := evalSeriesUW 8 om16EvenDens om16OddDens u w
    let om18 := evalSeriesUW 9 om18EvenDens om18OddDens u w
    (true, om16, om18)
  else
    let (ok, _, _, _, _, _, _, _, _, om16, om18) := evalHankelLarge18D rHi t0Num n dy
    (ok, om16, om18)

/-! ### Midpoint Taylor Verifier (`checkMidpointAt18D`, `checkBandChain18D`) -/

def accumRadiiMidpoint18D (t0Num tLoNum : Nat) :
    List RationalRadius → SInt → SInt → Nat → Nat → Bool × SInt × SInt × Nat × Nat
  | [], gAcc, lAcc, constAcc, decayAcc => (true, gAcc, lAcc, constAcc, decayAcc)
  | r :: rs, gAcc, lAcc, constAcc, decayAcc =>
    let (ok, om16, om18) := evalOm16Om18Nat r.rNum r.rDen r.rHi t0Num
    if !ok then (false, sZero, sZero, 0, 0) else
    let gNext := sAdd gAcc (sMul r.alpha om18)
    let lNext := sAdd lAcc (sMul (sMulNat r.alpha 16) (sAdd om16 (sNeg om18)))
    if Nat.ble (Nat.mul (Nat.mul 16 T_GRID) r.rDen) (Nat.mul r.rNum tLoNum) then
      accumRadiiMidpoint18D t0Num tLoNum rs gNext lNext constAcc
        (Nat.add decayAcc (Nat.mul 2 r.alpha.mag))
    else
      let rCurv := cdivNat (Nat.mul r.alpha.mag (Nat.mul r.rNum r.rNum))
                           (Nat.mul 4 (Nat.mul r.rDen r.rDen))
      accumRadiiMidpoint18D t0Num tLoNum rs gNext lNext (Nat.add constAcc rCurv) decayAcc

def checkMidpointAt18D (cert : GlobalCert18D) (t0Num hNum : Nat) : Bool :=
  let tTail := Nat.mul cert.sTail cert.sTail
  if !(Nat.ble 1 hNum && Nat.ble (Nat.add T_GRID hNum) t0Num &&
       Nat.ble (Nat.add t0Num hNum) (Nat.mul tTail T_GRID)) then false
  else
    let tLoNum := Nat.sub t0Num hNum
    let sLo := Nat.sqrt (Nat.div tLoNum T_GRID)
    let (uOk, j1Val, j2Val, om4Val, om6Val, om8Val, om10Val, om12Val, om14Val, om16Val) :=
      evalUnitBessel18D t0Num
    if !uOk then false else
    let cJ2Scaled := sMulNat cert.cBesselTwo 2
    let c4Scaled := sMulNat cert.c4 2
    let c6Scaled := sMulNat cert.c6 2
    let c8Scaled := sMulNat cert.c8 2
    let c10Scaled := sMulNat cert.c10 2
    let c12Scaled := sMulNat cert.c12 2
    let c14Scaled := sMulNat cert.c14 2
    let c16Scaled := sMulNat cert.c16 2
    let gInit := sAdd (sOfNat (Nat.mul cert.zZeroScaled B_EVAL))
                   (sAdd (sMul cJ2Scaled j2Val)
                     (sAdd (sMul c4Scaled om4Val)
                       (sAdd (sMul c6Scaled om6Val)
                         (sAdd (sMul c8Scaled om8Val)
                           (sAdd (sMul c10Scaled om10Val)
                             (sAdd (sMul c12Scaled om12Val)
                               (sAdd (sMul c14Scaled om14Val)
                                     (sMul c16Scaled om16Val))))))))
    let tj1 := sTdivNat (sMulNat j1Val t0Num) T_GRID
    let lJ2 := sAdd tj1 (sNeg (sMulNat j2Val 2))
    let lInit := sAdd (sMul cJ2Scaled lJ2)
                   (sAdd (sMul (sNeg (sMulNat c4Scaled 2)) j2Val)
                     (sAdd (sMul (sMulNat c6Scaled 4) (sAdd om4Val (sNeg om6Val)))
                       (sAdd (sMul (sMulNat c8Scaled 6) (sAdd om6Val (sNeg om8Val)))
                         (sAdd (sMul (sMulNat c10Scaled 8) (sAdd om8Val (sNeg om10Val)))
                           (sAdd (sMul (sMulNat c12Scaled 10) (sAdd om10Val (sNeg om12Val)))
                             (sAdd (sMul (sMulNat c14Scaled 12) (sAdd om12Val (sNeg om14Val)))
                                   (sMul (sMulNat c16Scaled 14) (sAdd om14Val (sNeg om16Val)))))))))
    let j2Curv :=
      if Nat.ble (Nat.mul 4 T_GRID) tLoNum then
        cdivNat (Nat.mul 5 cJ2Scaled.mag) (Nat.mul 8 sLo)
      else cdivNat cJ2Scaled.mag 2
    let om4Curv :=
      if Nat.ble (Nat.mul 4 T_GRID) tLoNum then
        cdivNat (Nat.mul (Nat.mul T_GRID c4Scaled.mag) (Nat.add tLoNum (Nat.mul 3 T_GRID)))
                (Nat.mul sLo (Nat.mul tLoNum tLoNum))
      else cdivNat c4Scaled.mag 8
    let initConst :=
      Nat.add j2Curv
        (if Nat.ble (Nat.mul 16 T_GRID) tLoNum then 0
         else Nat.add (cdivNat c6Scaled.mag 4)
                (Nat.add (cdivNat c8Scaled.mag 4)
                  (Nat.add (cdivNat c10Scaled.mag 4)
                    (Nat.add (cdivNat c12Scaled.mag 4)
                      (Nat.add (cdivNat c14Scaled.mag 4)
                               (cdivNat c16Scaled.mag 4))))))
    let initDecay :=
      if Nat.ble (Nat.mul 16 T_GRID) tLoNum then
        Nat.add (Nat.mul 2 c6Scaled.mag)
          (Nat.add c8Scaled.mag
            (Nat.add c10Scaled.mag
              (Nat.add c12Scaled.mag
                (Nat.add (Nat.mul 2 c14Scaled.mag)
                         (Nat.mul 2 c16Scaled.mag)))))
      else 0
    let (radsOk, gApp, lApp, constCurv, decayCurv) :=
      accumRadiiMidpoint18D t0Num tLoNum cert.rads gInit lInit initConst initDecay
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

def checkBandChain18D (cert : GlobalCert18D) : Nat → Nat → List Nat → Bool
  | cur, targetEnd, [] => Nat.beq cur targetEnd
  | cur, targetEnd, h :: hs =>
    Nat.ble T_GRID cur &&
    checkMidpointAt18D cert (Nat.add cur h) h &&
    checkBandChain18D cert (Nat.add cur (Nat.mul 2 h)) targetEnd hs

end TruthMines.UnitDistanceDensity18D
