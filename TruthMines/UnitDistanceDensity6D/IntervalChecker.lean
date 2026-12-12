import TruthMines.Core.KernelFixedPoint

/-!
# Computable Fixed-Point Planar-Hypermetric and Bessel-Hankel Interval Checker for `ℝ⁶`

Zero-Mathlib Lean 4 verifier (importing only `TruthMines.Core.KernelFixedPoint`, using pure
`Nat` / `Bool` / `List` primitives) for the 6D unit-distance-avoiding dual certificate:

1. Exact rational planar coordinates `(x_i, y_i) / coordDen ∈ ℚ²` and exact rational pairwise
   Euclidean distances `rNum / rDen` checked by cross-multiplied integer equality
   `(dx² + dy²) * rDen² = coordDen² * rNum²`.
2. Evaluates `(J₁, J₂, Ω₄, Ω₆)` across `(0, ∞)` by combining:
   * positive 14-step `Nat.add` even/odd nested-ratio Horner series at internal scale `2^60`
     (`evalPosHorner`) on `[0, 16)`, avoiding all `Nat.sub` underflow, and
   * range-reduced `2^31`-scale `(sin, cos)` Horner evaluation (`evalSinCosNat`) + `Nat.sqrt` +
     Hankel `M = 3` WKB evaluation on `[16, ∞)`.
3. Certifies zero-frequency normalization `H(0) ≥ 1`, near-origin `(0, 1]` positivity,
   contiguous dyadic midpoint Taylor verification across `[1, sTail²]` with `O(t_lo⁻³/²)`
   `Ω₄` decay and `O(t_lo⁻²)` `Ω₆` decay, and `[sTail², ∞)` Pohlke asymptotic tail positivity.
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity6D

export TruthMines.KernelFixedPoint (
  B_HI B_LO HI_TO_LO PI_HALF_HI PI_FOURTH_HI
  SInt cdivNat minNat
  sZero sOfNat sSigned sNeg sAdd sMul sMulNat sTdivNat sEq sGeNat
  listLenNat listNthNat
  SinCosVal evalFromU evalFromQ evalSinCosNat
)

/-- Common denominator `10^12` for rational dual multipliers `(B, cSix, cFour, cBesselTwo, w_C)`. -/
def W_DEN : Nat := 1000000000000

/-- Doubled denominator `2 * 10^12` clearing the `1 / 2` factor in `Q_{i,j} = b_i b_j / 2`. -/
def W2_DEN : Nat := 2000000000000

/-- Exact doubling relation between `W2_DEN` and `W_DEN`. -/
theorem w2_den_eq_two_mul_w_den : W2_DEN = 2 * W_DEN := rfl

/-- Dyadic grid denominator `1024` (`2^10`) for interval endpoints and midpoints `t = tNum / 1024`. -/
def T_GRID : Nat := 1024

/-- Maximum admissible tail cutoff `2048` (`T_TAIL_MAX_NUM = 2048 * 1024 = 2097152`). -/
def T_TAIL_MAX : Nat := 2048
def T_TAIL_MAX_NUM : Nat := 2097152

/-- High-precision internal scale `2^60` for positive even/odd Bessel series evaluation on `[0, 16)`. -/
def B_SER : Nat := 1152921504606846976

/-- Scale ratio `B_SER / B_LO = 2^29`. -/
def SER_TO_LO : Nat := 536870912

/-- Exact `2^48`-scaled Hankel amplitude numerator (`hankelAmp = HANKEL_AMP_HI / B_HI`). -/
def HANKEL_AMP_HI : Nat := 158805249889499

def j0EvenDens : List Nat := [4, 144, 900, 3136, 8100, 17424, 33124, 57600, 93636, 144400, 213444, 304704, 422500, 571536]
def j0OddDens  : List Nat := [36, 400, 1764, 5184, 12100, 24336, 44100, 73984, 116964, 176400, 256036, 360000, 492804, 659344]
def om4EvenDens : List Nat := [12, 240, 1260, 4032, 9900, 20592, 38220, 65280, 104652, 159600, 233772, 331200, 456300, 613872]
def om4OddDens  : List Nat := [72, 600, 2352, 6480, 14520, 28392, 50400, 83232, 129960, 194040, 279312, 390000, 530712, 706440]
def om6EvenDens : List Nat := [24, 360, 1680, 5040, 11880, 24024, 43680, 73440, 116280, 175560, 255024, 358800, 491400, 657720]
def om6OddDens  : List Nat := [120, 840, 3024, 7920, 17160, 32760, 57120, 93024, 143640, 212520, 303600, 421200, 570024, 755160]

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

/-- Complete global dual certificate parameters for `m₁(ℝ⁶) ≤ bBoundNum / W_DEN`. -/
structure GlobalCert6D where
  bBoundNum : Nat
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

/-! ### Global Certificate Verification (`checkGlobalCert6D`) -/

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

def checkRadiiAggregation (cSixScaled : SInt) (cuts : List RawPlanarCut) :
    Nat → List RationalRadius → Bool
  | _, [] => true
  | idx, r :: rs =>
    let base := if Nat.beq r.rNum r.rDen then cSixScaled else sZero
    sEq (sAdd base (allCutsSumAt (Nat.add idx 1) cuts)) r.alpha &&
    checkRadiiAggregation cSixScaled cuts (Nat.add idx 1) rs

def sumAlpha : List RationalRadius → SInt
  | [] => sZero
  | r :: rs => sAdd r.alpha (sumAlpha rs)

def sumAlphaMag : List RationalRadius → Nat
  | [] => 0
  | r :: rs => Nat.add r.alpha.mag (sumAlphaMag rs)

def sumRadiiQuadUb6D : List RationalRadius → Nat
  | [] => 0
  | r :: rs =>
    Nat.add (cdivNat (Nat.mul r.alpha.mag (Nat.mul r.rNum r.rNum))
                     (Nat.mul 12 (Nat.mul r.rDen r.rDen)))
            (sumRadiiQuadUb6D rs)

def calcMQuadUb6D (cJ2Mag c4Mag : Nat) (rads : List RationalRadius) : Nat :=
  Nat.add (cdivNat cJ2Mag 8)
    (Nat.add (cdivNat c4Mag 8) (sumRadiiQuadUb6D rads))

def sumRadiiTailUb6D (tTail : Nat) : List RationalRadius → Nat
  | [] => 0
  | r :: rs =>
    let pt := Nat.mul r.rNum tTail
    let q := r.rDen
    let term :=
      if Nat.ble (Nat.mul 4 q) pt then
        let u := Nat.sqrt (Nat.div pt q)
        let q2 := Nat.mul q q
        let pt2 := Nat.mul pt pt
        minNat r.alpha.mag (cdivNat (Nat.mul r.alpha.mag (Nat.mul 8 q2)) (Nat.mul pt2 u))
      else
        r.alpha.mag
    Nat.add term (sumRadiiTailUb6D tTail rs)

def calcTailUb6D (cJ2Mag c4Mag sTail : Nat) (rads : List RationalRadius) : Nat :=
  let tTail := Nat.mul sTail sTail
  let s3 := Nat.mul tTail sTail
  let termJ2 := cdivNat cJ2Mag sTail
  let term4 := cdivNat (Nat.mul 2 c4Mag) s3
  Nat.add termJ2 (Nat.add term4 (sumRadiiTailUb6D tTail rads))

/-- Master one-time check of the 6D rational planar hypermetric certificate. -/
def checkGlobalCert6D (cert : GlobalCert6D) : Bool :=
  let cSixScaled := sMulNat cert.cSix 2
  let cFourScaled := sMulNat cert.cFour 2
  let cJ2Scaled := sMulNat cert.cBesselTwo 2
  let tTail := Nat.mul cert.sTail cert.sTail
  let okTailRange := Nat.ble 4 cert.sTail && Nat.ble tTail T_TAIL_MAX
  let okRads := checkAllRadii cert.rads && Nat.beq (countUnitRadii cert.rads) 1
  let okCuts := checkAllPlanarCuts cert.rads cert.cuts
  let okZ0 := sEq (sAdd (sOfNat (Nat.mul 2 cert.bBoundNum)) (allCutsSumAt 0 cert.cuts))
                  (sOfNat cert.zZeroScaled)
  let okAgg := checkRadiiAggregation cSixScaled cert.cuts 0 cert.rads
  let g0 := sAdd (sOfNat cert.zZeroScaled)
              (sAdd cFourScaled (sumAlpha cert.rads))
  let okH0 := sGeNat g0 W2_DEN
  let okQuad := Nat.ble (calcMQuadUb6D cJ2Scaled.mag cFourScaled.mag cert.rads) cert.mQuadUb &&
                Nat.ble cert.mQuadUb W2_DEN
  let sumAMag := sumAlphaMag cert.rads
  let okErrG := Nat.ble (Nat.add (Nat.mul 200 cJ2Scaled.mag)
                  (Nat.add (Nat.mul 60 cFourScaled.mag) (Nat.mul 35 sumAMag))) cert.errG
  let okErrL := Nat.ble (Nat.add (Nat.mul 206000 cJ2Scaled.mag)
                  (Nat.add (Nat.mul 400 cFourScaled.mag) (Nat.mul 380 sumAMag))) cert.errL
  let okTail := Nat.ble (calcTailUb6D cJ2Scaled.mag cFourScaled.mag cert.sTail cert.rads) cert.zZeroScaled
  okTailRange && okRads && okCuts && okZ0 && okAgg && okH0 &&
    okQuad && okErrG && okErrL && okTail

/-! ### Fixed-Point Positive Even/Odd Bessel Horner & Hankel `M = 3` Evaluators -/

/-- Positive nested-ratio Horner evaluator at scale `B_SER = 2^60` (zero `Nat.sub`). -/
def evalPosHorner (w : Nat) : List Nat → Nat
  | [] => B_SER
  | d :: ds =>
    let acc := evalPosHorner w ds
    Nat.add B_SER (Nat.div (Nat.mul w acc) (Nat.mul d B_SER))

/-- Evaluates `⌊2^31 * (even - z/(ν+1) * odd)⌋` from `u = ⌊2^60 * z⌋` and `w = ⌊u² / 2^60⌋`. -/
def evalSeriesUW (nuPlus1 : Nat) (evenDens oddDens : List Nat) (u w : Nat) : SInt :=
  let ev := evalPosHorner w evenDens
  let od := Nat.div (Nat.mul u (evalPosHorner w oddDens)) (Nat.mul nuPlus1 B_SER)
  if Nat.ble od ev then sOfNat (Nat.div (Nat.sub ev od) SER_TO_LO)
  else ⟨true, Nat.div (Nat.sub od ev) SER_TO_LO⟩

/-- Hankel `M = 3` `2^31`-scale evaluation of `(J₁(y), J₂(y), Ω₄(y), Ω₆(y))` for `y = n / dy ≥ 16`. -/
def evalHankelLarge6D (rHi t0Num n dy : Nat) : Bool × SInt × SInt × SInt × SInt :=
  let sc := evalSinCosNat T_GRID rHi t0Num
  if !sc.ok then (false, sZero, sZero, sZero, sZero) else
  let sVal := sSigned (!sc.sinNeg) sc.sinMag
  let cVal := sSigned (!sc.cosNeg) sc.cosMag
  let invY := Nat.div (Nat.mul B_LO dy) n
  let invY2 := Nat.div (Nat.mul invY invY) B_LO
  let invY3 := Nat.div (Nat.mul invY2 invY) B_LO
  let invY4 := Nat.div (Nat.mul invY2 invY2) B_LO
  let invY5 := Nat.div (Nat.mul invY4 invY) B_LO
  let invSqrtY := Nat.sqrt (Nat.div (Nat.mul (Nat.mul B_LO B_LO) dy) n)
  let p1 := sAdd (sOfNat (Nat.add B_LO (Nat.div (Nat.mul 15 invY2) 128)))
                 (sNeg (sOfNat (Nat.div (Nat.mul 4725 invY4) 32768)))
  let q1 := sAdd (sOfNat (Nat.add (Nat.div (Nat.mul 3 invY) 8)
                                  (Nat.div (Nat.mul 72765 invY5) 262144)))
                 (sNeg (sOfNat (Nat.div (Nat.mul 105 invY3) 1024)))
  let p2 := sAdd (sOfNat (Nat.add B_LO (Nat.div (Nat.mul 10395 invY4) 32768)))
                 (sNeg (sOfNat (Nat.div (Nat.mul 105 invY2) 128)))
  let q2 := sAdd (sOfNat (Nat.add (Nat.div (Nat.mul 15 invY) 8)
                                  (Nat.div (Nat.mul 315 invY3) 1024)))
                 (sNeg (sOfNat (Nat.div (Nat.mul 135135 invY5) 262144)))
  let h1Inner := sAdd (sMul (sAdd (sNeg p1) q1) cVal) (sMul (sAdd p1 q1) sVal)
  let h2Inner := sAdd (sMul (sAdd (sNeg p2) (sNeg q2)) cVal) (sMul (sAdd (sNeg p2) q2) sVal)
  let h1 := sTdivNat (sMulNat h1Inner HANKEL_AMP_HI) (Nat.mul B_HI B_LO)
  let h2 := sTdivNat (sMulNat h2Inner HANKEL_AMP_HI) (Nat.mul B_HI B_LO)
  let j1 := sTdivNat (sMulNat h1 invSqrtY) B_LO
  let j2 := sTdivNat (sMulNat h2 invSqrtY) B_LO
  let om4 := sTdivNat (sMulNat h1 (Nat.mul 2 (Nat.mul invY invSqrtY))) (Nat.mul B_LO B_LO)
  let om6 := sTdivNat (sMulNat h2 (Nat.mul 8 (Nat.mul invY2 invSqrtY))) (Nat.mul B_LO B_LO)
  (true, j1, j2, om4, om6)

/-- Certified `2^31`-scale evaluation of `(J₁(t₀), J₂(t₀), Ω₄(t₀))` at unit radius `r = 1`. -/
def evalUnitBessel6D (t0Num : Nat) : Bool × SInt × SInt × SInt :=
  if !(Nat.ble (Nat.mul 16 T_GRID) t0Num) then
    let u := Nat.div (Nat.mul B_SER (Nat.mul t0Num t0Num)) (Nat.mul 4 (Nat.mul T_GRID T_GRID))
    let w := Nat.div (Nat.mul u u) B_SER
    let j0 := evalSeriesUW 1 j0EvenDens j0OddDens u w
    let om4 := evalSeriesUW 2 om4EvenDens om4OddDens u w
    let j1 := sTdivNat (sMulNat om4 t0Num) (Nat.mul 2 T_GRID)
    (true, j1, sAdd om4 (sNeg j0), om4)
  else
    let (ok, j1, j2, om4, _) := evalHankelLarge6D B_HI t0Num t0Num T_GRID
    (ok, j1, j2, om4)

/-- Certified `2^31`-scale evaluation of `(Ω₄(r * t₀), Ω₆(r * t₀))` for `r = rNum / rDen`. -/
def evalOm4Om6Nat (rNum rDen rHi t0Num : Nat) : Bool × SInt × SInt :=
  let n := Nat.mul rNum t0Num
  let dy := Nat.mul T_GRID rDen
  if !(Nat.ble (Nat.mul 16 dy) n) then
    let u := Nat.div (Nat.mul B_SER (Nat.mul n n)) (Nat.mul 4 (Nat.mul dy dy))
    let w := Nat.div (Nat.mul u u) B_SER
    let om4 := evalSeriesUW 2 om4EvenDens om4OddDens u w
    let om6 := evalSeriesUW 3 om6EvenDens om6OddDens u w
    (true, om4, om6)
  else
    let (ok, _, _, om4, om6) := evalHankelLarge6D rHi t0Num n dy
    (ok, om4, om6)

/-! ### Midpoint Taylor Verifier (`checkMidpointAt6D`, `checkBandChain6D`) -/

def accumRadiiMidpoint6D (t0Num tLoNum : Nat) :
    List RationalRadius → SInt → SInt → Nat → Nat → Bool × SInt × SInt × Nat × Nat
  | [], gAcc, lAcc, constAcc, decayAcc => (true, gAcc, lAcc, constAcc, decayAcc)
  | r :: rs, gAcc, lAcc, constAcc, decayAcc =>
    let (ok, om4, om6) := evalOm4Om6Nat r.rNum r.rDen r.rHi t0Num
    if !ok then (false, sZero, sZero, 0, 0) else
    let gNext := sAdd gAcc (sMul r.alpha om6)
    let lNext := sAdd lAcc (sMul (sMulNat r.alpha 4) (sAdd om4 (sNeg om6)))
    if Nat.ble (Nat.mul (Nat.mul 16 T_GRID) r.rDen) (Nat.mul r.rNum tLoNum) then
      accumRadiiMidpoint6D t0Num tLoNum rs gNext lNext constAcc
        (Nat.add decayAcc (Nat.mul 2 r.alpha.mag))
    else
      let rCurv := cdivNat (Nat.mul r.alpha.mag (Nat.mul r.rNum r.rNum))
                           (Nat.mul 4 (Nat.mul r.rDen r.rDen))
      accumRadiiMidpoint6D t0Num tLoNum rs gNext lNext (Nat.add constAcc rCurv) decayAcc

/-- Verifies `0 ≤ cert.toDualProfile t` on `[(t0Num - hNum) / 1024, (t0Num + hNum) / 1024]`. -/
def checkMidpointAt6D (cert : GlobalCert6D) (t0Num hNum : Nat) : Bool :=
  let tTail := Nat.mul cert.sTail cert.sTail
  if !(Nat.ble 1 hNum && Nat.ble (Nat.add T_GRID hNum) t0Num &&
       Nat.ble (Nat.add t0Num hNum) (Nat.mul tTail T_GRID)) then false
  else
    let tLoNum := Nat.sub t0Num hNum
    let sLo := Nat.sqrt (Nat.div tLoNum T_GRID)
    let (uOk, j1Val, j2Val, om4Val) := evalUnitBessel6D t0Num
    if !uOk then false else
    let cJ2Scaled := sMulNat cert.cBesselTwo 2
    let cFourScaled := sMulNat cert.cFour 2
    let gInit := sAdd (sOfNat (Nat.mul cert.zZeroScaled B_LO))
                   (sAdd (sMul cJ2Scaled j2Val) (sMul cFourScaled om4Val))
    let tj1 := sTdivNat (sMulNat j1Val t0Num) T_GRID
    let lJ2 := sAdd tj1 (sNeg (sMulNat j2Val 2))
    let lInit := sAdd (sMul cJ2Scaled lJ2)
                   (sMul (sNeg (sMulNat cFourScaled 2)) j2Val)
    let j2Curv := cdivNat cJ2Scaled.mag 2
    let om4Curv :=
      if Nat.ble (Nat.mul 4 T_GRID) tLoNum then
        cdivNat (Nat.mul (Nat.mul T_GRID cFourScaled.mag) (Nat.add tLoNum (Nat.mul 3 T_GRID)))
                (Nat.mul sLo (Nat.mul tLoNum tLoNum))
      else cdivNat cFourScaled.mag 8
    let (radsOk, gApp, lApp, constCurv, decayCurv) :=
      accumRadiiMidpoint6D t0Num tLoNum cert.rads gInit lInit j2Curv 0
    if !radsOk || gApp.neg then false else
    let mEff := Nat.add om4Curv
      (Nat.add constCurv
        (cdivNat (Nat.mul (Nat.mul T_GRID T_GRID) decayCurv) (Nat.mul tLoNum tLoNum)))
    let quadTerm := cdivNat
      (Nat.mul (Nat.mul (Nat.mul (Nat.mul B_LO t0Num) mEff) hNum) hNum)
      (Nat.mul T_GRID T_GRID)
    let rhs := Nat.add (Nat.mul t0Num cert.errG)
                 (Nat.add (Nat.mul hNum (Nat.add lApp.mag cert.errL)) quadTerm)
    Nat.ble rhs (Nat.mul t0Num gApp.mag)

/-- Verifies a contiguous sequence of half-widths `hs` covering `[cur / 1024, targetEnd / 1024]`. -/
def checkBandChain6D (cert : GlobalCert6D) : Nat → Nat → List Nat → Bool
  | cur, targetEnd, [] => Nat.beq cur targetEnd
  | cur, targetEnd, h :: hs =>
    Nat.ble T_GRID cur &&
    checkMidpointAt6D cert (Nat.add cur h) h &&
    checkBandChain6D cert (Nat.add cur (Nat.mul 2 h)) targetEnd hs

end TruthMines.UnitDistanceDensity6D
