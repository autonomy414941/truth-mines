module

public import TruthMines.Core.Verification.BesselFixedPoint
public import TruthMines.Core.Verification.SphericalBesselChecker

/-!
# Computable Fixed-Point Planar-Hypermetric and Bessel-Hankel Interval Checker for `ℝ⁸`

Pure Lean 4 core (`Nat` / `Bool` / `List`, zero Mathlib imports) verifier for the 8D
unit-distance-avoiding dual certificate:

1. Reuses exact rational planar coordinate geometry and multiplier aggregation from
   `TruthMines.Core.Verification.SphericalBesselChecker`, plus `SInt` arithmetic and range-reduced
   `2^31`-scale `(sin, cos)` Horner evaluation from `TruthMines.Core.Verification.KernelFixedPoint`.
2. Evaluates `(J₂, Ω₄, Ω₆, Ω₈)` across `(0, ∞)` by combining:
   * positive 14-step `Nat.add` even/odd nested-ratio Horner series at internal scale `2^60`
     (`evalPosHorner`) on `[0, 16)`, avoiding all `Nat.sub` underflow, and
   * `Nat.sqrt` + Hankel `M = 3` WKB evaluation on `[16, ∞)`.
3. Certifies zero-frequency normalization `H(0) ≥ 1`, near-origin `(0, 1]` positivity,
   contiguous dyadic midpoint Taylor verification across `[1, sTail²]` with `O(t_lo⁻³/²)`
   `Ω₄` decay (`sLo = ⌊√t_lo⌋`) and `O(t_lo⁻²)` `(Ω₆, Ω₈)` decay, and rational `[sTail², ∞)`
   asymptotic tail positivity.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.UnitDistanceDensity8D


export TruthMines.Core.Verification.BesselFixedPoint (
  B_SER SER_TO_LO HANKEL_AMP_HI evalPosHorner evalSeriesUW
  j0EvenDens j0OddDens om4EvenDens om4OddDens om6EvenDens om6OddDens om8EvenDens om8OddDens
)

export TruthMines.Core.Verification.KernelFixedPoint (
  B_HI B_LO HI_TO_LO PI_HALF_HI PI_FOURTH_HI
  SInt cdivNat minNat
  sZero sOfNat sSigned sNeg sAdd sMul sMulNat sTdivNat sEq sGeNat
  listLenNat listNthNat
  SinCosVal evalFromU evalFromQ
)

export TruthMines.Core.Verification.SphericalBesselChecker (
  RawPlanarCut RationalRadius checkRationalRadius checkAllRadii countUnitRadii
  checkCutPairDist checkCutRowGeom checkCutMatGeom checkSinglePlanarCut checkAllPlanarCuts
  twoCoeffSInt cutRowSum cutMatSum allCutsSumAt checkRadiiAggregation sumAlpha
)

/-- Specialize `evalSinCosNat` to the 8D dyadic grid `T_GRID = 1024`. -/
def evalSinCosNat (rHi t0Num : Nat) : SinCosVal :=
  TruthMines.Core.Verification.KernelFixedPoint.evalSinCosNat 1024 rHi t0Num

/-- Common denominator `10^12` for rational dual multipliers `(B, c8, c6, c4, w_C)`. -/
def W_DEN : Nat := 1000000000000

/-- Doubled denominator `2 * 10^12` clearing the `1 / 2` factor in `Q_{i,j} = b_i b_j / 2`. -/
def W2_DEN : Nat := 2000000000000

/-- Dyadic grid denominator `1024` (`2^10`) for interval endpoints and midpoints `t = tNum / 1024`. -/
def T_GRID : Nat := 1024

/-- Maximum admissible tail cutoff `2048` (`T_TAIL_MAX_NUM = 2048 * 1024 = 2097152`). -/
def T_TAIL_MAX : Nat := 2048
def T_TAIL_MAX_NUM : Nat := 2097152

def sumAlphaMag : List RationalRadius → Nat
  | [] => 0
  | r :: rs => Nat.add r.alpha.mag (sumAlphaMag rs)

/-- Complete global dual certificate parameters for `m₁(ℝ⁸) ≤ bBoundNum / W_DEN`. -/
structure GlobalCert8D where
  bBoundNum : Nat
  c8 : SInt
  c6 : SInt
  c4 : SInt
  z0_2 : Nat
  mQuadUb : Nat
  errG : Nat
  errL : Nat
  sTail : Nat
  cuts : List RawPlanarCut
  rads : List RationalRadius

/-! ### Global Certificate Verification (`checkGlobalCert8D`) -/

def sumRadiiQuadUb8D : List RationalRadius → Nat
  | [] => 0
  | r :: rs =>
    Nat.add (cdivNat (Nat.mul r.alpha.mag (Nat.mul r.rNum r.rNum))
                     (Nat.mul 16 (Nat.mul r.rDen r.rDen)))
            (sumRadiiQuadUb8D rs)

def calcMQuadUb8D (c4Mag c6Mag : Nat) (rads : List RationalRadius) : Nat :=
  Nat.add (cdivNat c4Mag 8)
    (Nat.add (cdivNat c6Mag 12) (sumRadiiQuadUb8D rads))

def sumRadiiTailUb8D (tTail : Nat) : List RationalRadius → Nat
  | [] => 0
  | r :: rs =>
    let pt := Nat.mul r.rNum tTail
    let q := r.rDen
    let term :=
      if Nat.ble (Nat.mul 4 q) pt then
        let q3 := Nat.mul (Nat.mul q q) q
        let pt3 := Nat.mul (Nat.mul pt pt) pt
        minNat r.alpha.mag (cdivNat (Nat.mul r.alpha.mag (Nat.mul 24 q3)) pt3)
      else
        r.alpha.mag
    Nat.add term (sumRadiiTailUb8D tTail rs)

def calcTailUb8D (c4Mag c6Mag sTail : Nat) (rads : List RationalRadius) : Nat :=
  let tTail := Nat.mul sTail sTail
  let s3 := Nat.mul tTail sTail
  let s5 := Nat.mul s3 tTail
  let term4 := cdivNat (Nat.mul 2 c4Mag) s3
  let term6 := cdivNat (Nat.mul 8 c6Mag) s5
  Nat.add term4 (Nat.add term6 (sumRadiiTailUb8D tTail rads))

/-- Master one-time check of the 8D rational planar hypermetric certificate. -/
def checkGlobalCert8D (cert : GlobalCert8D) : Bool :=
  let c8_2 := sMulNat cert.c8 2
  let c6_2 := sMulNat cert.c6 2
  let c4_2 := sMulNat cert.c4 2
  let tTail := Nat.mul cert.sTail cert.sTail
  let okTailRange := Nat.ble 4 cert.sTail && Nat.ble tTail T_TAIL_MAX
  let okRads := checkAllRadii cert.rads && Nat.beq (countUnitRadii cert.rads) 1
  let okCuts := checkAllPlanarCuts cert.rads cert.cuts
  let okZ0 := sEq (sAdd (sOfNat (Nat.mul 2 cert.bBoundNum)) (allCutsSumAt 0 cert.cuts))
                  (sOfNat cert.z0_2)
  let okAgg := checkRadiiAggregation c8_2 cert.cuts 0 cert.rads
  let g0 := sAdd (sOfNat cert.z0_2)
              (sAdd c4_2 (sAdd c6_2 (sumAlpha cert.rads)))
  let okH0 := sGeNat g0 W2_DEN
  let okQuad := Nat.ble (calcMQuadUb8D c4_2.mag c6_2.mag cert.rads) cert.mQuadUb &&
                Nat.ble cert.mQuadUb W2_DEN
  let sumAMag := sumAlphaMag cert.rads
  let okErrG := Nat.ble (Nat.add (Nat.mul 60 c4_2.mag)
                  (Nat.add (Nat.mul 35 c6_2.mag) (Nat.mul 25 sumAMag))) cert.errG
  let okErrL := Nat.ble (Nat.add (Nat.mul 400 c4_2.mag)
                  (Nat.add (Nat.mul 380 c6_2.mag) (Nat.mul 360 sumAMag))) cert.errL
  let okTail := Nat.ble (calcTailUb8D c4_2.mag c6_2.mag cert.sTail cert.rads) cert.z0_2
  okTailRange && okRads && okCuts && okZ0 && okAgg && okH0 &&
    okQuad && okErrG && okErrL && okTail

/-! ### Fixed-Point Positive Even/Odd Bessel Horner & Hankel `M = 3` Evaluators -/

/-- Hankel `M = 3` `2^31`-scale evaluation of `(J₂(y), Ω₄(y), Ω₆(y), Ω₈(y))` for `y = n / dy ≥ 16`. -/
def evalHankelLarge8D (rHi t0Num n dy : Nat) : Bool × SInt × SInt × SInt × SInt :=
  let sc := evalSinCosNat rHi t0Num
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
  let j2 := sTdivNat (sMulNat h2 invSqrtY) B_LO
  let om4 := sTdivNat (sMulNat h1 (Nat.mul 2 (Nat.mul invY invSqrtY))) (Nat.mul B_LO B_LO)
  let om6 := sTdivNat (sMulNat h2 (Nat.mul 8 (Nat.mul invY2 invSqrtY))) (Nat.mul B_LO B_LO)
  let om8 := sTdivNat (sMulNat (sAdd om6 (sNeg om4)) (Nat.mul 24 invY2)) B_LO
  (true, j2, om4, om6, om8)

/-- Certified `2^31`-scale evaluation of `(J₂(t₀), Ω₄(t₀), Ω₆(t₀))` at unit radius `r = 1`. -/
def evalUnitBessel8D (t0Num : Nat) : Bool × SInt × SInt × SInt :=
  if !(Nat.ble (Nat.mul 16 T_GRID) t0Num) then
    let u := Nat.div (Nat.mul B_SER (Nat.mul t0Num t0Num)) (Nat.mul 4 (Nat.mul T_GRID T_GRID))
    let w := Nat.div (Nat.mul u u) B_SER
    let j0 := evalSeriesUW 1 j0EvenDens j0OddDens u w
    let om4 := evalSeriesUW 2 om4EvenDens om4OddDens u w
    let om6 := evalSeriesUW 3 om6EvenDens om6OddDens u w
    (true, sAdd om4 (sNeg j0), om4, om6)
  else
    let (ok, j2, om4, om6, _) := evalHankelLarge8D B_HI t0Num t0Num T_GRID
    (ok, j2, om4, om6)

/-- Certified `2^31`-scale evaluation of `(Ω₆(r * t₀), Ω₈(r * t₀))` for `r = rNum / rDen`. -/
def evalOm6Om8Nat (rNum rDen rHi t0Num : Nat) : Bool × SInt × SInt :=
  let n := Nat.mul rNum t0Num
  let dy := Nat.mul T_GRID rDen
  if !(Nat.ble (Nat.mul 16 dy) n) then
    let u := Nat.div (Nat.mul B_SER (Nat.mul n n)) (Nat.mul 4 (Nat.mul dy dy))
    let w := Nat.div (Nat.mul u u) B_SER
    let om6 := evalSeriesUW 3 om6EvenDens om6OddDens u w
    let om8 := evalSeriesUW 4 om8EvenDens om8OddDens u w
    (true, om6, om8)
  else
    let (ok, _, _, om6, om8) := evalHankelLarge8D rHi t0Num n dy
    (ok, om6, om8)

/-! ### Midpoint Taylor Verifier (`checkMidpointAt8D`, `checkBandChain8D`) -/

def accumRadiiMidpoint8D (t0Num tLoNum : Nat) :
    List RationalRadius → SInt → SInt → Nat → Nat → Bool × SInt × SInt × Nat × Nat
  | [], gAcc, lAcc, constAcc, decayAcc => (true, gAcc, lAcc, constAcc, decayAcc)
  | r :: rs, gAcc, lAcc, constAcc, decayAcc =>
    let (ok, om6, om8) := evalOm6Om8Nat r.rNum r.rDen r.rHi t0Num
    if !ok then (false, sZero, sZero, 0, 0) else
    let gNext := sAdd gAcc (sMul r.alpha om8)
    let lNext := sAdd lAcc (sMul (sMulNat r.alpha 6) (sAdd om6 (sNeg om8)))
    if Nat.ble (Nat.mul (Nat.mul 16 T_GRID) r.rDen) (Nat.mul r.rNum tLoNum) then
      accumRadiiMidpoint8D t0Num tLoNum rs gNext lNext constAcc (Nat.add decayAcc r.alpha.mag)
    else
      let rCurv := cdivNat (Nat.mul r.alpha.mag (Nat.mul r.rNum r.rNum))
                           (Nat.mul 4 (Nat.mul r.rDen r.rDen))
      accumRadiiMidpoint8D t0Num tLoNum rs gNext lNext (Nat.add constAcc rCurv) decayAcc

/-- Verifies `0 ≤ cert.toDualProfile t` on `[(t0Num - hNum) / 1024, (t0Num + hNum) / 1024]`. -/
def checkMidpointAt8D (cert : GlobalCert8D) (t0Num hNum : Nat) : Bool :=
  let tTail := Nat.mul cert.sTail cert.sTail
  if !(Nat.ble 1 hNum && Nat.ble (Nat.add T_GRID hNum) t0Num &&
       Nat.ble (Nat.add t0Num hNum) (Nat.mul tTail T_GRID)) then false
  else
    let tLoNum := Nat.sub t0Num hNum
    let sLo := Nat.sqrt (Nat.div tLoNum T_GRID)
    let (uOk, j2_1, om4_1, om6_1) := evalUnitBessel8D t0Num
    if !uOk then false else
    let c6_2 := sMulNat cert.c6 2
    let c4_2 := sMulNat cert.c4 2
    let gInit := sAdd (sOfNat (Nat.mul cert.z0_2 B_LO))
                   (sAdd (sMul c4_2 om4_1) (sMul c6_2 om6_1))
    let lInit := sAdd (sMul (sNeg (sMulNat c4_2 2)) j2_1)
                   (sMul (sMulNat c6_2 4) (sAdd om4_1 (sNeg om6_1)))
    let om4Curv :=
      if Nat.ble (Nat.mul 4 T_GRID) tLoNum then
        cdivNat (Nat.mul (Nat.mul T_GRID c4_2.mag) (Nat.add tLoNum (Nat.mul 3 T_GRID)))
                (Nat.mul sLo (Nat.mul tLoNum tLoNum))
      else cdivNat c4_2.mag 8
    let initConst := if Nat.ble (Nat.mul 16 T_GRID) tLoNum then 0 else cdivNat c6_2.mag 4
    let initDecay := if Nat.ble (Nat.mul 16 T_GRID) tLoNum then Nat.mul 2 c6_2.mag else 0
    let (radsOk, gApp, lApp, constCurv, decayC2) :=
      accumRadiiMidpoint8D t0Num tLoNum cert.rads gInit lInit initConst initDecay
    if !radsOk || gApp.neg then false else
    let mEff := Nat.add om4Curv
      (Nat.add constCurv
        (cdivNat (Nat.mul (Nat.mul T_GRID T_GRID) decayC2) (Nat.mul tLoNum tLoNum)))
    let quadTerm := cdivNat
      (Nat.mul (Nat.mul (Nat.mul (Nat.mul B_LO t0Num) mEff) hNum) hNum)
      (Nat.mul T_GRID T_GRID)
    let rhs := Nat.add (Nat.mul t0Num cert.errG)
                 (Nat.add (Nat.mul hNum (Nat.add lApp.mag cert.errL)) quadTerm)
    Nat.ble rhs (Nat.mul t0Num gApp.mag)

/-- Verifies a contiguous sequence of half-widths `hs` covering `[cur / 1024, targetEnd / 1024]`. -/
def checkBandChain8D (cert : GlobalCert8D) : Nat → Nat → List Nat → Bool
  | cur, targetEnd, [] => Nat.beq cur targetEnd
  | cur, targetEnd, h :: hs =>
    Nat.ble T_GRID cur &&
    checkMidpointAt8D cert (Nat.add cur h) h &&
    checkBandChain8D cert (Nat.add cur (Nat.mul 2 h)) targetEnd hs

end TruthMines.Results.UnitDistanceDensity8D
