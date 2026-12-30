module

public import TruthMines.Results.UnitDistanceDensity24D.IntervalChecker

/-!
# Pure-Kernel Fixed-Point Certificate Verifier for 22D Spectral Dual Profile

Zero-Mathlib executable verifier for:
- `checkGlobalCert22D`: validates rational radii (`r ≥ 1/128`), exact planar hypermetric cuts,
  multiplier aggregation, zero-frequency bound `G(0) ≥ W2_DEN`, near-origin quadratic bound,
  fixed-point evaluation error bounds `(errG, errL)`, and asymptotic tail bound at `sTail`.
- `checkBandChain22D`: verifies contiguous dyadic midpoint Taylor intervals across `[1/2, sTail²)`
  using exact series (`y < 40`) and Hankel asymptotic (`y ≥ 40`) evaluators at scale `B_EVAL = 2^40`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.UnitDistanceDensity22D

open TruthMines.Core.Verification.KernelFixedPoint
open TruthMines.UnitDistanceDensity24D

/-- Global dual certificate record for `ℝ²²` at denominator `W_DEN = 10^13`. -/
structure GlobalCert22D where
  bBoundNum : Nat
  c22 : SInt
  c20 : SInt
  c18 : SInt
  c16 : SInt
  c14 : SInt
  c12 : SInt
  c10 : SInt
  c8 : SInt
  c6 : SInt
  c4 : SInt
  cBesselTwo : SInt
  rads : List RationalRadius
  cuts : List RawPlanarCut
  zZeroScaled : Nat
  mQuadUb : Nat
  errG : Nat
  errL : Nat
  sTail : Nat

def sumRadiiQuadUb22D : List RationalRadius → Nat
  | [] => 0
  | r :: rs =>
    Nat.add (cdivNat (Nat.mul r.alpha.mag (Nat.mul r.rNum r.rNum))
                     (Nat.mul 44 (Nat.mul r.rDen r.rDen)))
            (sumRadiiQuadUb22D rs)

def calcMQuadUb22D (cJ2Mag c4Mag c6Mag c8Mag c10Mag c12Mag c14Mag c16Mag c18Mag c20Mag : Nat)
    (rads : List RationalRadius) : Nat :=
  Nat.add (cdivNat cJ2Mag 8)
    (Nat.add (cdivNat c4Mag 8)
      (Nat.add (cdivNat c6Mag 12)
        (Nat.add (cdivNat c8Mag 16)
          (Nat.add (cdivNat c10Mag 20)
            (Nat.add (cdivNat c12Mag 24)
              (Nat.add (cdivNat c14Mag 28)
                (Nat.add (cdivNat c16Mag 32)
                  (Nat.add (cdivNat c18Mag 36)
                    (Nat.add (cdivNat c20Mag 40)
                      (sumRadiiQuadUb22D rads))))))))))

def sumRadiiTailUb22D (tTail : Nat) : List RationalRadius → Nat
  | [] => 0
  | r :: rs =>
    let pt := Nat.mul r.rNum tTail
    let q := r.rDen
    let term :=
      if Nat.ble (Nat.mul 4 q) pt then
        let q2 := Nat.mul q q
        let q4 := Nat.mul q2 q2
        let q8 := Nat.mul q4 q4
        let q10 := Nat.mul q8 q2
        let pt2 := Nat.mul pt pt
        let pt4 := Nat.mul pt2 pt2
        let pt8 := Nat.mul pt4 pt4
        let pt10 := Nat.mul pt8 pt2
        minNat r.alpha.mag (cdivNat (Nat.mul r.alpha.mag (Nat.mul 3715891200 q10)) pt10)
      else r.alpha.mag
    Nat.add term (sumRadiiTailUb22D tTail rs)

def calcTailUb22D (cJ2Mag c4Mag c6Mag c8Mag c10Mag c12Mag c14Mag c16Mag c18Mag c20Mag sTail : Nat)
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
  let t9 := Nat.mul t8 tTail
  Nat.add (cdivNat cJ2Mag sTail)
    (Nat.add (cdivNat (Nat.mul 2 c4Mag) s3)
      (Nat.add (cdivNat (Nat.mul 8 c6Mag) s5)
        (Nat.add (cdivNat (Nat.mul 24 c8Mag) t3)
          (Nat.add (cdivNat (Nat.mul 384 c10Mag) t4)
            (Nat.add (cdivNat (Nat.mul 3840 c12Mag) t5)
              (Nat.add (cdivNat (Nat.mul 46080 c14Mag) t6)
                (Nat.add (cdivNat (Nat.mul 645120 c16Mag) t7)
                  (Nat.add (cdivNat (Nat.mul 10321920 c18Mag) t8)
                    (Nat.add (cdivNat (Nat.mul 185794560 c20Mag) t9)
                      (sumRadiiTailUb22D tTail rads))))))))))

def checkGlobalCert22D (cert : GlobalCert22D) : Bool :=
  let c22Scaled := sMulNat cert.c22 2
  let c20Scaled := sMulNat cert.c20 2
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
      (sAdd c20Scaled
        (sAdd c18Scaled
          (sAdd c16Scaled
            (sAdd c14Scaled
              (sAdd c12Scaled
                (sAdd c10Scaled
                  (sAdd c8Scaled
                    (sAdd c6Scaled
                      (sAdd c4Scaled (sumAlpha cert.rads))))))))))
  Nat.ble 4 cert.sTail &&
  Nat.ble (Nat.mul cert.sTail cert.sTail) T_TAIL_MAX &&
  checkAllRadii cert.rads &&
  Nat.beq (countUnitRadii cert.rads) 1 &&
  checkAllPlanarCuts cert.rads cert.cuts &&
  sEq (sAdd (sOfNat (Nat.mul 2 cert.bBoundNum)) (allCutsSumAt 0 cert.cuts))
      (sOfNat cert.zZeroScaled) &&
  checkRadiiAggregation c22Scaled cert.cuts 0 cert.rads &&
  sGeNat gZero W2_DEN &&
  Nat.ble (calcMQuadUb22D cJ2Scaled.mag c4Scaled.mag c6Scaled.mag c8Scaled.mag
            c10Scaled.mag c12Scaled.mag c14Scaled.mag c16Scaled.mag c18Scaled.mag
            c20Scaled.mag cert.rads)
          cert.mQuadUb &&
  Nat.ble cert.mQuadUb (Nat.mul 4 W2_DEN) &&
  Nat.ble (Nat.add (Nat.mul 448000 cJ2Scaled.mag)
            (Nat.add (Nat.mul 5440 c4Scaled.mag)
              (Nat.add (Nat.mul 2000 c6Scaled.mag)
                (Nat.add (Nat.mul 120 c8Scaled.mag)
                  (Nat.add (Nat.mul 70 c10Scaled.mag)
                    (Nat.add (Nat.mul 16 c12Scaled.mag)
                      (Nat.add (Nat.mul 12 c14Scaled.mag)
                        (Nat.add (Nat.mul 8 c16Scaled.mag)
                          (Nat.add (Nat.mul 8 c18Scaled.mag)
                            (Nat.add (Nat.mul 8 c20Scaled.mag)
                                     (Nat.mul 8 sMag)))))))))))
          cert.errG &&
  Nat.ble (Nat.add (Nat.mul 345600000 cJ2Scaled.mag)
            (Nat.add (Nat.mul 896000 c4Scaled.mag)
              (Nat.add (Nat.mul 29760 c6Scaled.mag)
                (Nat.add (Nat.mul 12720 c8Scaled.mag)
                  (Nat.add (Nat.mul 1520 c10Scaled.mag)
                    (Nat.add (Nat.mul 860 c12Scaled.mag)
                      (Nat.add (Nat.mul 336 c14Scaled.mag)
                        (Nat.add (Nat.mul 280 c16Scaled.mag)
                          (Nat.add (Nat.mul 256 c18Scaled.mag)
                            (Nat.add (Nat.mul 288 c20Scaled.mag)
                                     (Nat.mul 320 sMag)))))))))))
          cert.errL &&
  Nat.ble (calcTailUb22D cJ2Scaled.mag c4Scaled.mag c6Scaled.mag c8Scaled.mag
            c10Scaled.mag c12Scaled.mag c14Scaled.mag c16Scaled.mag c18Scaled.mag
            c20Scaled.mag cert.sTail cert.rads)
          cert.zZeroScaled

/-! ### Bessel & Spherical Profile Fixed-Point Evaluators at Scale `B_EVAL = 2^40` -/

def evalUnitBessel22D (t0Num : Nat) :
    Bool × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt :=
  let (ok, j1, j2, om4, om6, om8, om10, om12, om14, om16, om18, om20, _) := evalUnitBessel24D t0Num
  (ok, j1, j2, om4, om6, om8, om10, om12, om14, om16, om18, om20)

def refOm2022Series22D (u w : Nat) : Bool × SInt × SInt :=
  let om20 := evalSeriesUW 10 om20EvenDens om20OddDens u w
  let om22 := evalSeriesUW 11 om22EvenDens om22OddDens u w
  (true, om20, om22)

def evalOm20Om22With22D
    (serFn : Nat → Nat → Bool × SInt × SInt)
    (wFn : Nat → Nat)
    (hankelFn : Nat → Nat → Nat → Nat → Bool × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt)
    (rNum rDen rHi t0Num : Nat) : Bool × SInt × SInt :=
  let n := Nat.mul rNum t0Num
  let dy := Nat.mul T_GRID rDen
  if !(Nat.ble (Nat.mul 40 dy) n) then
    let u := Nat.div (Nat.mul B_SER (Nat.mul n n)) (Nat.mul 4 (Nat.mul dy dy))
    serFn u (wFn (Nat.mul u u))
  else
    let (ok, _, _, _, _, _, _, _, _, _, _, om20, om22, _) := hankelFn rHi t0Num n dy
    (ok, om20, om22)

def evalOm20Om22Nat (rNum rDen rHi t0Num : Nat) : Bool × SInt × SInt :=
  evalOm20Om22With22D refOm2022Series22D (fun x => Nat.div x B_SER) evalHankelLarge24D rNum rDen rHi t0Num

/-! ### Midpoint Taylor Verifier (`checkMidpointAt22D`, `checkBandChain22D`) -/

def accumRadiiMidpoint22D (t0Num tLoNum : Nat) :
    List RationalRadius → SInt → SInt → Nat → Nat → Bool × SInt × SInt × Nat × Nat
  | [], gAcc, lAcc, constAcc, decayAcc => (true, gAcc, lAcc, constAcc, decayAcc)
  | r :: rs, gAcc, lAcc, constAcc, decayAcc =>
    let (ok, om20, om22) := evalOm20Om22Nat r.rNum r.rDen r.rHi t0Num
    if !ok then (false, sZero, sZero, 0, 0) else
    let gNext := sAdd gAcc (sMul r.alpha om22)
    let lNext := sAdd lAcc (sMul (sMulNat r.alpha 20) (sAdd om20 (sNeg om22)))
    if Nat.ble (Nat.mul (Nat.mul 16 T_GRID) r.rDen) (Nat.mul r.rNum tLoNum) then
      accumRadiiMidpoint22D t0Num tLoNum rs gNext lNext constAcc
        (Nat.add decayAcc (Nat.mul 3 r.alpha.mag))
    else
      let rCurv := cdivNat (Nat.mul r.alpha.mag (Nat.mul r.rNum r.rNum))
                           (Nat.mul 4 (Nat.mul r.rDen r.rDen))
      accumRadiiMidpoint22D t0Num tLoNum rs gNext lNext (Nat.add constAcc rCurv) decayAcc

def checkMidpointWith22D
    (sqrtFn : Nat → Nat)
    (unitFn : Nat → Bool × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt)
    (accumFn : Nat → Nat → List RationalRadius → SInt → SInt → Nat → Nat → Bool × SInt × SInt × Nat × Nat)
    (cert : GlobalCert22D) (t0Num hNum : Nat) : Bool :=
  let tTail := Nat.mul cert.sTail cert.sTail
  if !(Nat.ble 1 hNum && Nat.ble (Nat.add T_HALF hNum) t0Num &&
       Nat.ble (Nat.add t0Num hNum) (Nat.mul tTail T_GRID)) then false
  else
    let tLoNum := Nat.sub t0Num hNum
    let sLo := sqrtFn (Nat.div tLoNum T_GRID)
    let (uOk, j1Val, j2Val, om4Val, om6Val, om8Val, om10Val, om12Val, om14Val, om16Val, om18Val, om20Val) :=
      unitFn t0Num
    if !uOk then false else
    let cJ2Scaled := sMulNat cert.cBesselTwo 2
    let c4Scaled := sMulNat cert.c4 2
    let c6Scaled := sMulNat cert.c6 2
    let c8Scaled := sMulNat cert.c8 2
    let c10Scaled := sMulNat cert.c10 2
    let c12Scaled := sMulNat cert.c12 2
    let c14Scaled := sMulNat cert.c14 2
    let c16Scaled := sMulNat cert.c16 2
    let c18Scaled := sMulNat cert.c18 2
    let c20Scaled := sMulNat cert.c20 2
    let gInit := sAdd (sOfNat (Nat.mul cert.zZeroScaled B_EVAL))
                   (sAdd (sMul cJ2Scaled j2Val)
                     (sAdd (sMul c4Scaled om4Val)
                       (sAdd (sMul c6Scaled om6Val)
                         (sAdd (sMul c8Scaled om8Val)
                           (sAdd (sMul c10Scaled om10Val)
                             (sAdd (sMul c12Scaled om12Val)
                               (sAdd (sMul c14Scaled om14Val)
                                 (sAdd (sMul c16Scaled om16Val)
                                   (sAdd (sMul c18Scaled om18Val)
                                         (sMul c20Scaled om20Val))))))))))
    let tj1 := sTdivNat (sMulNat j1Val t0Num) T_GRID
    let lJ2 := sAdd tj1 (sNeg (sMulNat j2Val 2))
    let lInit := sAdd (sMul cJ2Scaled lJ2)
                   (sAdd (sMul (sNeg (sMulNat c4Scaled 2)) j2Val)
                     (sAdd (sMul (sMulNat c6Scaled 4) (sAdd om4Val (sNeg om6Val)))
                       (sAdd (sMul (sMulNat c8Scaled 6) (sAdd om6Val (sNeg om8Val)))
                         (sAdd (sMul (sMulNat c10Scaled 8) (sAdd om8Val (sNeg om10Val)))
                           (sAdd (sMul (sMulNat c12Scaled 10) (sAdd om10Val (sNeg om12Val)))
                             (sAdd (sMul (sMulNat c14Scaled 12) (sAdd om12Val (sNeg om14Val)))
                               (sAdd (sMul (sMulNat c16Scaled 14) (sAdd om14Val (sNeg om16Val)))
                                 (sAdd (sMul (sMulNat c18Scaled 16) (sAdd om16Val (sNeg om18Val)))
                                       (sMul (sMulNat c20Scaled 18) (sAdd om18Val (sNeg om20Val)))))))))))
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
                        (Nat.add (cdivNat c16Scaled.mag 4)
                          (Nat.add (cdivNat c18Scaled.mag 4)
                                   (cdivNat c20Scaled.mag 4))))))))
    let initDecay :=
      if Nat.ble (Nat.mul 16 T_GRID) tLoNum then
        Nat.add (Nat.mul 2 c6Scaled.mag)
          (Nat.add c8Scaled.mag
            (Nat.add c10Scaled.mag
              (Nat.add c12Scaled.mag
                (Nat.add (Nat.mul 2 c14Scaled.mag)
                  (Nat.add (Nat.mul 2 c16Scaled.mag)
                    (Nat.add (Nat.mul 2 c18Scaled.mag)
                             (Nat.mul 2 c20Scaled.mag)))))))
      else 0
    let (radsOk, gApp, lApp, constCurv, decayCurv) :=
      accumFn t0Num tLoNum cert.rads gInit lInit initConst initDecay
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

def checkMidpointAt22D (cert : GlobalCert22D) (t0Num hNum : Nat) : Bool :=
  checkMidpointWith22D Nat.sqrt evalUnitBessel22D accumRadiiMidpoint22D cert t0Num hNum

def checkBandChain22D (cert : GlobalCert22D) : Nat → Nat → List Nat → Bool
  | cur, targetEnd, [] => Nat.beq cur targetEnd
  | cur, targetEnd, h :: hs =>
    Nat.ble T_HALF cur &&
    checkMidpointAt22D cert (Nat.add cur h) h &&
    checkBandChain22D cert (Nat.add cur (Nat.mul 2 h)) targetEnd hs

end TruthMines.UnitDistanceDensity22D
