module

public import TruthMines.Core.Verification.KernelFixedPoint
public import TruthMines.Core.Verification.BesselFixedPoint

/-!
# Pure-Kernel Fixed-Point Interval Checker for `ℝ¹⁵`

Zero-Mathlib Lean 4 verifier (using only `Nat`, `Bool`, `List`, `TruthMines.Core.Verification.KernelFixedPoint`,
and `TruthMines.Core.Verification.BesselFixedPoint`) for the 15D unit-distance-avoiding dual certificate:

1. Collinear three-point hypermetric cuts `(0, i / coordDen, (i + j) / coordDen)` with integer
   weights `b = (1, -1, 1)` and rational radii `rNum / rDen` checked by cross-multiplied integer
   equality.
2. Evaluates `(Ω₃, Ω₅, Ω₇, Ω₉, Ω₁₁, Ω₁₃, Ω₁₅)` across `(0, ∞)` at scale `B_EVAL = 2^37` by
   combining 30-term positive even/odd nested-ratio Horner series at scale `2^60` on `(0, 11)`
   with range-reduced `2^31`-scale `(sin, cos)` Horner evaluation lifted to `2^37` on `[11, ∞)`.
3. Certifies zero-frequency normalization `H(0) ≥ 1`, near-origin `(0, 1]` quadratic positivity,
   contiguous dyadic midpoint Taylor verification across `[1, tTail]` at grid resolution
   `1 / 65536` with decaying curvatures, and `[tTail, ∞)` asymptotic tail positivity.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.UnitDistanceDensity15D

export TruthMines.Core.Verification.KernelFixedPoint (
  B_HI B_LO HI_TO_LO PI_HALF_HI PI_FOURTH_HI
  SInt cdivNat minNat
  sZero sOfNat sNegNat sSigned sNeg sDiffNat sAdd sSub sMul sMulNat sTdivNat sEq sGeNat
  listLenNat listNthNat
  SinCosVal evalFromU evalFromQ evalSinCosNat
)

export TruthMines.Core.Verification.BesselFixedPoint (B_SER evalPosHorner)

/-- Common denominator `10^12` for rational dual multipliers. -/
def W_DEN : Nat := 1000000000000

/-- Doubled denominator `2 * 10^12` for `2 * W_DEN * H(t)`. -/
def W2_DEN : Nat := 2000000000000

/-- Dyadic grid denominator `65536` (`2^16`) for interval endpoints and midpoints `t = tNum / 65536`. -/
def T_GRID : Nat := 65536

/-- Maximum admissible tail cutoff `4096` (`4096 ≤ 26213` for `evalSinCosNat`). -/
def T_TAIL_MAX : Nat := 4096

/-- Fixed-point evaluation scale `2^37 = 64 * B_LO` for all 15D spherical profile evaluators. -/
def B_EVAL : Nat := 137438953472

/-- Exact scale multiplier `B_EVAL / B_LO = 64`. -/
def LO_TO_EVAL : Nat := 64

/-- Exact scale divisor `B_SER / B_EVAL = 2^23`. -/
def SER_TO_EVAL : Nat := 8388608

def om3EvenDens  : List Nat := [30, 756, 4290, 14280, 35910, 75900, 142506, 245520, 396270, 607620, 893970, 1271256, 1756950, 2370060]
def om3OddDens   : List Nat := [210, 1980, 8190, 23256, 53130, 105300, 188790, 314160, 493506, 740460, 1070190, 1499400, 2046330, 2730756]
def om5EvenDens  : List Nat := [70, 1188, 5850, 18088, 43470, 89100, 163618, 277200, 441558, 669940, 977130, 1379448, 1894750, 2542428]
def om5OddDens   : List Nat := [378, 2860, 10710, 28728, 63250, 122148, 214830, 352240, 546858, 812700, 1165318, 1621800, 2200770, 2922388]
def om7EvenDens  : List Nat := [126, 1716, 7650, 22344, 51750, 103356, 186186, 310800, 489294, 735300, 1063986, 1492056, 2037750, 2720844]
def om7OddDens   : List Nat := [594, 3900, 13566, 34776, 74250, 140244, 242550, 392496, 602946, 888300, 1264494, 1749000, 2360826, 3120516]
def om9EvenDens  : List Nat := [198, 2340, 9690, 27048, 60750, 118668, 210210, 346320, 539478, 803700, 1154538, 1609080, 2185950, 2905308]
def om9OddDens   : List Nat := [858, 5100, 16758, 41400, 86130, 159588, 271950, 434928, 661770, 967260, 1367718, 1881000, 2526498, 3325140]
def om11EvenDens : List Nat := [286, 3060, 11970, 32200, 70470, 135036, 235690, 383760, 592110, 875140, 1248786, 1730520, 2339350, 3095820]
def om11OddDens  : List Nat := [1170, 6460, 20286, 48600, 98890, 180180, 303030, 479536, 723330, 1049580, 1474990, 2017800, 2697786, 3536260]
def om13EvenDens : List Nat := [390, 3876, 14490, 37800, 80910, 152460, 262626, 423120, 647190, 949620, 1346730, 1856376, 2497950, 3292380]
def om13OddDens  : List Nat := [1530, 7980, 24150, 56376, 112530, 202020, 335790, 526320, 787626, 1135260, 1586310, 2159400, 2874690, 3753876]
def om15EvenDens : List Nat := [510, 4788, 17250, 43848, 92070, 170940, 291018, 464400, 704718, 1027140, 1448370, 1986648, 2661750, 3494988]
def om15OddDens  : List Nat := [1938, 9660, 28350, 64728, 127050, 225108, 370230, 575280, 854658, 1224300, 1701678, 2305800, 3057210, 3977988]

def evenDensOf (d : Nat) : List Nat :=
  if Nat.beq d 3 then om3EvenDens
  else if Nat.beq d 5 then om5EvenDens
  else if Nat.beq d 7 then om7EvenDens
  else if Nat.beq d 9 then om9EvenDens
  else if Nat.beq d 11 then om11EvenDens
  else if Nat.beq d 13 then om13EvenDens
  else om15EvenDens

def oddDensOf (d : Nat) : List Nat :=
  if Nat.beq d 3 then om3OddDens
  else if Nat.beq d 5 then om5OddDens
  else if Nat.beq d 7 then om7OddDens
  else if Nat.beq d 9 then om9OddDens
  else if Nat.beq d 11 then om11OddDens
  else if Nat.beq d 13 then om13OddDens
  else om15OddDens

/-! ### Certificate Data Structures -/

structure CollinearTripleCut where
  iNum : Nat
  jNum : Nat
  coordDen : Nat
  weightNum : Nat
  idx1 : Nat
  idx2 : Nat
  idxSum : Nat

structure RationalRadius where
  rNum : Nat
  rDen : Nat
  rHi : Nat
  alpha : SInt

structure GlobalCert15D where
  bBoundNum : Nat
  c15 : SInt
  c13 : SInt
  c11 : SInt
  c9 : SInt
  c7 : SInt
  c5 : SInt
  c3 : SInt
  zZeroScaled : Nat
  mQuadUb : Nat
  smallRQuad2 : Nat
  unitA2Mag : Nat
  errG : Nat
  errL : Nat
  tTail : Nat
  cuts : List CollinearTripleCut
  rads : List RationalRadius

/-! ### Global Certificate Verification (`checkGlobalCert15D`) -/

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

def checkRadiusMatch (rads : List RationalRadius) (idx num den : Nat) : Bool :=
  match listNthNat rads 0 idx with
  | some r => Nat.beq (Nat.mul r.rNum den) (Nat.mul num r.rDen)
  | none => false

def checkSingleCollinearCut (rads : List RationalRadius) (c : CollinearTripleCut) : Bool :=
  Nat.ble 1 c.iNum &&
  Nat.ble 1 c.jNum &&
  Nat.ble 1 c.coordDen &&
  checkRadiusMatch rads c.idx1 c.iNum c.coordDen &&
  checkRadiusMatch rads c.idx2 c.jNum c.coordDen &&
  checkRadiusMatch rads c.idxSum (Nat.add c.iNum c.jNum) c.coordDen

def checkAllCollinearCuts (rads : List RationalRadius) : List CollinearTripleCut → Bool
  | [] => true
  | c :: cs => checkSingleCollinearCut rads c && checkAllCollinearCuts rads cs

def sumCutsWeight2 : List CollinearTripleCut → Nat
  | [] => 0
  | c :: cs => Nat.add (Nat.mul 2 c.weightNum) (sumCutsWeight2 cs)

def cutAlpha2At (idx : Nat) (c : CollinearTripleCut) : SInt :=
  let w2 := Nat.mul 2 c.weightNum
  let t1 := if Nat.beq idx c.idx1 then sOfNat w2 else sZero
  let t2 := if Nat.beq idx c.idx2 then sOfNat w2 else sZero
  let t3 := if Nat.beq idx c.idxSum then sNegNat w2 else sZero
  sAdd t1 (sAdd t2 t3)

def allCutsAlpha2At (idx : Nat) : List CollinearTripleCut → SInt
  | [] => sZero
  | c :: cs => sAdd (cutAlpha2At idx c) (allCutsAlpha2At idx cs)

def checkRadiiAggregation (c15Scaled : SInt) (cuts : List CollinearTripleCut) :
    Nat → List RationalRadius → Bool
  | _, [] => true
  | idx, r :: rs =>
    let base := if Nat.beq r.rNum r.rDen then c15Scaled else sZero
    sEq (sAdd base (allCutsAlpha2At idx cuts)) r.alpha &&
    checkRadiiAggregation c15Scaled cuts (Nat.add idx 1) rs

def sumAlpha : List RationalRadius → SInt
  | [] => sZero
  | r :: rs => sAdd r.alpha (sumAlpha rs)

def sumAlphaMag : List RationalRadius → Nat
  | [] => 0
  | r :: rs => Nat.add r.alpha.mag (sumAlphaMag rs)

def sumRadiiQuadUb15D : List RationalRadius → Nat
  | [] => 0
  | r :: rs =>
    Nat.add (cdivNat (Nat.mul r.alpha.mag (Nat.mul r.rNum r.rNum))
                     (Nat.mul 30 (Nat.mul r.rDen r.rDen)))
            (sumRadiiQuadUb15D rs)

def calcMQuadUb15D (c3Mag c5Mag c7Mag c9Mag c11Mag c13Mag : Nat)
    (rads : List RationalRadius) : Nat :=
  Nat.add (cdivNat c3Mag 6)
    (Nat.add (cdivNat c5Mag 10)
      (Nat.add (cdivNat c7Mag 14)
        (Nat.add (cdivNat c9Mag 18)
          (Nat.add (cdivNat c11Mag 22)
            (Nat.add (cdivNat c13Mag 26)
              (sumRadiiQuadUb15D rads))))))

def calcSmallRQuad2 : List RationalRadius → Nat
  | [] => 0
  | r :: rs =>
    let term :=
      if Nat.beq r.rNum r.rDen then 0
      else cdivNat (Nat.mul r.alpha.mag (Nat.mul r.rNum r.rNum))
                   (Nat.mul 15 (Nat.mul r.rDen r.rDen))
    Nat.add term (calcSmallRQuad2 rs)

def calcUnitA2Mag : List RationalRadius → Nat
  | [] => 0
  | r :: rs =>
    let term := if Nat.beq r.rNum r.rDen then r.alpha.mag else 0
    Nat.add term (calcUnitA2Mag rs)

def sumRadiiTailUb15D (tTail : Nat) : List RationalRadius → Nat
  | [] => 0
  | r :: rs =>
    let pt := Nat.mul r.rNum tTail
    let q := r.rDen
    let q2 := Nat.mul q q
    let q3 := Nat.mul q2 q
    let q4 := Nat.mul q2 q2
    let q5 := Nat.mul q4 q
    let q6 := Nat.mul q3 q3
    let q7 := Nat.mul q6 q
    let p2 := Nat.mul pt pt
    let p3 := Nat.mul p2 pt
    let p4 := Nat.mul p2 p2
    let p5 := Nat.mul p4 pt
    let p6 := Nat.mul p3 p3
    let poly :=
      Nat.add p6
        (Nat.add (Nat.mul 21 (Nat.mul p5 q))
          (Nat.add (Nat.mul 210 (Nat.mul p4 q2))
            (Nat.add (Nat.mul 1260 (Nat.mul p3 q3))
              (Nat.add (Nat.mul 4725 (Nat.mul p2 q4))
                (Nat.add (Nat.mul 10395 (Nat.mul pt q5))
                         (Nat.mul 10395 q6))))))
    let num := Nat.mul r.alpha.mag (Nat.mul 135135 (Nat.mul q7 poly))
    let den := Nat.mul (Nat.mul p6 p6) pt
    Nat.add (minNat r.alpha.mag (cdivNat num den)) (sumRadiiTailUb15D tTail rs)

def omUb15D (mag d k : Nat) : Nat :=
  let k2 := Nat.mul k k
  let k3 := Nat.mul k2 k
  if Nat.beq d 3 then minNat mag (cdivNat mag k)
  else if Nat.beq d 5 then
    minNat mag (cdivNat (Nat.mul mag (Nat.mul 3 (Nat.add k 1))) k3)
  else
    let k4 := Nat.mul k2 k2
    let k5 := Nat.mul k3 k2
    if Nat.beq d 7 then
      let poly := Nat.add k2 (Nat.add (Nat.mul 3 k) 3)
      minNat mag (cdivNat (Nat.mul mag (Nat.mul 15 poly)) k5)
    else
      let k7 := Nat.mul k5 k2
      if Nat.beq d 9 then
        let poly := Nat.add k3 (Nat.add (Nat.mul 6 k2) (Nat.add (Nat.mul 15 k) 15))
        minNat mag (cdivNat (Nat.mul mag (Nat.mul 105 poly)) k7)
      else
        let k9 := Nat.mul k7 k2
        if Nat.beq d 11 then
          let poly := Nat.add k4 (Nat.add (Nat.mul 10 k3)
                        (Nat.add (Nat.mul 45 k2) (Nat.add (Nat.mul 105 k) 105)))
          minNat mag (cdivNat (Nat.mul mag (Nat.mul 945 poly)) k9)
        else
          let k11 := Nat.mul k9 k2
          let u13 :=
            let poly := Nat.add k5 (Nat.add (Nat.mul 15 k4)
                          (Nat.add (Nat.mul 105 k3)
                            (Nat.add (Nat.mul 420 k2) (Nat.add (Nat.mul 945 k) 945))))
            minNat mag (cdivNat (Nat.mul mag (Nat.mul 10395 poly)) k11)
          if Nat.beq d 13 then u13
          else
            let k6 := Nat.mul k3 k3
            let k13 := Nat.mul k11 k2
            let u15 :=
              let poly := Nat.add k6 (Nat.add (Nat.mul 21 k5)
                            (Nat.add (Nat.mul 210 k4)
                              (Nat.add (Nat.mul 1260 k3)
                                (Nat.add (Nat.mul 4725 k2)
                                  (Nat.add (Nat.mul 10395 k) 10395)))))
              minNat mag (cdivNat (Nat.mul mag (Nat.mul 135135 poly)) k13)
            if Nat.beq d 15 then u15
            else minNat mag (cdivNat (Nat.mul 195 (Nat.add u15 u13)) k2)

def calcTailUb15D (c3Mag c5Mag c7Mag c9Mag c11Mag c13Mag tTail : Nat)
    (rads : List RationalRadius) : Nat :=
  Nat.add (omUb15D c3Mag 3 tTail)
    (Nat.add (omUb15D c5Mag 5 tTail)
      (Nat.add (omUb15D c7Mag 7 tTail)
        (Nat.add (omUb15D c9Mag 9 tTail)
          (Nat.add (omUb15D c11Mag 11 tTail)
            (Nat.add (omUb15D c13Mag 13 tTail)
              (sumRadiiTailUb15D tTail rads))))))

def checkGlobalCert15D (cert : GlobalCert15D) : Bool :=
  let c15Scaled := sMulNat cert.c15 2
  let c13Scaled := sMulNat cert.c13 2
  let c11Scaled := sMulNat cert.c11 2
  let c9Scaled  := sMulNat cert.c9 2
  let c7Scaled  := sMulNat cert.c7 2
  let c5Scaled  := sMulNat cert.c5 2
  let c3Scaled  := sMulNat cert.c3 2
  let sMag := sumAlphaMag cert.rads
  let gZero :=
    sAdd (sOfNat cert.zZeroScaled)
      (sAdd c13Scaled
        (sAdd c11Scaled
          (sAdd c9Scaled
            (sAdd c7Scaled
              (sAdd c5Scaled
                (sAdd c3Scaled (sumAlpha cert.rads)))))))
  Nat.ble 1 cert.tTail &&
  Nat.ble cert.tTail T_TAIL_MAX &&
  checkAllRadii cert.rads &&
  Nat.beq (countUnitRadii cert.rads) 1 &&
  checkAllCollinearCuts cert.rads cert.cuts &&
  Nat.beq (Nat.add cert.zZeroScaled (sumCutsWeight2 cert.cuts))
          (Nat.mul 2 cert.bBoundNum) &&
  checkRadiiAggregation c15Scaled cert.cuts 0 cert.rads &&
  sGeNat gZero W2_DEN &&
  Nat.ble (calcMQuadUb15D c3Scaled.mag c5Scaled.mag c7Scaled.mag
            c9Scaled.mag c11Scaled.mag c13Scaled.mag cert.rads)
          cert.mQuadUb &&
  Nat.ble cert.mQuadUb W2_DEN &&
  Nat.ble (calcSmallRQuad2 cert.rads) cert.smallRQuad2 &&
  Nat.ble (calcUnitA2Mag cert.rads) cert.unitA2Mag &&
  Nat.ble (Nat.mul 35
            (Nat.add c3Scaled.mag
              (Nat.add c5Scaled.mag
                (Nat.add c7Scaled.mag
                  (Nat.add c9Scaled.mag
                    (Nat.add c11Scaled.mag
                      (Nat.add c13Scaled.mag sMag)))))))
          cert.errG &&
  Nat.ble (Nat.add (Nat.mul 355 c3Scaled.mag)
            (Nat.add (Nat.mul 210 c5Scaled.mag)
              (Nat.add (Nat.mul 350 c7Scaled.mag)
                (Nat.add (Nat.mul 490 c9Scaled.mag)
                  (Nat.add (Nat.mul 630 c11Scaled.mag)
                    (Nat.add (Nat.mul 770 c13Scaled.mag)
                             (Nat.mul 910 sMag)))))))
          cert.errL &&
  Nat.ble (calcTailUb15D c3Scaled.mag c5Scaled.mag c7Scaled.mag
            c9Scaled.mag c11Scaled.mag c13Scaled.mag cert.tTail cert.rads)
          cert.zZeroScaled

/-! ### Spherical Profile Fixed-Point Evaluators at Scale `B_EVAL = 2^37` -/

def evalSeriesEval15D (d u w : Nat) : SInt :=
  let ev := evalPosHorner w (evenDensOf d)
  let od := Nat.div (Nat.mul u (evalPosHorner w (oddDensOf d))) (Nat.mul d B_SER)
  if Nat.ble od ev then sOfNat (Nat.div (Nat.sub ev od) SER_TO_EVAL)
  else ⟨true, Nat.div (Nat.sub od ev) SER_TO_EVAL⟩

def evalOmegaLarge15D (d n dy : Nat) (sVal cVal : SInt) : SInt :=
  if Nat.beq d 3 then
    sTdivNat (sMulNat sVal (Nat.mul dy LO_TO_EVAL)) n
  else
    let n2 := Nat.mul n n
    let dy2 := Nat.mul dy dy
    if Nat.beq d 5 then
      let inner := sSub (sMulNat sVal dy) (sMulNat cVal n)
      sTdivNat (sMulNat inner (Nat.mul 3 (Nat.mul dy2 LO_TO_EVAL))) (Nat.mul n2 n)
    else if Nat.beq d 7 then
      let pSin := sDiffNat (Nat.mul 3 dy2) n2
      let inner := sSub (sMul (sMulNat sVal dy) pSin)
                        (sMulNat cVal (Nat.mul 3 (Nat.mul n dy2)))
      sTdivNat (sMulNat inner (Nat.mul 15 (Nat.mul dy2 LO_TO_EVAL)))
               (Nat.mul (Nat.mul n2 n2) n)
    else
      let dy4 := Nat.mul dy2 dy2
      let n4 := Nat.mul n2 n2
      if Nat.beq d 9 then
        let pSin := sDiffNat (Nat.mul 15 dy2) (Nat.mul 6 n2)
        let pCos := sDiffNat (Nat.mul 15 dy2) n2
        let inner := sSub (sMul (sMulNat sVal dy) pSin)
                          (sMul (sMulNat cVal n) pCos)
        sTdivNat (sMulNat inner (Nat.mul 105 (Nat.mul dy4 LO_TO_EVAL)))
                 (Nat.mul (Nat.mul n4 n2) n)
      else if Nat.beq d 11 then
        let pSin := sDiffNat (Nat.add (Nat.mul 105 dy4) n4)
                             (Nat.mul 45 (Nat.mul n2 dy2))
        let pCos := sDiffNat (Nat.mul 105 dy2) (Nat.mul 10 n2)
        let inner := sSub (sMul sVal pSin)
                          (sMul (sMulNat cVal (Nat.mul n dy)) pCos)
        sTdivNat (sMulNat inner (Nat.mul 945 (Nat.mul (Nat.mul dy4 dy) LO_TO_EVAL)))
                 (Nat.mul (Nat.mul n4 n4) n)
      else
        let dy6 := Nat.mul dy4 dy2
        let n6 := Nat.mul n4 n2
        if Nat.beq d 13 then
          let pSin := sDiffNat (Nat.add (Nat.mul 945 dy4) (Nat.mul 15 n4))
                               (Nat.mul 420 (Nat.mul n2 dy2))
          let pCos := sDiffNat (Nat.add (Nat.mul 945 dy4) n4)
                               (Nat.mul 105 (Nat.mul n2 dy2))
          let inner := sSub (sMul (sMulNat sVal dy) pSin)
                            (sMul (sMulNat cVal n) pCos)
          sTdivNat (sMulNat inner (Nat.mul 10395 (Nat.mul dy6 LO_TO_EVAL)))
                   (Nat.mul (Nat.mul n6 n4) n)
        else
          let pSin := sDiffNat (Nat.add (Nat.mul 10395 dy6) (Nat.mul 210 (Nat.mul n4 dy2)))
                               (Nat.add (Nat.mul 4725 (Nat.mul n2 dy4)) n6)
          let pCos := sDiffNat (Nat.add (Nat.mul 10395 dy4) (Nat.mul 21 n4))
                               (Nat.mul 1260 (Nat.mul n2 dy2))
          let inner := sSub (sMul sVal pSin)
                            (sMul (sMulNat cVal (Nat.mul n dy)) pCos)
          sTdivNat (sMulNat inner (Nat.mul 135135 (Nat.mul (Nat.mul dy6 dy) LO_TO_EVAL)))
                   (Nat.mul (Nat.mul n6 n6) n)

def evalOmPair15D (dLo dHi rNum rDen rHi t0Num : Nat) : Bool × SInt × SInt :=
  let n := Nat.mul rNum t0Num
  let dy := Nat.mul T_GRID rDen
  if !(Nat.ble (Nat.mul 11 dy) n) then
    let u := Nat.div (Nat.mul B_SER (Nat.mul n n)) (Nat.mul 2 (Nat.mul dy dy))
    let w := Nat.div (Nat.mul u u) B_SER
    (true, evalSeriesEval15D dLo u w, evalSeriesEval15D dHi u w)
  else
    let sc := evalSinCosNat T_GRID rHi t0Num
    if !sc.ok then (false, sZero, sZero)
    else
      let sVal := sSigned (!sc.sinNeg) sc.sinMag
      let cVal := sSigned (!sc.cosNeg) sc.cosMag
      (true, evalOmegaLarge15D dLo n dy sVal cVal, evalOmegaLarge15D dHi n dy sVal cVal)

/-! ### Midpoint Taylor Verifier (`checkMidpointAt15D`, `checkBandChain15D`) -/

def curvTerm15D (mag d k : Nat) : Nat :=
  minNat (cdivNat mag d) (Nat.add (omUb15D mag d k) (omUb15D mag (Nat.add d 2) k))

def mSecondDerivUb15D (cert : GlobalCert15D) (c3Mag c5Mag c7Mag c9Mag c11Mag c13Mag tLoNum : Nat) :
    Nat :=
  let k := Nat.div tLoNum T_GRID
  Nat.add cert.smallRQuad2
    (Nat.add (curvTerm15D c3Mag 3 k)
      (Nat.add (curvTerm15D c5Mag 5 k)
        (Nat.add (curvTerm15D c7Mag 7 k)
          (Nat.add (curvTerm15D c9Mag 9 k)
            (Nat.add (curvTerm15D c11Mag 11 k)
              (Nat.add (curvTerm15D c13Mag 13 k)
                       (curvTerm15D cert.unitA2Mag 15 k)))))))

def accumRadiiMidpoint15D (t0Num : Nat) :
    List RationalRadius → SInt → SInt → Bool × SInt × SInt
  | [], gAcc, lAcc => (true, gAcc, lAcc)
  | r :: rs, gAcc, lAcc =>
    let (ok, om13, om15) := evalOmPair15D 13 15 r.rNum r.rDen r.rHi t0Num
    if !ok then (false, sZero, sZero)
    else
      let gNext := sAdd gAcc (sMul r.alpha om15)
      let lNext := sAdd lAcc (sMul (sMulNat r.alpha 13) (sSub om13 om15))
      accumRadiiMidpoint15D t0Num rs gNext lNext

def checkMidpointAt15D (cert : GlobalCert15D) (t0Num hNum : Nat) : Bool :=
  if !(Nat.ble 1 hNum &&
       Nat.ble (Nat.add T_GRID hNum) t0Num &&
       Nat.ble (Nat.add t0Num hNum) (Nat.mul cert.tTail T_GRID)) then false
  else
    let tLoNum := Nat.sub t0Num hNum
    let sc1 := evalSinCosNat T_GRID B_HI t0Num
    if !sc1.ok then false
    else
      let c1Eval := sMulNat (sSigned (!sc1.cosNeg) sc1.cosMag) LO_TO_EVAL
      let (ok35, om3Val, om5Val) := evalOmPair15D 3 5 1 1 B_HI t0Num
      let (ok79, om7Val, om9Val) := evalOmPair15D 7 9 1 1 B_HI t0Num
      let (ok1113, om11Val, om13Val) := evalOmPair15D 11 13 1 1 B_HI t0Num
      if !(ok35 && ok79 && ok1113) then false
      else
        let c13Scaled := sMulNat cert.c13 2
        let c11Scaled := sMulNat cert.c11 2
        let c9Scaled  := sMulNat cert.c9 2
        let c7Scaled  := sMulNat cert.c7 2
        let c5Scaled  := sMulNat cert.c5 2
        let c3Scaled  := sMulNat cert.c3 2
        let gInit :=
          sAdd (sOfNat (Nat.mul cert.zZeroScaled B_EVAL))
            (sAdd (sMul c3Scaled om3Val)
              (sAdd (sMul c5Scaled om5Val)
                (sAdd (sMul c7Scaled om7Val)
                  (sAdd (sMul c9Scaled om9Val)
                    (sAdd (sMul c11Scaled om11Val)
                          (sMul c13Scaled om13Val))))))
        let lInit :=
          sAdd (sMul c3Scaled (sSub c1Eval om3Val))
            (sAdd (sMul (sMulNat c5Scaled 3) (sSub om3Val om5Val))
              (sAdd (sMul (sMulNat c7Scaled 5) (sSub om5Val om7Val))
                (sAdd (sMul (sMulNat c9Scaled 7) (sSub om7Val om9Val))
                  (sAdd (sMul (sMulNat c11Scaled 9) (sSub om9Val om11Val))
                        (sMul (sMulNat c13Scaled 11) (sSub om11Val om13Val))))))
        let (radsOk, gApp, lApp) := accumRadiiMidpoint15D t0Num cert.rads gInit lInit
        if !radsOk || gApp.neg then false
        else
          let m2Ub := mSecondDerivUb15D cert
            c3Scaled.mag c5Scaled.mag c7Scaled.mag
            c9Scaled.mag c11Scaled.mag c13Scaled.mag tLoNum
          let quadTerm := cdivNat
            (Nat.mul (Nat.mul (Nat.mul (Nat.mul B_EVAL t0Num) m2Ub) hNum) hNum)
            (Nat.mul 2 (Nat.mul T_GRID T_GRID))
          let rhs := Nat.add (Nat.mul t0Num cert.errG)
                       (Nat.add (Nat.mul hNum (Nat.add lApp.mag cert.errL)) quadTerm)
          Nat.ble rhs (Nat.mul t0Num gApp.mag)

def checkBandChain15D (cert : GlobalCert15D) : Nat → Nat → List Nat → Bool
  | cur, targetEnd, [] => Nat.beq cur targetEnd
  | cur, targetEnd, h :: hs =>
    Nat.ble T_GRID cur &&
    checkMidpointAt15D cert (Nat.add cur h) h &&
    checkBandChain15D cert (Nat.add cur (Nat.mul 2 h)) targetEnd hs

end TruthMines.Results.UnitDistanceDensity15D
