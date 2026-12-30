module

public import TruthMines.Core.Verification.KernelFixedPoint
public import TruthMines.Core.Verification.BesselFixedPoint

/-!
# Pure-Kernel Fixed-Point Interval Checker for `ℝ¹⁹`

Zero-Mathlib Lean 4 verifier (using only `Nat`, `Bool`, `List`, `TruthMines.Core.Verification.KernelFixedPoint`,
and `TruthMines.Core.Verification.BesselFixedPoint`) for the 19D unit-distance-avoiding dual certificate:

1. Collinear three-point hypermetric cuts `(0, i / coordDen, (i + j) / coordDen)` with integer
   weights `b = (1, -1, 1)` and rational radii `rNum / rDen` checked by cross-multiplied integer
   equality.
2. Evaluates `(Ω₃, Ω₅, Ω₇, Ω₉, Ω₁₁, Ω₁₃, Ω₁₅, Ω₁₇, Ω₁₉)` across `(0, ∞)` at scale
   `B_EVAL = 2^37` by combining 30-term positive even/odd nested-ratio Horner series at scale
   `2^60` on `(0, 11)` with range-reduced `2^31`-scale `(sin, cos)` Horner evaluation lifted to
   `2^37` on `[11, ∞)`.
3. Certifies zero-frequency normalization `H(0) ≥ 1`, near-origin `(0, 1]` quadratic positivity,
   contiguous dyadic midpoint Taylor verification across `[1, tTail]` at grid resolution
   `1 / 65536` with decaying curvatures, and `[tTail, ∞)` asymptotic tail positivity.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.UnitDistanceDensity19D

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

/-- Fixed-point evaluation scale `2^37 = 64 * B_LO` for all 19D spherical profile evaluators. -/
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
def om17EvenDens : List Nat := [646, 5796, 20250, 50344, 103950, 190476, 320866, 507600, 764694, 1107700, 1553706, 2121336, 2830750, 3703644]
def om17OddDens  : List Nat := [2394, 11500, 32886, 73656, 142450, 249444, 406350, 626416, 924426, 1316700, 1821094, 2457000, 3245346, 4208596]
def om19EvenDens : List Nat := [798, 6900, 23490, 57288, 116550, 211068, 352170, 552720, 827118, 1191300, 1662738, 2260440, 3004950, 3918348]
def om19OddDens  : List Nat := [2898, 13500, 37758, 83160, 158730, 275028, 444150, 679728, 996930, 1412460, 1944558, 2613000, 3439098, 4445700]

def evenDensOf (d : Nat) : List Nat :=
  if Nat.beq d 3 then om3EvenDens
  else if Nat.beq d 5 then om5EvenDens
  else if Nat.beq d 7 then om7EvenDens
  else if Nat.beq d 9 then om9EvenDens
  else if Nat.beq d 11 then om11EvenDens
  else if Nat.beq d 13 then om13EvenDens
  else if Nat.beq d 15 then om15EvenDens
  else if Nat.beq d 17 then om17EvenDens
  else om19EvenDens

def oddDensOf (d : Nat) : List Nat :=
  if Nat.beq d 3 then om3OddDens
  else if Nat.beq d 5 then om5OddDens
  else if Nat.beq d 7 then om7OddDens
  else if Nat.beq d 9 then om9OddDens
  else if Nat.beq d 11 then om11OddDens
  else if Nat.beq d 13 then om13OddDens
  else if Nat.beq d 15 then om15OddDens
  else if Nat.beq d 17 then om17OddDens
  else om19OddDens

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

structure GlobalCert19D where
  bBoundNum : Nat
  c19 : SInt
  c17 : SInt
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

/-! ### Global Certificate Verification (`checkGlobalCert19D`) -/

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

def checkRadiiAggregation (c19Scaled : SInt) (cuts : List CollinearTripleCut) :
    Nat → List RationalRadius → Bool
  | _, [] => true
  | idx, r :: rs =>
    let base := if Nat.beq r.rNum r.rDen then c19Scaled else sZero
    sEq (sAdd base (allCutsAlpha2At idx cuts)) r.alpha &&
    checkRadiiAggregation c19Scaled cuts (Nat.add idx 1) rs

def sumAlpha : List RationalRadius → SInt
  | [] => sZero
  | r :: rs => sAdd r.alpha (sumAlpha rs)

def sumAlphaMag : List RationalRadius → Nat
  | [] => 0
  | r :: rs => Nat.add r.alpha.mag (sumAlphaMag rs)

def sumRadiiQuadUb19D : List RationalRadius → Nat
  | [] => 0
  | r :: rs =>
    Nat.add (cdivNat (Nat.mul r.alpha.mag (Nat.mul r.rNum r.rNum))
                     (Nat.mul 38 (Nat.mul r.rDen r.rDen)))
            (sumRadiiQuadUb19D rs)

def calcMQuadUb19D (c3Mag c5Mag c7Mag c9Mag c11Mag c13Mag c15Mag c17Mag : Nat)
    (rads : List RationalRadius) : Nat :=
  Nat.add (cdivNat c3Mag 6)
    (Nat.add (cdivNat c5Mag 10)
      (Nat.add (cdivNat c7Mag 14)
        (Nat.add (cdivNat c9Mag 18)
          (Nat.add (cdivNat c11Mag 22)
            (Nat.add (cdivNat c13Mag 26)
              (Nat.add (cdivNat c15Mag 30)
                (Nat.add (cdivNat c17Mag 34)
                  (sumRadiiQuadUb19D rads))))))))

def calcSmallRQuad2 : List RationalRadius → Nat
  | [] => 0
  | r :: rs =>
    let term :=
      if Nat.beq r.rNum r.rDen then 0
      else cdivNat (Nat.mul r.alpha.mag (Nat.mul r.rNum r.rNum))
                   (Nat.mul 19 (Nat.mul r.rDen r.rDen))
    Nat.add term (calcSmallRQuad2 rs)

def calcUnitA2Mag : List RationalRadius → Nat
  | [] => 0
  | r :: rs =>
    let term := if Nat.beq r.rNum r.rDen then r.alpha.mag else 0
    Nat.add term (calcUnitA2Mag rs)

def sumRadiiTailUb19D (tTail : Nat) : List RationalRadius → Nat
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
    let q8 := Nat.mul q4 q4
    let q9 := Nat.mul q8 q
    let p2 := Nat.mul pt pt
    let p3 := Nat.mul p2 pt
    let p4 := Nat.mul p2 p2
    let p5 := Nat.mul p4 pt
    let p6 := Nat.mul p3 p3
    let p7 := Nat.mul p6 pt
    let p8 := Nat.mul p4 p4
    let poly :=
      Nat.add p8
        (Nat.add (Nat.mul 36 (Nat.mul p7 q))
          (Nat.add (Nat.mul 630 (Nat.mul p6 q2))
            (Nat.add (Nat.mul 6930 (Nat.mul p5 q3))
              (Nat.add (Nat.mul 51975 (Nat.mul p4 q4))
                (Nat.add (Nat.mul 270270 (Nat.mul p3 q5))
                  (Nat.add (Nat.mul 945945 (Nat.mul p2 q6))
                    (Nat.add (Nat.mul 2027025 (Nat.mul pt q7))
                             (Nat.mul 2027025 q8))))))))
    let num := Nat.mul r.alpha.mag (Nat.mul 34459425 (Nat.mul q9 poly))
    let den := Nat.mul (Nat.mul p8 p8) pt
    Nat.add (minNat r.alpha.mag (cdivNat num den)) (sumRadiiTailUb19D tTail rs)

def omUb19D (mag d k : Nat) : Nat :=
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
            else
              let k15 := Nat.mul k13 k2
              let u17 :=
                let poly := Nat.add k7 (Nat.add (Nat.mul 28 k6)
                              (Nat.add (Nat.mul 378 k5)
                                (Nat.add (Nat.mul 3150 k4)
                                  (Nat.add (Nat.mul 17325 k3)
                                    (Nat.add (Nat.mul 62370 k2)
                                      (Nat.add (Nat.mul 135135 k) 135135))))))
                minNat mag (cdivNat (Nat.mul mag (Nat.mul 2027025 poly)) k15)
              if Nat.beq d 17 then u17
              else
                let k8 := Nat.mul k4 k4
                let k17 := Nat.mul k15 k2
                let u19 :=
                  let poly := Nat.add k8 (Nat.add (Nat.mul 36 k7)
                                (Nat.add (Nat.mul 630 k6)
                                  (Nat.add (Nat.mul 6930 k5)
                                    (Nat.add (Nat.mul 51975 k4)
                                      (Nat.add (Nat.mul 270270 k3)
                                        (Nat.add (Nat.mul 945945 k2)
                                          (Nat.add (Nat.mul 2027025 k) 2027025)))))))
                  minNat mag (cdivNat (Nat.mul mag (Nat.mul 34459425 poly)) k17)
                if Nat.beq d 19 then u19
                else minNat mag (cdivNat (Nat.mul 323 (Nat.add u19 u17)) k2)

def calcTailUb19D (c3Mag c5Mag c7Mag c9Mag c11Mag c13Mag c15Mag c17Mag tTail : Nat)
    (rads : List RationalRadius) : Nat :=
  Nat.add (omUb19D c3Mag 3 tTail)
    (Nat.add (omUb19D c5Mag 5 tTail)
      (Nat.add (omUb19D c7Mag 7 tTail)
        (Nat.add (omUb19D c9Mag 9 tTail)
          (Nat.add (omUb19D c11Mag 11 tTail)
            (Nat.add (omUb19D c13Mag 13 tTail)
              (Nat.add (omUb19D c15Mag 15 tTail)
                (Nat.add (omUb19D c17Mag 17 tTail)
                  (sumRadiiTailUb19D tTail rads))))))))

def checkGlobalCert19D (cert : GlobalCert19D) : Bool :=
  let c19Scaled := sMulNat cert.c19 2
  let c17Scaled := sMulNat cert.c17 2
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
      (sAdd c17Scaled
        (sAdd c15Scaled
          (sAdd c13Scaled
            (sAdd c11Scaled
              (sAdd c9Scaled
                (sAdd c7Scaled
                  (sAdd c5Scaled
                    (sAdd c3Scaled (sumAlpha cert.rads)))))))))
  Nat.ble 1 cert.tTail &&
  Nat.ble cert.tTail T_TAIL_MAX &&
  checkAllRadii cert.rads &&
  Nat.beq (countUnitRadii cert.rads) 1 &&
  checkAllCollinearCuts cert.rads cert.cuts &&
  Nat.beq (Nat.add cert.zZeroScaled (sumCutsWeight2 cert.cuts))
          (Nat.mul 2 cert.bBoundNum) &&
  checkRadiiAggregation c19Scaled cert.cuts 0 cert.rads &&
  sGeNat gZero W2_DEN &&
  Nat.ble (calcMQuadUb19D c3Scaled.mag c5Scaled.mag c7Scaled.mag
            c9Scaled.mag c11Scaled.mag c13Scaled.mag c15Scaled.mag c17Scaled.mag cert.rads)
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
                      (Nat.add c13Scaled.mag
                        (Nat.add c15Scaled.mag
                          (Nat.add c17Scaled.mag sMag)))))))))
          cert.errG &&
  Nat.ble (Nat.add (Nat.mul 355 c3Scaled.mag)
            (Nat.add (Nat.mul 210 c5Scaled.mag)
              (Nat.add (Nat.mul 350 c7Scaled.mag)
                (Nat.add (Nat.mul 490 c9Scaled.mag)
                  (Nat.add (Nat.mul 630 c11Scaled.mag)
                    (Nat.add (Nat.mul 770 c13Scaled.mag)
                      (Nat.add (Nat.mul 910 c15Scaled.mag)
                        (Nat.add (Nat.mul 1050 c17Scaled.mag)
                                 (Nat.mul 1190 sMag)))))))))
          cert.errL &&
  Nat.ble (calcTailUb19D c3Scaled.mag c5Scaled.mag c7Scaled.mag
            c9Scaled.mag c11Scaled.mag c13Scaled.mag c15Scaled.mag c17Scaled.mag
            cert.tTail cert.rads)
          cert.zZeroScaled

/-! ### Spherical Profile Fixed-Point Evaluators at Scale `B_EVAL = 2^37` -/

def evalSeriesEval19D (d u w : Nat) : SInt :=
  let ev := evalPosHorner w (evenDensOf d)
  let od := Nat.div (Nat.mul u (evalPosHorner w (oddDensOf d))) (Nat.mul d B_SER)
  if Nat.ble od ev then sOfNat (Nat.div (Nat.sub ev od) SER_TO_EVAL)
  else ⟨true, Nat.div (Nat.sub od ev) SER_TO_EVAL⟩

def evalOmegaLarge19D (d n dy : Nat) (sVal cVal : SInt) : SInt :=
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
        else if Nat.beq d 15 then
          let pSin := sDiffNat (Nat.add (Nat.mul 10395 dy6) (Nat.mul 210 (Nat.mul n4 dy2)))
                               (Nat.add (Nat.mul 4725 (Nat.mul n2 dy4)) n6)
          let pCos := sDiffNat (Nat.add (Nat.mul 10395 dy4) (Nat.mul 21 n4))
                               (Nat.mul 1260 (Nat.mul n2 dy2))
          let inner := sSub (sMul sVal pSin)
                            (sMul (sMulNat cVal (Nat.mul n dy)) pCos)
          sTdivNat (sMulNat inner (Nat.mul 135135 (Nat.mul (Nat.mul dy6 dy) LO_TO_EVAL)))
                   (Nat.mul (Nat.mul n6 n6) n)
        else
          let dy8 := Nat.mul dy4 dy4
          let n8 := Nat.mul n4 n4
          if Nat.beq d 17 then
            let pSin := sDiffNat (Nat.add (Nat.mul 135135 dy6) (Nat.mul 3150 (Nat.mul n4 dy2)))
                                 (Nat.add (Nat.mul 62370 (Nat.mul n2 dy4)) (Nat.mul 28 n6))
            let pCos := sDiffNat (Nat.add (Nat.mul 135135 dy6) (Nat.mul 378 (Nat.mul n4 dy2)))
                                 (Nat.add (Nat.mul 17325 (Nat.mul n2 dy4)) n6)
            let inner := sSub (sMul (sMulNat sVal dy) pSin)
                              (sMul (sMulNat cVal n) pCos)
            sTdivNat (sMulNat inner (Nat.mul 2027025 (Nat.mul dy8 LO_TO_EVAL)))
                     (Nat.mul (Nat.mul n8 n6) n)
          else
            let pSin := sDiffNat
              (Nat.add (Nat.mul 2027025 dy8)
                (Nat.add (Nat.mul 51975 (Nat.mul n4 dy4)) n8))
              (Nat.add (Nat.mul 945945 (Nat.mul n2 dy6)) (Nat.mul 630 (Nat.mul n6 dy2)))
            let pCos := sDiffNat (Nat.add (Nat.mul 2027025 dy6) (Nat.mul 6930 (Nat.mul n4 dy2)))
                                 (Nat.add (Nat.mul 270270 (Nat.mul n2 dy4)) (Nat.mul 36 n6))
            let inner := sSub (sMul sVal pSin)
                              (sMul (sMulNat cVal (Nat.mul n dy)) pCos)
            sTdivNat (sMulNat inner (Nat.mul 34459425 (Nat.mul (Nat.mul dy8 dy) LO_TO_EVAL)))
                     (Nat.mul (Nat.mul n8 n8) n)

def evalOmPair19D (dLo dHi rNum rDen rHi t0Num : Nat) : Bool × SInt × SInt :=
  let n := Nat.mul rNum t0Num
  let dy := Nat.mul T_GRID rDen
  if !(Nat.ble (Nat.mul 11 dy) n) then
    let u := Nat.div (Nat.mul B_SER (Nat.mul n n)) (Nat.mul 2 (Nat.mul dy dy))
    let w := Nat.div (Nat.mul u u) B_SER
    (true, evalSeriesEval19D dLo u w, evalSeriesEval19D dHi u w)
  else
    let sc := evalSinCosNat T_GRID rHi t0Num
    if !sc.ok then (false, sZero, sZero)
    else
      let sVal := sSigned (!sc.sinNeg) sc.sinMag
      let cVal := sSigned (!sc.cosNeg) sc.cosMag
      (true, evalOmegaLarge19D dLo n dy sVal cVal, evalOmegaLarge19D dHi n dy sVal cVal)

/-! ### Midpoint Taylor Verifier (`checkMidpointAt19D`, `checkBandChain19D`) -/

def curvTerm19D (mag d k : Nat) : Nat :=
  minNat (cdivNat mag d) (Nat.add (omUb19D mag d k) (omUb19D mag (Nat.add d 2) k))

def mSecondDerivUb19D (cert : GlobalCert19D)
    (c3Mag c5Mag c7Mag c9Mag c11Mag c13Mag c15Mag c17Mag tLoNum : Nat) : Nat :=
  let k := Nat.div tLoNum T_GRID
  Nat.add cert.smallRQuad2
    (Nat.add (curvTerm19D c3Mag 3 k)
      (Nat.add (curvTerm19D c5Mag 5 k)
        (Nat.add (curvTerm19D c7Mag 7 k)
          (Nat.add (curvTerm19D c9Mag 9 k)
            (Nat.add (curvTerm19D c11Mag 11 k)
              (Nat.add (curvTerm19D c13Mag 13 k)
                (Nat.add (curvTerm19D c15Mag 15 k)
                  (Nat.add (curvTerm19D c17Mag 17 k)
                           (curvTerm19D cert.unitA2Mag 19 k)))))))))

def accumRadiiMidpoint19D (t0Num : Nat) :
    List RationalRadius → SInt → SInt → Bool × SInt × SInt
  | [], gAcc, lAcc => (true, gAcc, lAcc)
  | r :: rs, gAcc, lAcc =>
    let (ok, om17, om19) := evalOmPair19D 17 19 r.rNum r.rDen r.rHi t0Num
    if !ok then (false, sZero, sZero)
    else
      let gNext := sAdd gAcc (sMul r.alpha om19)
      let lNext := sAdd lAcc (sMul (sMulNat r.alpha 17) (sSub om17 om19))
      accumRadiiMidpoint19D t0Num rs gNext lNext

def checkMidpointAt19D (cert : GlobalCert19D) (t0Num hNum : Nat) : Bool :=
  if !(Nat.ble 1 hNum &&
       Nat.ble (Nat.add T_GRID hNum) t0Num &&
       Nat.ble (Nat.add t0Num hNum) (Nat.mul cert.tTail T_GRID)) then false
  else
    let tLoNum := Nat.sub t0Num hNum
    let sc1 := evalSinCosNat T_GRID B_HI t0Num
    if !sc1.ok then false
    else
      let c1Eval := sMulNat (sSigned (!sc1.cosNeg) sc1.cosMag) LO_TO_EVAL
      let (ok35, om3Val, om5Val) := evalOmPair19D 3 5 1 1 B_HI t0Num
      let (ok79, om7Val, om9Val) := evalOmPair19D 7 9 1 1 B_HI t0Num
      let (ok1113, om11Val, om13Val) := evalOmPair19D 11 13 1 1 B_HI t0Num
      let (ok1517, om15Val, om17Val) := evalOmPair19D 15 17 1 1 B_HI t0Num
      if !(ok35 && ok79 && ok1113 && ok1517) then false
      else
        let c17Scaled := sMulNat cert.c17 2
        let c15Scaled := sMulNat cert.c15 2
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
                      (sAdd (sMul c13Scaled om13Val)
                        (sAdd (sMul c15Scaled om15Val)
                              (sMul c17Scaled om17Val))))))))
        let lInit :=
          sAdd (sMul c3Scaled (sSub c1Eval om3Val))
            (sAdd (sMul (sMulNat c5Scaled 3) (sSub om3Val om5Val))
              (sAdd (sMul (sMulNat c7Scaled 5) (sSub om5Val om7Val))
                (sAdd (sMul (sMulNat c9Scaled 7) (sSub om7Val om9Val))
                  (sAdd (sMul (sMulNat c11Scaled 9) (sSub om9Val om11Val))
                    (sAdd (sMul (sMulNat c13Scaled 11) (sSub om11Val om13Val))
                      (sAdd (sMul (sMulNat c15Scaled 13) (sSub om13Val om15Val))
                            (sMul (sMulNat c17Scaled 15) (sSub om15Val om17Val))))))))
        let (radsOk, gApp, lApp) := accumRadiiMidpoint19D t0Num cert.rads gInit lInit
        if !radsOk || gApp.neg then false
        else
          let m2Ub := mSecondDerivUb19D cert
            c3Scaled.mag c5Scaled.mag c7Scaled.mag
            c9Scaled.mag c11Scaled.mag c13Scaled.mag
            c15Scaled.mag c17Scaled.mag tLoNum
          let quadTerm := cdivNat
            (Nat.mul (Nat.mul (Nat.mul (Nat.mul B_EVAL t0Num) m2Ub) hNum) hNum)
            (Nat.mul 2 (Nat.mul T_GRID T_GRID))
          let rhs := Nat.add (Nat.mul t0Num cert.errG)
                       (Nat.add (Nat.mul hNum (Nat.add lApp.mag cert.errL)) quadTerm)
          Nat.ble rhs (Nat.mul t0Num gApp.mag)

def checkBandChain19D (cert : GlobalCert19D) : Nat → Nat → List Nat → Bool
  | cur, targetEnd, [] => Nat.beq cur targetEnd
  | cur, targetEnd, h :: hs =>
    Nat.ble T_GRID cur &&
    checkMidpointAt19D cert (Nat.add cur h) h &&
    checkBandChain19D cert (Nat.add cur (Nat.mul 2 h)) targetEnd hs

end TruthMines.Results.UnitDistanceDensity19D
