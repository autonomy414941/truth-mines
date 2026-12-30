module

public import TruthMines.Core.Verification.SphericalBesselChecker

/-!
# Pure-Kernel Fixed-Point Interval Checker for `ℝ²⁵`

Zero-Mathlib Lean 4 verifier (importing only `TruthMines.Core.Verification.SphericalBesselChecker`) for the
25D unit-distance-avoiding radial dual LP certificate:

1. Reuses `RationalRadius`, `RawPlanarCut`, `checkAllRadii`, `countUnitRadii`,
   `checkAllPlanarCuts`, `checkRadiiAggregation`, `allCutsSumAt`, `sumAlpha`, `evalPosHorner`,
   and `evalSeriesUW` from `TruthMines.Core.Verification.SphericalBesselChecker` at scale `B_EVAL = 2^40` and
   `B_SER = 2^136`.
2. Evaluates `(Ω₃, Ω₅, …, Ω₂₅)` across `(0, ∞)` by combining 70-term (`N = 34`) positive even/odd
   nested-ratio Horner series on `(0, 40)` with range-reduced trigonometric upward Bessel
   recurrence on `[40, ∞)`.
3. Certifies zero-frequency normalization `H(0) ≥ 1`, near-origin `(0, 1/2]` quadratic positivity,
   contiguous midpoint second-order Taylor positivity across `[1/2, tTail]` at grid resolution
   `1 / 65536`, and `[tTail, ∞)` asymptotic tail positivity.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity25D

export TruthMines.Core.Verification.KernelFixedPoint (
  B_HI B_LO HI_TO_LO PI_HALF_HI PI_FOURTH_HI
  SInt cdivNat minNat
  sZero sOfNat sNegNat sSigned sNeg sDiffNat sAdd sSub sMul sMulNat sTdivNat sEq sGeNat
  listLenNat listNthNat
  SinCosVal evalFromU evalFromQ evalSinCosNat
)

export TruthMines.Core.Verification.SphericalBesselChecker (
  W_DEN W2_DEN B_EVAL B_SER SER_TO_EVAL
  omEvenDensFrom omOddDensFrom evalPosHorner evalSeriesUW
  RationalRadius RawPlanarCut
  checkRationalRadius checkAllRadii countUnitRadii
  checkCutPairDist checkCutRowGeom checkCutMatGeom
  checkSinglePlanarCut checkAllPlanarCuts
  twoCoeffSInt cutRowSum cutMatSum allCutsSumAt
  checkRadiiAggregation sumAlpha
)

/-- Dyadic grid denominator `65536` (`2^16`) for interval endpoints and midpoints `t = tNum / 65536`. -/
def T_GRID : Nat := 65536

/-- Near-origin cutoff numerator `32768` (`t = 1 / 2`). -/
def T_HALF : Nat := 32768

/-- Maximum admissible tail cutoff `4096` (`4096 ≤ 26213` for `evalSinCosNat`). -/
def T_TAIL_MAX : Nat := 4096

/-- Exact scale multiplier `B_EVAL / B_LO = 512`. -/
def LO_TO_EVAL : Nat := 512

def om3EvenDens : List Nat := [30, 756, 4290, 14280, 35910, 75900, 142506, 245520, 396270, 607620, 893970, 1271256, 1756950, 2370060, 3131130, 4062240, 5187006, 6530580, 8119650, 9982440, 12148710, 14649756, 17518410, 20789040, 24497550, 28681380, 33379506, 38632440, 44482230, 50972460, 58148250, 66056256, 74744670, 84263220]
def om3OddDens  : List Nat := [210, 1980, 8190, 23256, 53130, 105300, 188790, 314160, 493506, 740460, 1070190, 1499400, 2046330, 2730756, 3573990, 4598880, 5829810, 7292700, 9015006, 11025720, 13355370, 16036020, 19101270, 22586256, 26527650, 30963660, 35934030, 41480040, 47644506, 54471780, 62007750, 70299840, 79397010, 89349756]
def om5EvenDens : List Nat := [70, 1188, 5850, 18088, 43470, 89100, 163618, 277200, 441558, 669940, 977130, 1379448, 1894750, 2542428, 3343410, 4320160, 5496678, 6898500, 8552698, 10487880, 12734190, 15323308, 18288450, 21664368, 25487350, 29795220, 34627338, 40024600, 46029438, 52685820, 60039250, 68136768, 77026950, 86759908]
def om5OddDens  : List Nat := [378, 2860, 10710, 28728, 63250, 122148, 214830, 352240, 546858, 812700, 1165318, 1621800, 2200770, 2922388, 3808350, 4881888, 6167770, 7692300, 9483318, 11570200, 13983858, 16756740, 19922830, 23517648, 27578250, 32143228, 37252710, 42948360, 49273378, 56272500, 63991998, 72479680, 81784890, 91958508]
def om7EvenDens : List Nat := [126, 1716, 7650, 22344, 51750, 103356, 186186, 310800, 489294, 735300, 1063986, 1492056, 2037750, 2720844, 3562650, 4586016, 5815326, 7276500, 8996994, 11005800, 13333446, 16011996, 19075050, 22557744, 26496750, 30930276, 35898066, 41441400, 47603094, 54427500, 61960506, 70249536, 79343550, 89293044]
def om7OddDens  : List Nat := [594, 3900, 13566, 34776, 74250, 140244, 242550, 392496, 602946, 888300, 1264494, 1749000, 2360826, 3120516, 4050150, 5173344, 6515250, 8102556, 9963486, 12127800, 14626794, 17493300, 20761686, 24467856, 28649250, 33344844, 38595150, 44442216, 50929626, 58102500, 66007494, 74692800, 84208146, 94604796]
def om9EvenDens : List Nat := [198, 2340, 9690, 27048, 60750, 118668, 210210, 346320, 539478, 803700, 1154538, 1609080, 2185950, 2905308, 3788850, 4859808, 6142950, 7664580, 9452538, 11536200, 13946478, 16715820, 19878210, 23469168, 27525750, 32086548, 37191690, 42882840, 49203198, 56197500, 63912018, 72394560, 81694470, 91862628]
def om9OddDens  : List Nat := [858, 5100, 16758, 41400, 86130, 159588, 271950, 434928, 661770, 967260, 1367718, 1881000, 2526498, 3325140, 4299390, 5473248, 6872250, 8523468, 10455510, 12698520, 15284178, 18245700, 21617838, 25436880, 29740650, 34568508, 39961350, 45961608, 52613250, 59961780, 68054238, 76939200, 86666778, 97288620]
def om11EvenDens : List Nat := [286, 3060, 11970, 32200, 70470, 135036, 235690, 383760, 592110, 875140, 1248786, 1730520, 2339350, 3095820, 4022010, 5141536, 6479550, 8062740, 9919330, 12079080, 14573286, 17434780, 20697930, 24398640, 28574350, 33264036, 38508210, 44348920, 50829750, 57995820, 65893786, 74571840, 84079710, 94468660]
def om11OddDens  : List Nat := [1170, 6460, 20286, 48600, 98890, 180180, 303030, 479536, 723330, 1049580, 1474990, 2017800, 2697786, 3536260, 4556070, 5781600, 7238770, 8955036, 10959390, 13282360, 15956010, 19013940, 22491286, 26424720, 30852450, 35814220, 41351310, 47506536, 54324250, 61850340, 70132230, 79218880, 89160786, 100009980]
def om13EvenDens : List Nat := [390, 3876, 14490, 37800, 80910, 152460, 262626, 423120, 647190, 949620, 1346730, 1856376, 2497950, 3292380, 4262130, 5431200, 6825126, 8470980, 10397370, 12634440, 15213870, 18168876, 21534210, 25346160, 29642550, 34462740, 39847626, 45839640, 52482750, 59822460, 67905810, 76781376, 86499270, 97111140]
def om13OddDens  : List Nat := [1530, 7980, 24150, 56376, 112530, 202020, 335790, 526320, 787626, 1135260, 1586310, 2159400, 2874690, 3753876, 4820190, 6098400, 7614810, 9397260, 11475126, 13879320, 16642290, 19798020, 23382030, 27431376, 31984650, 37081980, 42765030, 49077000, 56062626, 63768180, 72241470, 81531840, 91690170, 102768876]
def om15EvenDens : List Nat := [510, 4788, 17250, 43848, 92070, 170940, 291018, 464400, 704718, 1027140, 1448370, 1986648, 2661750, 3494988, 4509210, 5728800, 7179678, 8889300, 10886658, 13202280, 15868230, 18918108, 22387050, 26311728, 30730350, 35682660, 41209938, 47355000, 54162198, 61677420, 69948090, 79023168, 88953150, 99790068]
def om15OddDens  : List Nat := [1938, 9660, 28350, 64728, 127050, 225108, 370230, 575280, 854658, 1224300, 1701678, 2305800, 3057210, 3977988, 5091750, 6423648, 8000370, 9850140, 12002718, 14489400, 17343018, 20597940, 24290070, 28456848, 33137250, 38371788, 44202510, 50673000, 57828378, 65715300, 74381958, 83878080, 94254930, 105565308]
def om17EvenDens : List Nat := [646, 5796, 20250, 50344, 103950, 190476, 320866, 507600, 764694, 1107700, 1553706, 2121336, 2830750, 3703644, 4763250, 6034336, 7543206, 9317700, 11387194, 13782600, 16536366, 19682476, 23256450, 27295344, 31837750, 36923796, 42595146, 48895000, 55868094, 63560700, 72020626, 81297216, 91441350, 102505444]
def om17OddDens  : List Nat := [2394, 11500, 32886, 73656, 142450, 249444, 406350, 626416, 924426, 1316700, 1821094, 2457000, 3245346, 4208596, 5370750, 6757344, 8395450, 10313676, 12542166, 15112600, 18058194, 21413700, 25215406, 29501136, 34310250, 39683644, 45663750, 52294536, 59621506, 67691700, 76553694, 86257600, 96855066, 108399276]
def om19EvenDens : List Nat := [798, 6900, 23490, 57288, 116550, 211068, 352170, 552720, 827118, 1191300, 1662738, 2260440, 3004950, 3918348, 5024250, 6347808, 7915710, 9756180, 11898978, 14375400, 17218278, 20461980, 24142410, 28297008, 32964750, 38186148, 44003250, 50459640, 57600438, 65472300, 74123418, 83603520, 93963870, 105257268]
def om19OddDens  : List Nat := [2898, 13500, 37758, 83160, 158730, 275028, 444150, 679728, 996930, 1412460, 1944558, 2613000, 3439098, 4445700, 5657190, 7099488, 8800050, 10787868, 13093470, 15748920, 18787818, 22245300, 26158038, 30564240, 35503650, 41017548, 47148750, 53941608, 61442010, 69697380, 78756678, 88670400, 99490578, 111270780]
def om21EvenDens : List Nat := [966, 8100, 26970, 64680, 129870, 232716, 384930, 599760, 891990, 1277940, 1775466, 2403960, 3184350, 4139100, 5292210, 6669216, 8297190, 10204740, 12422010, 14980680, 17913966, 21256620, 25044930, 29316720, 34111350, 39469716, 45434250, 52048920, 59359230, 67412220, 76256466, 85942080, 96520710, 108045540]
def om21OddDens  : List Nat := [3450, 15660, 42966, 93240, 175890, 301860, 483630, 735216, 1072170, 1511580, 2072070, 2773800, 3638466, 4689300, 5951070, 7450080, 9214170, 11272716, 13656630, 16398360, 19531890, 23092740, 27117966, 31646160, 36717450, 42373500, 48657510, 55614216, 63289890, 71732340, 80990910, 91116480, 102161466, 114179820]
def om23EvenDens : List Nat := [1150, 9396, 30690, 72520, 143910, 255420, 419146, 648720, 959310, 1367620, 1891890, 2551896, 3368950, 4365900, 5567130, 6998560, 8687646, 10663380, 12956290, 15598440, 18623430, 22066396, 25964010, 30354480, 35277550, 40774500, 46888146, 53662840, 61144470, 69380460, 78419770, 88312896, 99111870, 110870260]
def om23OddDens  : List Nat := [4050, 17980, 48510, 103896, 193930, 329940, 524790, 792880, 1150146, 1614060, 2203630, 2939400, 3843450, 4939396, 6252390, 7809120, 9637810, 11768220, 14231646, 17060920, 20290410, 23956020, 28095190, 32746896, 37951650, 43751500, 50190030, 57312360, 65165146, 73796580, 83256390, 93595840, 104867730, 117126396]
def om25EvenDens : List Nat := [1350, 10788, 34650, 80808, 158670, 279180, 454818, 699600, 1029078, 1460340, 2012010, 2704248, 3558750, 4598748, 5849010, 7335840, 9087078, 11132100, 13501818, 16228680, 19346670, 22891308, 26899650, 31410288, 36463350, 42100500, 48364938, 55301400, 62956158, 71377020, 80613330, 90715968, 101737350, 113731428]
def om25OddDens  : List Nat := [4698, 20460, 54390, 115128, 212850, 359268, 567630, 852720, 1230858, 1719900, 2339238, 3109800, 4054050, 5195988, 6561150, 8176608, 10070970, 12274380, 14818518, 17736600, 21063378, 24835140, 29089710, 33866448, 39206250, 45151548, 51746310, 59036040, 67067778, 75890100, 85553118, 96108480, 107609370, 120110508]

def evenDensOf (d : Nat) : List Nat :=
  if Nat.beq d 3 then om3EvenDens
  else if Nat.beq d 5 then om5EvenDens
  else if Nat.beq d 7 then om7EvenDens
  else if Nat.beq d 9 then om9EvenDens
  else if Nat.beq d 11 then om11EvenDens
  else if Nat.beq d 13 then om13EvenDens
  else if Nat.beq d 15 then om15EvenDens
  else if Nat.beq d 17 then om17EvenDens
  else if Nat.beq d 19 then om19EvenDens
  else if Nat.beq d 21 then om21EvenDens
  else if Nat.beq d 23 then om23EvenDens
  else om25EvenDens

def oddDensOf (d : Nat) : List Nat :=
  if Nat.beq d 3 then om3OddDens
  else if Nat.beq d 5 then om5OddDens
  else if Nat.beq d 7 then om7OddDens
  else if Nat.beq d 9 then om9OddDens
  else if Nat.beq d 11 then om11OddDens
  else if Nat.beq d 13 then om13OddDens
  else if Nat.beq d 15 then om15OddDens
  else if Nat.beq d 17 then om17OddDens
  else if Nat.beq d 19 then om19OddDens
  else if Nat.beq d 21 then om21OddDens
  else if Nat.beq d 23 then om23OddDens
  else om25OddDens

def ulpErrOf (d : Nat) : Nat :=
  if Nat.beq d 3 then 66
  else if Nat.beq d 5 then 13
  else if Nat.beq d 7 then 3
  else if Nat.beq d 25 then 3
  else 2

/-! ### Global Certificate Structure and Verifier (`checkGlobalCert25D`) -/

structure GlobalCert25D where
  bBoundNum : Nat
  c25 : SInt
  c23 : SInt
  c21 : SInt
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
  cuts : List RawPlanarCut
  rads : List RationalRadius

def sumAlphaMag : List RationalRadius → Nat
  | [] => 0
  | r :: rs => Nat.add r.alpha.mag (sumAlphaMag rs)

def sumRadiiQuadUb25D : List RationalRadius → Nat
  | [] => 0
  | r :: rs =>
    Nat.add (cdivNat (Nat.mul r.alpha.mag (Nat.mul r.rNum r.rNum))
                     (Nat.mul 50 (Nat.mul r.rDen r.rDen)))
            (sumRadiiQuadUb25D rs)

def calcMQuadUb25D
    (c3Mag c5Mag c7Mag c9Mag c11Mag c13Mag c15Mag c17Mag c19Mag c21Mag c23Mag : Nat)
    (rads : List RationalRadius) : Nat :=
  Nat.add (cdivNat c3Mag 6)
    (Nat.add (cdivNat c5Mag 10)
      (Nat.add (cdivNat c7Mag 14)
        (Nat.add (cdivNat c9Mag 18)
          (Nat.add (cdivNat c11Mag 22)
            (Nat.add (cdivNat c13Mag 26)
              (Nat.add (cdivNat c15Mag 30)
                (Nat.add (cdivNat c17Mag 34)
                  (Nat.add (cdivNat c19Mag 38)
                    (Nat.add (cdivNat c21Mag 42)
                      (Nat.add (cdivNat c23Mag 46)
                        (sumRadiiQuadUb25D rads)))))))))))

def calcSmallRQuad2 : List RationalRadius → Nat
  | [] => 0
  | r :: rs =>
    let term :=
      if Nat.beq r.rNum r.rDen then 0
      else cdivNat (Nat.mul r.alpha.mag (Nat.mul r.rNum r.rNum))
                   (Nat.mul 25 (Nat.mul r.rDen r.rDen))
    Nat.add term (calcSmallRQuad2 rs)

def calcUnitA2Mag : List RationalRadius → Nat
  | [] => 0
  | r :: rs =>
    let term := if Nat.beq r.rNum r.rDen then r.alpha.mag else 0
    Nat.add term (calcUnitA2Mag rs)

def sumRadiiTailUb25D (tTail : Nat) : List RationalRadius → Nat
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
    let q10 := Nat.mul q8 q2
    let q11 := Nat.mul q10 q
    let q12 := Nat.mul q6 q6
    let p2 := Nat.mul pt pt
    let p3 := Nat.mul p2 pt
    let p4 := Nat.mul p2 p2
    let p5 := Nat.mul p4 pt
    let p6 := Nat.mul p3 p3
    let p7 := Nat.mul p6 pt
    let p8 := Nat.mul p4 p4
    let p9 := Nat.mul p8 pt
    let p10 := Nat.mul p8 p2
    let p11 := Nat.mul p10 pt
    let poly :=
      Nat.add p11
        (Nat.add (Nat.mul 66 (Nat.mul p10 q))
          (Nat.add (Nat.mul 2145 (Nat.mul p9 q2))
            (Nat.add (Nat.mul 45045 (Nat.mul p8 q3))
              (Nat.add (Nat.mul 675675 (Nat.mul p7 q4))
                (Nat.add (Nat.mul 7567560 (Nat.mul p6 q5))
                  (Nat.add (Nat.mul 64324260 (Nat.mul p5 q6))
                    (Nat.add (Nat.mul 413513100 (Nat.mul p4 q7))
                      (Nat.add (Nat.mul 1964187225 (Nat.mul p3 q8))
                        (Nat.add (Nat.mul 6547290750 (Nat.mul p2 q9))
                          (Nat.add (Nat.mul 13749310575 (Nat.mul pt q10))
                                   (Nat.mul 13749310575 q11)))))))))))
    let num := Nat.mul r.alpha.mag (Nat.mul 316234143225 (Nat.mul q12 poly))
    let den := Nat.mul (Nat.mul p11 p11) pt
    Nat.add (minNat r.alpha.mag (cdivNat num den)) (sumRadiiTailUb25D tTail rs)

def omUb25D (mag d k : Nat) : Nat :=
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
                else
                  let k9p := Nat.mul k8 k
                  let k19 := Nat.mul k17 k2
                  let u21 :=
                    let poly := Nat.add k9p (Nat.add (Nat.mul 45 k8)
                                  (Nat.add (Nat.mul 990 k7)
                                    (Nat.add (Nat.mul 13860 k6)
                                      (Nat.add (Nat.mul 135135 k5)
                                        (Nat.add (Nat.mul 945945 k4)
                                          (Nat.add (Nat.mul 4729725 k3)
                                            (Nat.add (Nat.mul 16216200 k2)
                                              (Nat.add (Nat.mul 34459425 k) 34459425))))))))
                    minNat mag (cdivNat (Nat.mul mag (Nat.mul 654729075 poly)) k19)
                  if Nat.beq d 21 then u21
                  else
                    let k10 := Nat.mul k8 k2
                    let k21 := Nat.mul k19 k2
                    let u23 :=
                      let poly := Nat.add k10 (Nat.add (Nat.mul 55 k9p)
                                    (Nat.add (Nat.mul 1485 k8)
                                      (Nat.add (Nat.mul 25740 k7)
                                        (Nat.add (Nat.mul 315315 k6)
                                          (Nat.add (Nat.mul 2837835 k5)
                                            (Nat.add (Nat.mul 18918900 k4)
                                              (Nat.add (Nat.mul 91891800 k3)
                                                (Nat.add (Nat.mul 310134825 k2)
                                                  (Nat.add (Nat.mul 654729075 k) 654729075)))))))))
                      minNat mag (cdivNat (Nat.mul mag (Nat.mul 13749310575 poly)) k21)
                    if Nat.beq d 23 then u23
                    else
                      let k11p := Nat.mul k10 k
                      let k23 := Nat.mul k21 k2
                      let u25 :=
                        let poly := Nat.add k11p (Nat.add (Nat.mul 66 k10)
                                      (Nat.add (Nat.mul 2145 k9p)
                                        (Nat.add (Nat.mul 45045 k8)
                                          (Nat.add (Nat.mul 675675 k7)
                                            (Nat.add (Nat.mul 7567560 k6)
                                              (Nat.add (Nat.mul 64324260 k5)
                                                (Nat.add (Nat.mul 413513100 k4)
                                                  (Nat.add (Nat.mul 1964187225 k3)
                                                    (Nat.add (Nat.mul 6547290750 k2)
                                                      (Nat.add (Nat.mul 13749310575 k) 13749310575))))))))))
                        minNat mag (cdivNat (Nat.mul mag (Nat.mul 316234143225 poly)) k23)
                      if Nat.beq d 25 then u25
                      else minNat mag (cdivNat (Nat.mul 575 (Nat.add u25 u23)) k2)

def calcTailUb25D
    (c3Mag c5Mag c7Mag c9Mag c11Mag c13Mag c15Mag c17Mag c19Mag c21Mag c23Mag tTail : Nat)
    (rads : List RationalRadius) : Nat :=
  Nat.add (omUb25D c3Mag 3 tTail)
    (Nat.add (omUb25D c5Mag 5 tTail)
      (Nat.add (omUb25D c7Mag 7 tTail)
        (Nat.add (omUb25D c9Mag 9 tTail)
          (Nat.add (omUb25D c11Mag 11 tTail)
            (Nat.add (omUb25D c13Mag 13 tTail)
              (Nat.add (omUb25D c15Mag 15 tTail)
                (Nat.add (omUb25D c17Mag 17 tTail)
                  (Nat.add (omUb25D c19Mag 19 tTail)
                    (Nat.add (omUb25D c21Mag 21 tTail)
                      (Nat.add (omUb25D c23Mag 23 tTail)
                        (sumRadiiTailUb25D tTail rads)))))))))))

def checkGlobalCert25D (cert : GlobalCert25D) : Bool :=
  let c25Scaled := sMulNat cert.c25 2
  let c23Scaled := sMulNat cert.c23 2
  let c21Scaled := sMulNat cert.c21 2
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
      (sAdd c23Scaled
        (sAdd c21Scaled
          (sAdd c19Scaled
            (sAdd c17Scaled
              (sAdd c15Scaled
                (sAdd c13Scaled
                  (sAdd c11Scaled
                    (sAdd c9Scaled
                      (sAdd c7Scaled
                        (sAdd c5Scaled
                          (sAdd c3Scaled (sumAlpha cert.rads))))))))))))
  Nat.ble 1 cert.tTail &&
  Nat.ble cert.tTail T_TAIL_MAX &&
  checkAllRadii cert.rads &&
  Nat.beq (countUnitRadii cert.rads) 1 &&
  checkAllPlanarCuts cert.rads cert.cuts &&
  sEq (sSub (sOfNat cert.zZeroScaled) (allCutsSumAt 0 cert.cuts))
      (sOfNat (Nat.mul 2 cert.bBoundNum)) &&
  checkRadiiAggregation c25Scaled cert.cuts 0 cert.rads &&
  sGeNat gZero W2_DEN &&
  Nat.ble (calcMQuadUb25D c3Scaled.mag c5Scaled.mag c7Scaled.mag
            c9Scaled.mag c11Scaled.mag c13Scaled.mag c15Scaled.mag
            c17Scaled.mag c19Scaled.mag c21Scaled.mag c23Scaled.mag cert.rads)
          cert.mQuadUb &&
  Nat.ble cert.mQuadUb (Nat.mul 4 W2_DEN) &&
  Nat.ble (calcSmallRQuad2 cert.rads) cert.smallRQuad2 &&
  Nat.ble (calcUnitA2Mag cert.rads) cert.unitA2Mag &&
  Nat.ble (Nat.add (Nat.mul 66 c3Scaled.mag)
            (Nat.add (Nat.mul 13 c5Scaled.mag)
              (Nat.add (Nat.mul 3 c7Scaled.mag)
                (Nat.add
                  (Nat.mul 2
                    (Nat.add c9Scaled.mag
                      (Nat.add c11Scaled.mag
                        (Nat.add c13Scaled.mag
                          (Nat.add c15Scaled.mag
                            (Nat.add c17Scaled.mag
                              (Nat.add c19Scaled.mag
                                (Nat.add c21Scaled.mag c23Scaled.mag))))))))
                  (Nat.mul 3 sMag)))))
          cert.errG &&
  Nat.ble (Nat.add (Nat.mul 2626 c3Scaled.mag)
            (Nat.add (Nat.mul 237 c5Scaled.mag)
              (Nat.add (Nat.mul 80 c7Scaled.mag)
                (Nat.add (Nat.mul 35 c9Scaled.mag)
                  (Nat.add (Nat.mul 36 c11Scaled.mag)
                    (Nat.add (Nat.mul 44 c13Scaled.mag)
                      (Nat.add (Nat.mul 52 c15Scaled.mag)
                        (Nat.add (Nat.mul 60 c17Scaled.mag)
                          (Nat.add (Nat.mul 68 c19Scaled.mag)
                            (Nat.add (Nat.mul 76 c21Scaled.mag)
                              (Nat.add (Nat.mul 84 c23Scaled.mag)
                                       (Nat.mul 115 sMag))))))))))))
          cert.errL &&
  Nat.ble (calcTailUb25D c3Scaled.mag c5Scaled.mag c7Scaled.mag
            c9Scaled.mag c11Scaled.mag c13Scaled.mag c15Scaled.mag
            c17Scaled.mag c19Scaled.mag c21Scaled.mag c23Scaled.mag
            cert.tTail cert.rads)
          cert.zZeroScaled

/-! ### Spherical Profile Fixed-Point Evaluators at Scale `B_EVAL = 2^40` -/

def evalSeriesEval25D (d u w : Nat) : SInt :=
  evalSeriesUW d (evenDensOf d) (oddDensOf d) u w

@[inline] def stepOdd25D (d invY2 : Nat) (omPrev omCurr : SInt) : SInt :=
  sTdivNat
    (sMulNat (sAdd omCurr (sNeg omPrev)) (Nat.mul (Nat.mul d (Nat.sub d 2)) invY2))
    B_EVAL

def evalTrigPair25D (dLo dHi n dy : Nat) (sVal cVal : SInt) : SInt × SInt :=
  let invY := Nat.div (Nat.mul B_EVAL dy) n
  let invY2 := Nat.div (Nat.mul invY invY) B_EVAL
  let om3 := sTdivNat (sMulNat sVal invY) B_EVAL
  let om5 := sTdivNat (sMulNat (sAdd om3 (sNeg cVal)) (Nat.mul 3 invY2)) B_EVAL
  if Nat.beq dLo 3 && Nat.beq dHi 5 then (om3, om5)
  else
    let om7 := stepOdd25D 5 invY2 om3 om5
    let om9 := stepOdd25D 7 invY2 om5 om7
    if Nat.beq dLo 7 && Nat.beq dHi 9 then (om7, om9)
    else
      let om11 := stepOdd25D 9 invY2 om7 om9
      let om13 := stepOdd25D 11 invY2 om9 om11
      if Nat.beq dLo 11 && Nat.beq dHi 13 then (om11, om13)
      else
        let om15 := stepOdd25D 13 invY2 om11 om13
        let om17 := stepOdd25D 15 invY2 om13 om15
        if Nat.beq dLo 15 && Nat.beq dHi 17 then (om15, om17)
        else
          let om19 := stepOdd25D 17 invY2 om15 om17
          let om21 := stepOdd25D 19 invY2 om17 om19
          if Nat.beq dLo 19 && Nat.beq dHi 21 then (om19, om21)
          else
            let om23 := stepOdd25D 21 invY2 om19 om21
            let om25 := stepOdd25D 23 invY2 om21 om23
            (om23, om25)

def evalOmPair25D (dLo dHi rNum rDen rHi t0Num : Nat) : Bool × SInt × SInt :=
  let n := Nat.mul rNum t0Num
  let dy := Nat.mul T_GRID rDen
  if !(Nat.ble (Nat.mul 40 dy) n) then
    let u := Nat.div (Nat.mul B_SER (Nat.mul n n)) (Nat.mul 2 (Nat.mul dy dy))
    let w := Nat.div (Nat.mul u u) B_SER
    (true, evalSeriesEval25D dLo u w, evalSeriesEval25D dHi u w)
  else
    let sc := evalSinCosNat T_GRID rHi t0Num
    if !sc.ok then (false, sZero, sZero)
    else
      let sVal := sMulNat (sSigned (!sc.sinNeg) sc.sinMag) LO_TO_EVAL
      let cVal := sMulNat (sSigned (!sc.cosNeg) sc.cosMag) LO_TO_EVAL
      let (vLo, vHi) := evalTrigPair25D dLo dHi n dy sVal cVal
      (true, vLo, vHi)

/-! ### Midpoint Taylor Verifier (`checkMidpointAt25D`, `checkBandChain25D`) -/

def curvTerm25D (mag d k : Nat) : Nat :=
  if Nat.beq k 0 then cdivNat mag d
  else minNat (cdivNat mag d) (Nat.add (omUb25D mag d k) (omUb25D mag (Nat.add d 2) k))

def mSecondDerivUb25D (cert : GlobalCert25D)
    (c3Mag c5Mag c7Mag c9Mag c11Mag c13Mag c15Mag c17Mag c19Mag c21Mag c23Mag tLoNum : Nat) : Nat :=
  let k := Nat.div tLoNum T_GRID
  Nat.add cert.smallRQuad2
    (Nat.add (curvTerm25D c3Mag 3 k)
      (Nat.add (curvTerm25D c5Mag 5 k)
        (Nat.add (curvTerm25D c7Mag 7 k)
          (Nat.add (curvTerm25D c9Mag 9 k)
            (Nat.add (curvTerm25D c11Mag 11 k)
              (Nat.add (curvTerm25D c13Mag 13 k)
                (Nat.add (curvTerm25D c15Mag 15 k)
                  (Nat.add (curvTerm25D c17Mag 17 k)
                    (Nat.add (curvTerm25D c19Mag 19 k)
                      (Nat.add (curvTerm25D c21Mag 21 k)
                        (Nat.add (curvTerm25D c23Mag 23 k)
                                 (curvTerm25D cert.unitA2Mag 25 k))))))))))))

def accumRadiiMidpoint25D (t0Num : Nat) :
    List RationalRadius → SInt → SInt → Bool × SInt × SInt
  | [], gAcc, lAcc => (true, gAcc, lAcc)
  | r :: rs, gAcc, lAcc =>
    let (ok, om23, om25) := evalOmPair25D 23 25 r.rNum r.rDen r.rHi t0Num
    if !ok then (false, sZero, sZero)
    else
      let gNext := sAdd gAcc (sMul r.alpha om25)
      let lNext := sAdd lAcc (sMul (sMulNat r.alpha 23) (sSub om23 om25))
      accumRadiiMidpoint25D t0Num rs gNext lNext

def checkMidpointWith25D
    (omFn : Nat → Nat → Nat → Nat → Nat → Nat → Bool × SInt × SInt)
    (accumFn : Nat → List RationalRadius → SInt → SInt → Bool × SInt × SInt)
    (cert : GlobalCert25D) (t0Num hNum : Nat) : Bool :=
  if !(Nat.ble 1 hNum &&
       Nat.ble (Nat.add T_HALF hNum) t0Num &&
       Nat.ble (Nat.add t0Num hNum) (Nat.mul cert.tTail T_GRID)) then false
  else
    let tLoNum := Nat.sub t0Num hNum
    let sc1 := evalSinCosNat T_GRID B_HI t0Num
    if !sc1.ok then false
    else
      let c1Eval := sMulNat (sSigned (!sc1.cosNeg) sc1.cosMag) LO_TO_EVAL
      let (ok35, om3Val, om5Val) := omFn 3 5 1 1 B_HI t0Num
      let (ok79, om7Val, om9Val) := omFn 7 9 1 1 B_HI t0Num
      let (ok1113, om11Val, om13Val) := omFn 11 13 1 1 B_HI t0Num
      let (ok1517, om15Val, om17Val) := omFn 15 17 1 1 B_HI t0Num
      let (ok1921, om19Val, om21Val) := omFn 19 21 1 1 B_HI t0Num
      let (ok2325, om23Val, _) := omFn 23 25 1 1 B_HI t0Num
      if !(ok35 && ok79 && ok1113 && ok1517 && ok1921 && ok2325) then false
      else
        let c23Scaled := sMulNat cert.c23 2
        let c21Scaled := sMulNat cert.c21 2
        let c19Scaled := sMulNat cert.c19 2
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
                          (sAdd (sMul c17Scaled om17Val)
                            (sAdd (sMul c19Scaled om19Val)
                              (sAdd (sMul c21Scaled om21Val)
                                    (sMul c23Scaled om23Val)))))))))))
        let lInit :=
          sAdd (sMul c3Scaled (sSub c1Eval om3Val))
            (sAdd (sMul (sMulNat c5Scaled 3) (sSub om3Val om5Val))
              (sAdd (sMul (sMulNat c7Scaled 5) (sSub om5Val om7Val))
                (sAdd (sMul (sMulNat c9Scaled 7) (sSub om7Val om9Val))
                  (sAdd (sMul (sMulNat c11Scaled 9) (sSub om9Val om11Val))
                    (sAdd (sMul (sMulNat c13Scaled 11) (sSub om11Val om13Val))
                      (sAdd (sMul (sMulNat c15Scaled 13) (sSub om13Val om15Val))
                        (sAdd (sMul (sMulNat c17Scaled 15) (sSub om15Val om17Val))
                          (sAdd (sMul (sMulNat c19Scaled 17) (sSub om17Val om19Val))
                            (sAdd (sMul (sMulNat c21Scaled 19) (sSub om19Val om21Val))
                                  (sMul (sMulNat c23Scaled 21) (sSub om21Val om23Val)))))))))))
        let (radsOk, gApp, lApp) := accumFn t0Num cert.rads gInit lInit
        if !radsOk || gApp.neg then false
        else
          let m2Ub := mSecondDerivUb25D cert
            c3Scaled.mag c5Scaled.mag c7Scaled.mag
            c9Scaled.mag c11Scaled.mag c13Scaled.mag
            c15Scaled.mag c17Scaled.mag c19Scaled.mag
            c21Scaled.mag c23Scaled.mag tLoNum
          let quadTerm := cdivNat
            (Nat.mul (Nat.mul (Nat.mul (Nat.mul B_EVAL t0Num) m2Ub) hNum) hNum)
            (Nat.mul 2 (Nat.mul T_GRID T_GRID))
          let rhs := Nat.add (Nat.mul t0Num cert.errG)
                       (Nat.add (Nat.mul hNum (Nat.add lApp.mag cert.errL)) quadTerm)
          Nat.ble rhs (Nat.mul t0Num gApp.mag)

def checkMidpointAt25D (cert : GlobalCert25D) (t0Num hNum : Nat) : Bool :=
  checkMidpointWith25D evalOmPair25D accumRadiiMidpoint25D cert t0Num hNum

def checkBandChain25D (cert : GlobalCert25D) : Nat → Nat → List Nat → Bool
  | cur, targetEnd, [] => Nat.beq cur targetEnd
  | cur, targetEnd, h :: hs =>
    Nat.ble T_HALF cur &&
    checkMidpointAt25D cert (Nat.add cur h) h &&
    checkBandChain25D cert (Nat.add cur (Nat.mul 2 h)) targetEnd hs

end TruthMines.UnitDistanceDensity25D
