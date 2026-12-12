import TruthMines.Core.KernelFixedPoint

/-!
# Computable Fixed-Point Planar-Hypermetric and Bessel-Hankel Interval Checker for `ℝ²⁴`

Zero-Mathlib Lean 4 verifier (importing only `TruthMines.Core.KernelFixedPoint`, using pure
`Nat` / `Bool` / `List` primitives) for the 24D unit-distance-avoiding dual certificate.
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity24D

export TruthMines.KernelFixedPoint (
  B_HI B_LO HI_TO_LO PI_HALF_HI PI_FOURTH_HI
  SInt cdivNat minNat
  sZero sOfNat sSigned sNeg sAdd sMul sMulNat sTdivNat sEq sGeNat
  listLenNat listNthNat
  SinCosVal evalFromU evalFromQ evalSinCosNat
)

/-- Common denominator `10^13` for rational dual multipliers. -/
def W_DEN : Nat := 10000000000000

/-- Doubled denominator `2 * 10^13` clearing the `1 / 2` factor in `Q_{i,j} = b_i b_j / 2`. -/
def W2_DEN : Nat := 20000000000000

/-- Exact doubling relation between `W2_DEN` and `W_DEN`. -/
theorem w2_den_eq_two_mul_w_den : W2_DEN = 2 * W_DEN := rfl

/-- Dyadic grid denominator `65536` (`2^16`) for interval endpoints and midpoints `t = tNum / 65536`. -/
def T_GRID : Nat := 65536

/-- Near-origin band cutoff `32768` (`t = 1 / 2`). -/
def T_HALF : Nat := 32768

/-- Maximum admissible tail cutoff `4096` (`T_TAIL_MAX_NUM = 4096 * 65536 = 268435456`). -/
def T_TAIL_MAX : Nat := 4096
def T_TAIL_MAX_NUM : Nat := 268435456

/-- Fixed-point evaluation scale `2^40 = 512 * B_LO` for all 24D Bessel and spherical profile evaluators. -/
def B_EVAL : Nat := 1099511627776

/-- Exact scale multiplier `B_EVAL / B_LO = 512`. -/
def LO_TO_EVAL : Nat := 512

/-- High-precision internal scale `2^136` for positive even/odd Bessel series evaluation on `[0, 40)`. -/
def B_SER : Nat := 87112285931760246646623899502532662132736

/-- Scale ratio `B_SER / B_EVAL = 2^96`. -/
def SER_TO_EVAL : Nat := 79228162514264337593543950336

/-- Exact `2^48`-scaled Hankel amplitude numerator (`hankelAmp = HANKEL_AMP_HI / B_HI`). -/
def HANKEL_AMP_HI : Nat := 158805249889499

def j0EvenDens : List Nat := [4, 144, 900, 3136, 8100, 17424, 33124, 57600, 93636, 144400, 213444, 304704, 422500, 571536, 756900, 984064, 1258884, 1587600, 1976836, 2433600, 2965284, 3579664, 4284900, 5089536, 6002500, 7033104, 8191044, 9486400, 10929636, 12531600, 14303524, 16257024, 18404100, 20757136, 23328900, 26132544, 29181604, 32490000, 36072036, 39942400, 44116164, 48608784, 53436100, 58614336]
def j0OddDens  : List Nat := [36, 400, 1764, 5184, 12100, 24336, 44100, 73984, 116964, 176400, 256036, 360000, 492804, 659344, 864900, 1115136, 1416100, 1774224, 2196324, 2689600, 3261636, 3920400, 4674244, 5531904, 6502500, 7595536, 8820900, 10188864, 11710084, 13395600, 15256836, 17305600, 19554084, 22014864, 24700900, 27625536, 30802500, 34245904, 37970244, 41990400, 46321636, 50979600, 55980324, 61340224]
def om4EvenDens : List Nat := [12, 240, 1260, 4032, 9900, 20592, 38220, 65280, 104652, 159600, 233772, 331200, 456300, 613872, 809100, 1047552, 1335180, 1678320, 2083692, 2558400, 3109932, 3746160, 4475340, 5306112, 6247500, 7308912, 8500140, 9831360, 11313132, 12956400, 14772492, 16773120, 18970380, 21376752, 24005100, 26868672, 29981100, 33356400, 37008972, 40953600, 45205452, 49780080, 54693420, 59961792]
def om4OddDens  : List Nat := [72, 600, 2352, 6480, 14520, 28392, 50400, 83232, 129960, 194040, 279312, 390000, 530712, 706440, 922560, 1184832, 1499400, 1872792, 2311920, 2824080, 3416952, 4098600, 4877472, 5762400, 6762600, 7887672, 9147600, 10552752, 12113880, 13842120, 15748992, 17846400, 20146632, 22662360, 25406640, 28392912, 31635000, 35147112, 38943840, 43040160, 47451432, 52193400, 57282192, 62734320]
def om6EvenDens : List Nat := [24, 360, 1680, 5040, 11880, 24024, 43680, 73440, 116280, 175560, 255024, 358800, 491400, 657720, 863040, 1113024, 1413720, 1771560, 2193360, 2686320, 3258024, 3916440, 4669920, 5527200, 6497400, 7590024, 8814960, 10182480, 11703240, 13388280, 15249024, 17297280, 19545240, 22005480, 24690960, 27615024, 30791400, 34234200, 37957920, 41977440, 46308024, 50965320, 55965360, 61324560]
def om6OddDens  : List Nat := [120, 840, 3024, 7920, 17160, 32760, 57120, 93024, 143640, 212520, 303600, 421200, 570024, 755160, 982080, 1256640, 1585080, 1974024, 2430480, 2961840, 3575880, 4280760, 5085024, 5997600, 7027800, 8185320, 9480240, 10923024, 12524520, 14295960, 16248960, 18395520, 20748024, 23319240, 26122320, 29170800, 32478600, 36060024, 39929760, 44102880, 48594840, 53421480, 58599024, 64144080]
def om8EvenDens : List Nat := [40, 504, 2160, 6160, 14040, 27720, 49504, 82080, 128520, 192280, 277200, 387504, 527800, 703080, 918720, 1180480, 1494504, 1867320, 2305840, 2817360, 3409560, 4090504, 4868640, 5752800, 6752200, 7876440, 9135504, 10539760, 12099960, 13827240, 15733120, 17829504, 20128680, 22643320, 25386480, 28371600, 31612504, 35123400, 38918880, 43013920, 47423880, 52164504, 57251920, 62702640]
def om8OddDens  : List Nat := [180, 1120, 3780, 9504, 20020, 37440, 64260, 103360, 158004, 231840, 328900, 453600, 610740, 805504, 1043460, 1330560, 1673140, 2077920, 2552004, 3102880, 3738420, 4466880, 5296900, 6237504, 7298100, 8488480, 9818820, 11299680, 12942004, 14757120, 16756740, 18952960, 21358260, 23985504, 26847940, 29959200, 33333300, 36984640, 40928004, 45178560, 49751860, 54663840, 59930820, 65569504]
def om10EvenDens : List Nat := [60, 672, 2700, 7392, 16380, 31680, 55692, 91200, 141372, 209760, 300300, 417312, 565500, 749952, 976140, 1249920, 1577532, 1965600, 2421132, 2951520, 3564540, 4268352, 5071500, 5982912, 7011900, 8168160, 9461772, 10903200, 12503292, 14273280, 16224780, 18369792, 20720700, 23290272, 26091660, 29138400, 32444412, 36024000, 39891852, 44063040, 48553020, 53377632, 58553100, 64096032]
def om10OddDens  : List Nat := [252, 1440, 4620, 11232, 23100, 42432, 71820, 114240, 173052, 252000, 355212, 487200, 652860, 857472, 1106700, 1406592, 1763580, 2184480, 2676492, 3247200, 3904572, 4656960, 5513100, 6482112, 7573500, 8797152, 10163340, 11682720, 13366332, 15225600, 17272332, 19518720, 21977340, 24661152, 27583500, 30758112, 34199100, 37920960, 41938572, 46267200, 50922492, 55920480, 61277580, 67010592]
def om12EvenDens : List Nat := [84, 864, 3300, 8736, 18900, 35904, 62244, 100800, 154836, 228000, 324324, 448224, 604500, 798336, 1035300, 1321344, 1662804, 2066400, 2539236, 3088800, 3722964, 4449984, 5278500, 6217536, 7276500, 8465184, 9793764, 11272800, 12913236, 14726400, 16724004, 18918144, 21321300, 23946336, 26806500, 29915424, 33287124, 36936000, 40876836, 45124800, 49695444, 54604704, 59868900, 65504736]
def om12OddDens  : List Nat := [336, 1800, 5544, 13104, 26400, 47736, 79800, 125664, 188784, 273000, 382536, 522000, 696384, 911064, 1171800, 1484736, 1856400, 2293704, 2803944, 3394800, 4074336, 4851000, 5733624, 6731424, 7854000, 9111336, 10513800, 12072144, 13797504, 15701400, 17795736, 20092800, 22605264, 25346184, 28329000, 31567536, 35076000, 38868984, 42961464, 47368800, 52106736, 57191400, 62639304, 68467344]
def om14EvenDens : List Nat := [112, 1080, 3960, 10192, 21600, 40392, 69160, 110880, 168912, 247000, 349272, 480240, 644800, 848232, 1096200, 1394752, 1750320, 2169720, 2660152, 3229200, 3884832, 4635400, 5489640, 6456672, 7546000, 8767512, 10131480, 11648560, 13329792, 15186600, 17230792, 19474560, 21930480, 24611512, 27531000, 30702672, 34140640, 37859400, 41873832, 46199200, 50851152, 55845720, 61199320, 66928752]
def om14OddDens  : List Nat := [432, 2200, 6552, 15120, 29920, 53352, 88200, 137632, 205200, 294840, 410872, 558000, 741312, 966280, 1238760, 1564992, 1951600, 2405592, 2934360, 3545680, 4247712, 5049000, 5958472, 6985440, 8139600, 9431032, 10870200, 12467952, 14235520, 16184520, 18326952, 20675200, 23242032, 26040600, 29084440, 32387472, 35964000, 39828712, 43996680, 48483360, 53304592, 58476600, 64015992, 69939760]
def om16EvenDens : List Nat := [144, 1320, 4680, 11760, 24480, 45144, 76440, 121440, 183600, 266760, 375144, 513360, 686400, 899640, 1158840, 1470144, 1840080, 2275560, 2783880, 3372720, 4050144, 4824600, 5704920, 6700320, 7820400, 9075144, 10474920, 12030480, 13752960, 15653880, 17745144, 20039040, 22548240, 25285800, 28265160, 31500144, 35004960, 38794200, 42882840, 47286240, 52020144, 57100680, 62544360, 68368080]
def om16OddDens  : List Nat := [540, 2640, 7644, 17280, 33660, 59280, 97020, 150144, 222300, 317520, 440220, 595200, 787644, 1023120, 1307580, 1647360, 2049180, 2520144, 3067740, 3699840, 4424700, 5250960, 6187644, 7244160, 8430300, 9756240, 11232540, 12870144, 14680380, 16674960, 18865980, 21265920, 23887644, 26744400, 29849820, 33217920, 36863100, 40800144, 45044220, 49610880, 54516060, 59776080, 65407644, 71427840]
def om18EvenDens : List Nat := [180, 1584, 5460, 13440, 27540, 50160, 84084, 132480, 198900, 287280, 401940, 547584, 729300, 952560, 1223220, 1547520, 1932084, 2383920, 2910420, 3519360, 4218900, 5017584, 5924340, 6948480, 8099700, 9388080, 10824084, 12418560, 14182740, 16128240, 18267060, 20611584, 23174580, 25969200, 29008980, 32307840, 35880084, 39740400, 43903860, 48385920, 53202420, 58369584, 63904020, 69822720]
def om18OddDens  : List Nat := [660, 3120, 8820, 19584, 37620, 65520, 106260, 163200, 240084, 341040, 470580, 633600, 835380, 1081584, 1378260, 1731840, 2149140, 2637360, 3204084, 3857280, 4605300, 5456880, 6421140, 7507584, 8726100, 10086960, 11600820, 13278720, 15132084, 17172720, 19412820, 21864960, 24542100, 27457584, 30625140, 34058880, 37773300, 41783280, 46104084, 50751360, 55741140, 61089840, 66814260, 72931584]
def om20EvenDens : List Nat := [220, 1872, 6300, 15232, 30780, 55440, 92092, 144000, 214812, 308560, 429660, 582912, 773500, 1006992, 1289340, 1626880, 2026332, 2494800, 3039772, 3669120, 4391100, 5214352, 6147900, 7201152, 8383900, 9706320, 11178972, 12812800, 14619132, 16609680, 18796540, 21192192, 23809500, 26661712, 29762460, 33125760, 36766012, 40698000, 44936892, 49498240, 54397980, 59652432, 65278300, 71292672]
def om20OddDens  : List Nat := [792, 3640, 10080, 22032, 41800, 72072, 115920, 176800, 258552, 365400, 501952, 673200, 884520, 1141672, 1450800, 1818432, 2251480, 2757240, 3343392, 4018000, 4789512, 5666760, 6658960, 7775712, 9027000, 10423192, 11975040, 13693680, 15590632, 17677800, 19967472, 22472320, 25205400, 28180152, 31410400, 34910352, 38694600, 42778120, 47176272, 51904800, 56979832, 62417880, 68235840, 74450992]
def om22EvenDens : List Nat := [264, 2184, 7200, 17136, 34200, 60984, 100464, 156000, 231336, 330600, 458304, 619344, 819000, 1062936, 1357200, 1708224, 2122824, 2608200, 3171936, 3822000, 4566744, 5414904, 6375600, 7458336, 8673000, 10029864, 11539584, 13213200, 15062136, 17098200, 19333584, 21780864, 24453000, 27363336, 30525600, 33953904, 37662744, 41667000, 45981936, 50623200, 55606824, 60949224, 66667200, 72777936]
def om22OddDens  : List Nat := [936, 4200, 11424, 24624, 46200, 78936, 126000, 190944, 277704, 390600, 534336, 714000, 935064, 1203384, 1525200, 1907136, 2356200, 2879784, 3485664, 4182000, 4977336, 5880600, 6901104, 8048544, 9333000, 10764936, 12355200, 14115024, 16056024, 18190200, 20529936, 23088000, 25877544, 28912104, 32205600, 35772336, 39627000, 43784664, 48260784, 53071200, 58232136, 63760200, 69672384, 75986064]
def om24EvenDens : List Nat := [312, 2520, 8160, 19152, 37800, 66792, 109200, 168480, 248472, 353400, 487872, 656880, 865800, 1120392, 1426800, 1791552, 2221560, 2724120, 3306912, 3978000, 4745832, 5619240, 6607440, 7720032, 8967000, 10358712, 11905920, 13619760, 15511752, 17593800, 19878192, 22377600, 25105080, 28074072, 31298400, 34792272, 38570280, 42647400, 47038992, 51760800, 56828952, 62259960, 68070720, 74278512]
def om24OddDens  : List Nat := [1092, 4800, 12852, 27360, 50820, 86112, 136500, 205632, 297540, 416640, 567732, 756000, 987012, 1266720, 1601460, 1997952, 2463300, 3004992, 3630900, 4349280, 5168772, 6098400, 7147572, 8326080, 9644100, 11112192, 12741300, 14542752, 16528260, 18709920, 21100212, 23712000, 26558532, 29653440, 33010740, 36644832, 40570500, 44802912, 49357620, 54250560, 59498052, 65116800, 71123892, 77536800]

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

structure GlobalCert24D where
  bBoundNum : Nat
  cTwentyFour : SInt
  cTwentyTwo : SInt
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

/-! ### Global Certificate Verification (`checkGlobalCert24D`) -/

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

def checkRadiiAggregation (cTwentyFourScaled : SInt) (cuts : List RawPlanarCut) :
    Nat → List RationalRadius → Bool
  | _, [] => true
  | idx, r :: rs =>
    let base := if Nat.beq r.rNum r.rDen then cTwentyFourScaled else sZero
    sEq (sAdd base (allCutsSumAt (Nat.add idx 1) cuts)) r.alpha &&
    checkRadiiAggregation cTwentyFourScaled cuts (Nat.add idx 1) rs

def sumAlpha : List RationalRadius → SInt
  | [] => sZero
  | r :: rs => sAdd r.alpha (sumAlpha rs)

def sumAlphaMag : List RationalRadius → Nat
  | [] => 0
  | r :: rs => Nat.add r.alpha.mag (sumAlphaMag rs)

def sumRadiiQuadUb24D : List RationalRadius → Nat
  | [] => 0
  | r :: rs =>
    Nat.add (cdivNat (Nat.mul r.alpha.mag (Nat.mul r.rNum r.rNum))
                     (Nat.mul 48 (Nat.mul r.rDen r.rDen)))
            (sumRadiiQuadUb24D rs)

def calcMQuadUb24D (cJ2Mag cFourMag cSixMag cEightMag cTenMag cTwelveMag cFourteenMag cSixteenMag cEighteenMag cTwentyMag cTwentyTwoMag : Nat)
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
                    (Nat.add (cdivNat cTwentyMag 40)
                      (Nat.add (cdivNat cTwentyTwoMag 44)
                        (sumRadiiQuadUb24D rads)))))))))))

def sumRadiiTailUb24D (tTail : Nat) : List RationalRadius → Nat
  | [] => 0
  | r :: rs =>
    let pt := Nat.mul r.rNum tTail
    let q := r.rDen
    let term :=
      if Nat.ble (Nat.mul 4 q) pt then
        let q2 := Nat.mul q q
        let q4 := Nat.mul q2 q2
        let q8 := Nat.mul q4 q4
        let q11 := Nat.mul (Nat.mul q8 q2) q
        let pt2 := Nat.mul pt pt
        let pt4 := Nat.mul pt2 pt2
        let pt8 := Nat.mul pt4 pt4
        let pt11 := Nat.mul (Nat.mul pt8 pt2) pt
        minNat r.alpha.mag (cdivNat (Nat.mul r.alpha.mag (Nat.mul 81749606400 q11)) pt11)
      else r.alpha.mag
    Nat.add term (sumRadiiTailUb24D tTail rs)

def calcTailUb24D (cJ2Mag cFourMag cSixMag cEightMag cTenMag cTwelveMag cFourteenMag cSixteenMag cEighteenMag cTwentyMag cTwentyTwoMag sTail : Nat)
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
  let t10 := Nat.mul t9 tTail
  Nat.add (cdivNat cJ2Mag sTail)
    (Nat.add (cdivNat (Nat.mul 2 cFourMag) s3)
      (Nat.add (cdivNat (Nat.mul 8 cSixMag) s5)
        (Nat.add (cdivNat (Nat.mul 24 cEightMag) t3)
          (Nat.add (cdivNat (Nat.mul 384 cTenMag) t4)
            (Nat.add (cdivNat (Nat.mul 3840 cTwelveMag) t5)
              (Nat.add (cdivNat (Nat.mul 46080 cFourteenMag) t6)
                (Nat.add (cdivNat (Nat.mul 645120 cSixteenMag) t7)
                  (Nat.add (cdivNat (Nat.mul 10321920 cEighteenMag) t8)
                    (Nat.add (cdivNat (Nat.mul 185794560 cTwentyMag) t9)
                      (Nat.add (cdivNat (Nat.mul 3715891200 cTwentyTwoMag) t10)
                        (sumRadiiTailUb24D tTail rads)))))))))))

def checkGlobalCert24D (cert : GlobalCert24D) : Bool :=
  let cTwentyFourScaled := sMulNat cert.cTwentyFour 2
  let cTwentyTwoScaled := sMulNat cert.cTwentyTwo 2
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
      (sAdd cTwentyTwoScaled
        (sAdd cTwentyScaled
          (sAdd cEighteenScaled
            (sAdd cSixteenScaled
              (sAdd cFourteenScaled
                (sAdd cTwelveScaled
                  (sAdd cTenScaled
                    (sAdd cEightScaled
                      (sAdd cSixScaled
                        (sAdd cFourScaled (sumAlpha cert.rads)))))))))))
  Nat.ble 4 cert.sTail &&
  Nat.ble (Nat.mul cert.sTail cert.sTail) T_TAIL_MAX &&
  checkAllRadii cert.rads &&
  Nat.beq (countUnitRadii cert.rads) 1 &&
  checkAllPlanarCuts cert.rads cert.cuts &&
  sEq (sAdd (sOfNat (Nat.mul 2 cert.bBoundNum)) (allCutsSumAt 0 cert.cuts))
      (sOfNat cert.zZeroScaled) &&
  checkRadiiAggregation cTwentyFourScaled cert.cuts 0 cert.rads &&
  sGeNat gZero W2_DEN &&
  Nat.ble (calcMQuadUb24D cJ2Scaled.mag cFourScaled.mag cSixScaled.mag cEightScaled.mag
            cTenScaled.mag cTwelveScaled.mag cFourteenScaled.mag cSixteenScaled.mag cEighteenScaled.mag
            cTwentyScaled.mag cTwentyTwoScaled.mag cert.rads)
          cert.mQuadUb &&
  Nat.ble cert.mQuadUb (Nat.mul 4 W2_DEN) &&
  Nat.ble (Nat.add (Nat.mul 448000 cJ2Scaled.mag)
            (Nat.add (Nat.mul 5440 cFourScaled.mag)
              (Nat.add (Nat.mul 2000 cSixScaled.mag)
                (Nat.add (Nat.mul 120 cEightScaled.mag)
                  (Nat.add (Nat.mul 70 cTenScaled.mag)
                    (Nat.add (Nat.mul 16 cTwelveScaled.mag)
                      (Nat.add (Nat.mul 12 cFourteenScaled.mag)
                        (Nat.add (Nat.mul 8 cSixteenScaled.mag)
                          (Nat.add (Nat.mul 8 cEighteenScaled.mag)
                            (Nat.add (Nat.mul 8 cTwentyScaled.mag)
                              (Nat.add (Nat.mul 8 cTwentyTwoScaled.mag)
                                       (Nat.mul 8 sMag))))))))))))
          cert.errG &&
  Nat.ble (Nat.add (Nat.mul 345600000 cJ2Scaled.mag)
            (Nat.add (Nat.mul 896000 cFourScaled.mag)
              (Nat.add (Nat.mul 29760 cSixScaled.mag)
                (Nat.add (Nat.mul 12720 cEightScaled.mag)
                  (Nat.add (Nat.mul 1520 cTenScaled.mag)
                    (Nat.add (Nat.mul 860 cTwelveScaled.mag)
                      (Nat.add (Nat.mul 336 cFourteenScaled.mag)
                        (Nat.add (Nat.mul 280 cSixteenScaled.mag)
                          (Nat.add (Nat.mul 256 cEighteenScaled.mag)
                            (Nat.add (Nat.mul 288 cTwentyScaled.mag)
                              (Nat.add (Nat.mul 320 cTwentyTwoScaled.mag)
                                       (Nat.mul 352 sMag))))))))))))
          cert.errL &&
  Nat.ble (calcTailUb24D cJ2Scaled.mag cFourScaled.mag cSixScaled.mag cEightScaled.mag
            cTenScaled.mag cTwelveScaled.mag cFourteenScaled.mag cSixteenScaled.mag cEighteenScaled.mag
            cTwentyScaled.mag cTwentyTwoScaled.mag cert.sTail cert.rads)
          cert.zZeroScaled

/-! ### Bessel & Spherical Profile Fixed-Point Evaluators at Scale `B_EVAL = 2^40` -/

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

def evalHankelWithSqrt24D (sqrtFn : Nat → Nat) (rHi t0Num n dy : Nat) :
    Bool × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt :=
  let sc := evalSinCosNat T_GRID rHi t0Num
  if !sc.ok then (false, sZero, sZero, sZero, sZero, sZero, sZero, sZero, sZero, sZero, sZero, sZero, sZero, sZero) else
  let sVal := sMulNat (sSigned (!sc.sinNeg) sc.sinMag) LO_TO_EVAL
  let cVal := sMulNat (sSigned (!sc.cosNeg) sc.cosMag) LO_TO_EVAL
  let invY := Nat.div (Nat.mul B_EVAL dy) n
  let invY2 := Nat.div (Nat.mul invY invY) B_EVAL
  let invY3 := Nat.div (Nat.mul invY2 invY) B_EVAL
  let invY4 := Nat.div (Nat.mul invY2 invY2) B_EVAL
  let invY5 := Nat.div (Nat.mul invY4 invY) B_EVAL
  let invSqrtY := sqrtFn (Nat.div (Nat.mul (Nat.mul B_EVAL B_EVAL) dy) n)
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
  let om22 := sTdivNat (sMulNat (sAdd om20 (sNeg om18)) (Nat.mul 360 invY2)) B_EVAL
  let om24 := sTdivNat (sMulNat (sAdd om22 (sNeg om20)) (Nat.mul 440 invY2)) B_EVAL
  (true, j1, j2, om4, om6, om8, om10, om12, om14, om16, om18, om20, om22, om24)

def evalHankelLarge24D (rHi t0Num n dy : Nat) :
    Bool × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt :=
  evalHankelWithSqrt24D Nat.sqrt rHi t0Num n dy

def refUnitSeries24D (t0Num u w : Nat) :
    Bool × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt :=
  let j0 := evalSeriesUW 1 j0EvenDens j0OddDens u w
  let om4 := evalSeriesUW 2 om4EvenDens om4OddDens u w
  let om6 := evalSeriesUW 3 om6EvenDens om6OddDens u w
  let om8 := evalSeriesUW 4 om8EvenDens om8OddDens u w
  let om10 := evalSeriesUW 5 om10EvenDens om10OddDens u w
  let om12 := evalSeriesUW 6 om12EvenDens om12OddDens u w
  let om14 := evalSeriesUW 7 om14EvenDens om14OddDens u w
  let om16 := evalSeriesUW 8 om16EvenDens om16OddDens u w
  let om18 := evalSeriesUW 9 om18EvenDens om18OddDens u w
  let om20 := evalSeriesUW 10 om20EvenDens om20OddDens u w
  let om22 := evalSeriesUW 11 om22EvenDens om22OddDens u w
  let j1 := sTdivNat (sMulNat om4 t0Num) (Nat.mul 2 T_GRID)
  (true, j1, sAdd om4 (sNeg j0), om4, om6, om8, om10, om12, om14, om16, om18, om20, om22)

def evalUnitBesselWith24D
    (serFn : Nat → Nat → Nat → Bool × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt)
    (wFn : Nat → Nat)
    (hankelFn : Nat → Nat → Nat → Nat → Bool × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt)
    (t0Num : Nat) :
    Bool × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt :=
  if !(Nat.ble (Nat.mul 40 T_GRID) t0Num) then
    let u := Nat.div (Nat.mul B_SER (Nat.mul t0Num t0Num)) (Nat.mul 4 (Nat.mul T_GRID T_GRID))
    serFn t0Num u (wFn (Nat.mul u u))
  else
    let (ok, j1, j2, om4, om6, om8, om10, om12, om14, om16, om18, om20, om22, _) := hankelFn B_HI t0Num t0Num T_GRID
    (ok, j1, j2, om4, om6, om8, om10, om12, om14, om16, om18, om20, om22)

def evalUnitBessel24D (t0Num : Nat) :
    Bool × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt :=
  evalUnitBesselWith24D refUnitSeries24D (fun x => Nat.div x B_SER) evalHankelLarge24D t0Num

def refOm2224Series24D (u w : Nat) : Bool × SInt × SInt :=
  let om22 := evalSeriesUW 11 om22EvenDens om22OddDens u w
  let om24 := evalSeriesUW 12 om24EvenDens om24OddDens u w
  (true, om22, om24)

def evalOm22Om24With24D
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
    let (ok, _, _, _, _, _, _, _, _, _, _, _, om22, om24) := hankelFn rHi t0Num n dy
    (ok, om22, om24)

def evalOm22Om24Nat (rNum rDen rHi t0Num : Nat) : Bool × SInt × SInt :=
  evalOm22Om24With24D refOm2224Series24D (fun x => Nat.div x B_SER) evalHankelLarge24D rNum rDen rHi t0Num

/-! ### Midpoint Taylor Verifier (`checkMidpointAt24D`, `checkBandChain24D`) -/

def accumRadiiMidpoint24D (t0Num tLoNum : Nat) :
    List RationalRadius → SInt → SInt → Nat → Nat → Bool × SInt × SInt × Nat × Nat
  | [], gAcc, lAcc, constAcc, decayAcc => (true, gAcc, lAcc, constAcc, decayAcc)
  | r :: rs, gAcc, lAcc, constAcc, decayAcc =>
    let (ok, om22, om24) := evalOm22Om24Nat r.rNum r.rDen r.rHi t0Num
    if !ok then (false, sZero, sZero, 0, 0) else
    let gNext := sAdd gAcc (sMul r.alpha om24)
    let lNext := sAdd lAcc (sMul (sMulNat r.alpha 22) (sAdd om22 (sNeg om24)))
    if Nat.ble (Nat.mul (Nat.mul 16 T_GRID) r.rDen) (Nat.mul r.rNum tLoNum) then
      accumRadiiMidpoint24D t0Num tLoNum rs gNext lNext constAcc
        (Nat.add decayAcc (Nat.mul 4 r.alpha.mag))
    else
      let rCurv := cdivNat (Nat.mul r.alpha.mag (Nat.mul r.rNum r.rNum))
                           (Nat.mul 4 (Nat.mul r.rDen r.rDen))
      accumRadiiMidpoint24D t0Num tLoNum rs gNext lNext (Nat.add constAcc rCurv) decayAcc

def checkMidpointWith24D
    (sqrtFn : Nat → Nat)
    (unitFn : Nat → Bool × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt)
    (accumFn : Nat → Nat → List RationalRadius → SInt → SInt → Nat → Nat → Bool × SInt × SInt × Nat × Nat)
    (cert : GlobalCert24D) (t0Num hNum : Nat) : Bool :=
  let tTail := Nat.mul cert.sTail cert.sTail
  if !(Nat.ble 1 hNum && Nat.ble (Nat.add T_HALF hNum) t0Num &&
       Nat.ble (Nat.add t0Num hNum) (Nat.mul tTail T_GRID)) then false
  else
    let tLoNum := Nat.sub t0Num hNum
    let sLo := sqrtFn (Nat.div tLoNum T_GRID)
    let (uOk, j1Val, j2Val, om4Val, om6Val, om8Val, om10Val, om12Val, om14Val, om16Val, om18Val, om20Val, om22Val) :=
      unitFn t0Num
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
    let cTwentyScaled := sMulNat cert.cTwenty 2
    let cTwentyTwoScaled := sMulNat cert.cTwentyTwo 2
    let gInit := sAdd (sOfNat (Nat.mul cert.zZeroScaled B_EVAL))
                   (sAdd (sMul cJ2Scaled j2Val)
                     (sAdd (sMul cFourScaled om4Val)
                       (sAdd (sMul cSixScaled om6Val)
                         (sAdd (sMul cEightScaled om8Val)
                           (sAdd (sMul cTenScaled om10Val)
                             (sAdd (sMul cTwelveScaled om12Val)
                               (sAdd (sMul cFourteenScaled om14Val)
                                 (sAdd (sMul cSixteenScaled om16Val)
                                   (sAdd (sMul cEighteenScaled om18Val)
                                     (sAdd (sMul cTwentyScaled om20Val)
                                           (sMul cTwentyTwoScaled om22Val)))))))))))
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
                                 (sAdd (sMul (sMulNat cEighteenScaled 16) (sAdd om16Val (sNeg om18Val)))
                                   (sAdd (sMul (sMulNat cTwentyScaled 18) (sAdd om18Val (sNeg om20Val)))
                                         (sMul (sMulNat cTwentyTwoScaled 20) (sAdd om20Val (sNeg om22Val))))))))))))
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
                          (Nat.add (cdivNat cEighteenScaled.mag 4)
                            (Nat.add (cdivNat cTwentyScaled.mag 4)
                                     (cdivNat cTwentyTwoScaled.mag 4)))))))))
    let initDecay :=
      if Nat.ble (Nat.mul 16 T_GRID) tLoNum then
        Nat.add (Nat.mul 2 cSixScaled.mag)
          (Nat.add cEightScaled.mag
            (Nat.add cTenScaled.mag
              (Nat.add cTwelveScaled.mag
                (Nat.add (Nat.mul 2 cFourteenScaled.mag)
                  (Nat.add (Nat.mul 2 cSixteenScaled.mag)
                    (Nat.add (Nat.mul 2 cEighteenScaled.mag)
                      (Nat.add (Nat.mul 2 cTwentyScaled.mag)
                               (Nat.mul 3 cTwentyTwoScaled.mag))))))))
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

def checkMidpointAt24D (cert : GlobalCert24D) (t0Num hNum : Nat) : Bool :=
  checkMidpointWith24D Nat.sqrt evalUnitBessel24D accumRadiiMidpoint24D cert t0Num hNum

def checkBandChain24D (cert : GlobalCert24D) : Nat → Nat → List Nat → Bool
  | cur, targetEnd, [] => Nat.beq cur targetEnd
  | cur, targetEnd, h :: hs =>
    Nat.ble T_HALF cur &&
    checkMidpointAt24D cert (Nat.add cur h) h &&
    checkBandChain24D cert (Nat.add cur (Nat.mul 2 h)) targetEnd hs

end TruthMines.UnitDistanceDensity24D
