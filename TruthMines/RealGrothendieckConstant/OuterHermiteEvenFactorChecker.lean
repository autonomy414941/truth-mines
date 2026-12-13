import TruthMines.RealGrothendieckConstant.OuterHermiteProfileEngine

/-!
# Outer Even Hermite SVD Factor `ℓ¹` and Gershgorin Weight Pure-Kernel Certificate
-/

set_option maxRecDepth 200000

namespace TruthMines.RealGrothendieckConstant

def outerGershEvenWeights104 : List Nat := [23685429555929130483, 4160435863787408676, 2305835335526985142, 1649879354376071477, 1177164751688708369, 964003491555063297, 854464802829314374, 722646102034141313, 615509427531446480, 551003192844096157, 512027796600318284, 459924047839921616, 414638210040927004, 387323045020230381, 366980516037260700, 338273680361833656, 314000085899250598, 300499906534143556, 285284664952393683, 267173890598228507, 252192798750601972, 243859282879517407, 233047158968350386, 220865618903699330, 211341754182360050, 205483696353341681, 196902023456233886, 188177466562712976, 181766371545169929, 176892253518332855, 169302423176114969, 160746192020167839, 153734525832030385, 144618660222038147, 139802501611367092, 130392672151596484, 123686309457472895, 117325813586668788, 112669846471529934, 107448787728453508, 100594547121699557, 94154151222529680, 88162864765468449, 82671044622668856, 77606536153697076, 72823802647752561, 68407002435104078, 64529557860004769, 60933152467958282, 57148302591191305, 53094940745880264, 49011493787253945, 45082935824664697, 41390652510197596, 37949204873218797, 34746199442451064, 31758566911025884, 28966751751764117, 26368051972518017, 23960894038756711, 21762486555791327, 19765512638761689, 17986553267222997, 16373532410739660, 14939367751217785, 13621352806675955, 12419211290412908, 11201842723027148, 10055618875903743, 8956120410129033, 7961644376021758, 7058013043593754, 6198209034778086, 5350993124866550, 4624528779294599, 4263649945089025, 3692753819999573, 3109022778167116, 2834820171128369, 2487037939984580, 2193996266238527, 1929432457397611, 1797400502870739, 1511018331659640, 1342837718720514, 1127104176670218, 957266775737369, 804643958159337, 695584597200744, 600568640716633, 306599813111146, 94841658643068, 24170409025819, 5569273420372, 1210902789382, 250449147265, 54356106966, 15878032024, 11189498951, 8608642441, 9560451118, 9613763103, 8359143025, 7019803854]

def sumColSlot36 (m36 b35 sh : Nat) : List Nat → Nat → Nat
  | [], acc => acc
  | c :: cs, acc =>
      let v := (c >>> sh) &&& m36
      let mag := if v < b35 then b35 - v else v - b35
      withStrictNat (acc + mag) fun acc' =>
      sumColSlot36 m36 b35 sh cs acc'

def checkAll104SlotsL1 (cols : List Nat) : Bool :=
  let m36 := (1 <<< 36) - 1
  let b35 := 1 <<< 35
  let lim := 1 <<< 33
  let rec loopQ : Nat → Bool
    | 0 => true
    | r + 1 =>
        let q := 104 - (r + 1)
        if sumColSlot36 m36 b35 (36 * q) cols 0 < lim then loopQ r else false
  (cols.length == 633) && loopQ 104

def computeBiasedColSums104 (uPackedRows36 : List Nat) : List Nat :=
  let exp36To64 := mkExpandStrideSteps 7 36 64
  let rec sumLoop : List Nat → Nat → Nat
    | [], acc => acc
    | p :: ps, acc =>
        withStrictNat (acc + applyStrideSteps exp36To64 p) fun acc1 => sumLoop ps acc1
  withStrictNat (sumLoop uPackedRows36 0) fun sum64 =>
  let m64 := (1 <<< 64) - 1
  let rec extract104 : Nat → Nat → List Nat
    | 0, _ => []
    | k + 1, u => (u &&& m64) :: extract104 k (u >>> 64)
  withStrictListNat (extract104 104 sum64) id

def accumBiasedGramSlice26 (qLo : Nat) (uPackedRows36 : List Nat) : Nat :=
  let expRow84 := mkExpandStrideSteps 7 36 84
  let expCol8736 := mkExpandStrideSteps 5 36 8736
  let shSlice := qLo * 36
  let mSlice := (1 <<< (26 * 36)) - 1
  let rec loop : List Nat → Nat → Nat
    | [], acc => acc
    | p :: ps, acc =>
        withStrictNat (applyStrideSteps expRow84 p) fun uRow84 =>
        withStrictNat ((p >>> shSlice) &&& mSlice) fun pSlice =>
        withStrictNat (applyStrideSteps expCol8736 pSlice) fun uCol8736 =>
        withStrictNat (acc + uCol8736 * uRow84) fun acc' =>
        loop ps acc'
  loop uPackedRows36 0

def gershRowFromBiased84 (m84 baseConst qIdx sQ : Nat) :
    Nat → List Nat → Nat → Nat → Nat
  | _, [], _, acc => acc
  | pIdx, sP :: sPs, uRow, acc =>
      withStrictNat uRow fun uRowS =>
      let raw := uRowS &&& m84
      let posSide := raw + baseConst
      let negSide := (sQ + sP) <<< 35
      let term :=
        if pIdx == qIdx then posSide - negSide
        else if posSide >= negSide then posSide - negSide else negSide - posSide
      withStrictNat (acc + term) fun acc' =>
      gershRowFromBiased84 m84 baseConst qIdx sQ (pIdx + 1) sPs (uRowS >>> 84) acc'

def checkGershSlice26 (qLo : Nat) (uPackedRows36 expected104 : List Nat) : Bool :=
  let colSums := computeBiasedColSums104 uPackedRows36
  withStrictNat (accumBiasedGramSlice26 qLo uPackedRows36) fun gram26 =>
  let m84 := (1 <<< 84) - 1
  let mRow := (1 <<< 8736) - 1
  let baseConst := 1472 <<< 70
  let sSlice := (colSums.drop qLo).take 26
  let dSlice := (expected104.drop qLo).take 26
  let rec check26 : Nat → List Nat → List Nat → Nat → Bool
    | _, [], [], _ => true
    | j, sQ :: sQs, dExp :: dExps, gRem =>
        withStrictNat gRem fun gRemS =>
        let rowBits := gRemS &&& mRow
        let dGot := gershRowFromBiased84 m84 baseConst (qLo + j) sQ 0 colSums rowBits 0
        if dGot == dExp then check26 (j + 1) sQs dExps (gRemS >>> 8736) else false
    | _, _, _, _ => false
  (uPackedRows36.length == 1472) && (colSums.length == 104) &&
    (sSlice.length == 26) && (dSlice.length == 26) &&
    check26 0 sSlice dSlice gram26

theorem outerVeZeroCol_ok :
    (vePackedCols36.headD 0 == repLimbMaskStrict 104 36 (1 <<< 35)) = true := by
  decide +kernel

theorem outerRightFactorVeL1_ok :
    checkAll104SlotsL1 vePackedCols36 = true := by
  decide +kernel

theorem outerGershEvenPrincipal_ok :
    checkGershSlice26 0 uePackedRows36 outerGershEvenWeights104 = true := by
  decide +kernel

theorem outerGershEvenSecondary_ok :
    checkGershSlice26 26 uePackedRows36 outerGershEvenWeights104 = true := by
  decide +kernel

theorem outerGershEvenMidRank_ok :
    checkGershSlice26 52 uePackedRows36 outerGershEvenWeights104 = true := by
  decide +kernel

theorem outerGershEvenTailRank_ok :
    checkGershSlice26 78 uePackedRows36 outerGershEvenWeights104 = true := by
  decide +kernel

end TruthMines.RealGrothendieckConstant
