module

public import TruthMines.Results.BlochAndLandauConstants.CertCore

/-!
# Zero-Mathlib Shared Dual-LP Cauchy Table and Third-Coefficient Certificate

Precomputes the shared `2 ^ 160` Cauchy coefficient table, tail denominator, and
universal `‖a₃‖ ≤ 33 / 10` dual linear-programming certificate once in a zero-Mathlib
module.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.BlochAndLandauConstants

def rhoTargetNumNat : Nat := 44841271
def rhoTargetDenNat : Nat := 100000000
def rhoTargetNum : Int := 44841271
def rhoTargetDen : Int := 100000000

/-- Look for a large Cauchy denominator on the thousandths grid. Nine
bisections suffice for the 500 choices from 500 to 999. Only validity of
the resulting bounds is needed, independently of optimality. -/
def radiusSearch (k : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | d + 1, lo, hi =>
    let m := Nat.div (Nat.add lo hi) 2
    bif Nat.blt (cauchyDen m k) (cauchyDen (m + 1) k) then radiusSearch k d (m + 1) hi
    else radiusSearch k d lo m

def radiusAt (k : Nat) : Nat :=
  bif Nat.blt k 4 then 500 else radiusSearch k 9 500 999

def rcOptList : List Nat := (List.range 221).map radiusAt

def rcFn (k : Nat) : Nat := rcOptList.getD k 500

def certSden : Nat := sigTailDenLo 220

/-- Generate entries at their degree directly. The equality below checks
the result against the exported radius list without an indexed list traversal
in every later certificate reduction. The checker does not trust the extraction
fallback: `certBTable_eq` certifies that the exported radius list yields
`some certBTable`. -/
def certBTable : List Nat := (buildCauchyTableAux 220 radiusAt 221).getD []

theorem certSden_eq : sigTailDenLo 220 = certSden := rfl

theorem certBTable_eq : buildCauchyTableAux 220 rcFn 221 = some certBTable := by
  decide +kernel

/-! ## Exact dyadic row data

Rows use 29 hexadecimal digits each. Read high to low, the field widths
are 3 for the radius numerator, 4 for `tz`, 6 for `tw`, 2 for the binary
exponent and 14 for the mantissa. All ones in an angle field denotes the
stereographic point at infinity. The finite `tw` field has bias `0x800000`.
The weight is a natural number with no rounding. -/

namespace RowSpec

def readRow (word : Nat) : RowSpec :=
  let mantissa := Nat.mod word 0x100000000000000
  let exponent := Nat.mod (Nat.shiftRight word 56) 0x100
  let w := Nat.mod (Nat.shiftRight word 64) 0x1000000
  let z := Nat.mod (Nat.shiftRight word 88) 0x10000
  let rho := Nat.mod (Nat.shiftRight word 104) 0x1000
  let tz := bif Nat.beq z 0xffff then stereoInfTag else Int.ofNat z
  let tw := bif Nat.beq w 0xffffff then stereoInfTag else Int.sub (.ofNat w) 0x800000
  ⟨rho, tz, tw, Nat.shiftLeft mantissa exponent⟩

def readBlock : Nat → Nat → List RowSpec → List RowSpec
  | 0, _, tail => tail
  | k + 1, block, tail =>
    bif Nat.beq block 0 then tail
    else readRow block :: readBlock k (Nat.shiftRight block 116) tail

/-- Each word holds up to eight rows, low end first. The last word can
be shorter. All decoded rows go through the ordinary dual checker. -/
def fromBlocks : List Nat → List RowSpec
  | [] => []
  | w :: ws => readBlock 8 w (fromBlocks ws)

end RowSpec

def rowsThirdCoeffUpper : List RowSpec := RowSpec.fromBlocks [
    0x3b104a3ffffff5d09e0f769e52e0f3b102d1ffffff5b026862b9c494c33b10244ffffff5c015f8a6f5b7e433a60000ffffff5e151f88d4ea18193b102038004005a050de721254add3b101c68004005819ad04b0611c1b3b100b28004005c1929e954a914d33b1018b8000005d006e25e9786e4b,
    0x3b10000ffffff5e09c77748cacf173b102d17ff4cf5c00dc80a6d56e873b102f77ffef3581840491d7b20db36c02887ff1a9650f2a090690d2d739a05fd8001e86108d43747e5e4393b1046a8001785d07777539b5cf413b11af780015a5b05b0b12f584b673b103737ffc005c04c3825dd3ed37,
    0x3b103a07ffec15d01df089affaee93b104007ffda8600146047c15c56b36c02448055fd6511efbfb3d3f8893b108757ffef15909c839ab92e4093a600327ffc726010ddb728da0741355289d8005b5670550b5a5603d893b1289d80069f5b031bc8ac58e2553a6077c7ff9956014cc9225dcba8f,
    0x3a600197ff7f55e1f726f1bc3802d36cffffffffff6410b47f58b5e2d33b103737ffb885c011960c217e9413a6065180042e6009c79a5fbec2313a607107fdf06630118be06cf433f3b1011b80028e5b09deabe42ed6693a60e748000f95e0d664f7f0faa5b3b10b2e8003cc61008afaf784842b,
    0x3b100e67ffebd5d0f7258494f1a093b107107fe7915f01c39ae56c1ffd3b10ff88003105d06593b61fa325d3b1141c8000df5a01f23b78adb2373b10c1c7ff6585c143ba6ab27959d3b1018b8001a85c02ec8376800ac13b100cc7ff6495d0716a6fed952091ad00008000006e1176870720c481,
    0x3b101008000b45d02419f3c8f06af3b104e07ffce05f04d9aa673bbec93b1ffffffffff58193edbfa7190493b101528001a85b0e968d95dab25336c516c800c13641cc7618316ee433b100657fff2960010ca52feca2113b109067fffc75f00dd690790348d3a600988001245e039e3bb07a44b1,
    0x39a05207fff4e640083f0dfa983f33b100e67fff485e01e50b0b5e12753b10d307ffee864002688d02cad173a601008000ac5e1358645fdfa6373b1046a8002525e0408e98b2bc7f73b1141c8001a55c068956c0b697973b103a07fff865d0348e53945696b3b100cc7fead25b0d563dba43cebd,
    0x3b10ff880029a640008545ff676db3b107107fcecf60015b2df3fdfb453b10b2e8004795f0225d76b8bade73a60e748000975e08454d7cbc8ec13a605207fff5a62004dab3d2585293b100b28004f161006f17f4450b1d3b105ae80007a62002e5b5afb15313a604347fffc15e0d25e53fd8b5f9,
    0x3a607107fce735f0dfaecb763cb313a600988000f55e123f4fe6604cb73780565800036650269fba99365cd3b11af78001215e000e765913a7a93b104347fffcb5b1843aecb949b6b38f08757ffe776305eab44861e9953a60a5f8000f85e14560da2eb86433b1011b8002ee5f01f823df41fca3,
    0x36101e480072465136c738fd96bfb36102ac7ff74b6517e3047ee6d13b3a606ac800a5e6014d893012fe09f36c09a880000b620bc6288fefad9f3a606518003f65f13acc00a488d3337809067fff6163096a9b6f8e00bb39a05fd8002125f1bfd7ad329375f39a07f27ffcf9660041a317733735,
    0x32803737ffda6661741a80a2bec3938f004c7ffe5c63040e177b97909d37809a880000d6116d906aab9b40f3a600197ff8366106e022be9ad7b336c0203800aa56413f9a8e05c119d3610203800a9d64101d89739ac68534a031f7ffc5b6516b25885cf6c3139a004c7ffe6b5f1571c9837f2653,
    0x36c02667fdec46608ea3a518cbbdd31101378001b767198a43765eed7d37800657fff45650235f23fcdaaf538305ae8000ea620e057743dd8abb378007e7ffffb62134923af91526530503cf7ffe746908ea74d70a946534a01a88004146901d545dff5a65b36102d17ff9d766083c452e7eb11b,
    0x33303487ffd166b009eaecdf65fd935501c680054d660b7ac6237c165b33e018b80033c660bd081a6f1520535502f77ffb55660c3b9956ee92592a904a37fff62691dc21cd970c90d2b5046a7fff336a04d760bbf0428f333016e8002986a018a78101424172fa011b80016166185d7c8d9cdda9,
    0x333170d8002c066175031320a835331111d08001d06718d724601748df34a206e80045c651bc65fd3a2aa793a607f27ffd0e5f1415b250067da7361363a8007e36513d1ae9dfe0cbb2b500cc8000b36a10b3fb91c367cf2b50c1c8000c06a105f409292754736c022380133467045301eb3db56f,
    0x39a00327ffc7f5e0f430dd9dd41871ad06ac7ffff96e058ebc3126a66336ca2f18018ba660885c8d29931491ad07108000056f0ec6b892e115d92fa0ff880017768053819fcde683933e1af780036f6515c4fb18bd01d5]

theorem thirdCoeffUpper_cert :
    checkThirdCoeffUpperCached 220 certSden certBTable rowsThirdCoeffUpper 33 10 = true := by
  decide +kernel

/-- All high-mid and outer minorant batches consist of triples. Share
the list proof but keep the three large kernel reductions independent. -/
theorem checkMinorantTriple {n d : Nat} {x y z : List RowSpec} {u v w : Int × Int × Int}
    (hx : evalIntegralMinorantCached 220 certSden certBTable n d x = some u)
    (hy : evalIntegralMinorantCached 220 certSden certBTable n d y = some v)
    (hz : evalIntegralMinorantCached 220 certSden certBTable n d z = some w) :
    checkMinorantListCached 220 certSden certBTable n d [x, y, z] [u, v, w] = true := by
  simp [checkMinorantListCached, hx, hy, hz]

end TruthMines.Results.BlochAndLandauConstants
