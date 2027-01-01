module

public import TruthMines.Core.Verification.SphericalBesselChecker

/-!
# Zero-Mathlib Pure-Kernel Dyadic Midpoint Taylor Verifier for `sphericalOmega d`

Pure `Nat` / `Bool` / `List` verifier (importing only `TruthMines.Core.Verification.SphericalBesselChecker`,
with zero Mathlib imports) for fast, low-memory kernel reduction (`decide +kernel`) across modular
band certificates for `d ∈ {3, 4, 8, 24}`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.EuclideanRamseySimplices

open TruthMines.Core.Verification.KernelFixedPoint
open TruthMines.Core.Verification.SphericalBesselChecker

/-- Dyadic grid denominator `2^16 = 65536`. -/
def DYADIC_DEN : Nat := 65536

/-- Squared dyadic grid denominator `2^32 = 4294967296`. -/
def DYADIC_DEN2 : Nat := 4294967296

/-- Exact `u`-scale `B_SER / (2 * 65536²) = 2^103`. -/
def U_SCALE_DYADIC : Nat := 10141204801825835211973625643008

/-- Exact `w`-scale `B_SER / (2 * 65536²)² = 2^70`. -/
def W_SCALE_DYADIC : Nat := 1180591620717411303424

/-- Typeclass-free `Nat.mul` factorial for fast kernel reduction. -/
def factNat : Nat → Nat
  | 0 => 1
  | k + 1 => Nat.mul (Nat.add k 1) (factNat k)

/-- Typeclass-free `all (≥ 1)` check on a `List Nat`. -/
def allGeOne : List Nat → Bool
  | [] => true
  | x :: xs => Nat.ble 1 x && allGeOne xs

/-- Typeclass-free generator for `omEvenDensFrom` avoiding `HMul.hMul` / `HAdd.hAdd` in kernel WHNF. -/
def omEvenDensFast (d : Nat) : Nat → Nat → List Nat
  | _, 0 => []
  | m, n + 1 =>
    let twoM := Nat.mul 2 m
    let fourM := Nat.mul 4 m
    Nat.mul (Nat.mul (Nat.mul (Nat.add twoM 1) (Nat.add twoM 2)) (Nat.add fourM d))
      (Nat.add (Nat.add fourM 2) d) :: omEvenDensFast d (Nat.add m 1) n

/-- Typeclass-free generator for `omOddDensFrom` avoiding `HMul.hMul` / `HAdd.hAdd` in kernel WHNF. -/
def omOddDensFast (d : Nat) : Nat → Nat → List Nat
  | _, 0 => []
  | m, n + 1 =>
    let twoM := Nat.mul 2 m
    let fourM := Nat.mul 4 m
    Nat.mul (Nat.mul (Nat.mul (Nat.add twoM 2) (Nat.add twoM 3)) (Nat.add (Nat.add fourM 2) d))
      (Nat.add (Nat.add fourM 4) d) :: omOddDensFast d (Nat.add m 1) n

theorem omEvenDensFast_eq (d : Nat) : ∀ m n : Nat, omEvenDensFast d m n = omEvenDensFrom d m n
  | _, 0 => rfl
  | m, n + 1 => by
    simp only [omEvenDensFast, omEvenDensFrom, nat_mul_def, nat_add_def,
      omEvenDensFast_eq d (m + 1) n]

theorem omOddDensFast_eq (d : Nat) : ∀ m n : Nat, omOddDensFast d m n = omOddDensFrom d m n
  | _, 0 => rfl
  | m, n + 1 => by
    simp only [omOddDensFast, omOddDensFrom, nat_mul_def, nat_add_def,
      omOddDensFast_eq d (m + 1) n]

/-- One-time pure-`Bool` check certifying `|evalSeriesUW(x₀) - B_EVAL * Ω_{dEval}(x₀)| ≤ 3`
for all dyadic points `x₀ = mid / 65536 ∈ [0, T]` using caller-supplied literal denominator lists. -/
def checkSeriesEnvWith (dEval T N : Nat) (ev od : List Nat) : Bool :=
  let zMax := cdivNat (Nat.mul T T) 2
  let zetaMax := Nat.mul zMax zMax
  let hornerNum :=
    Nat.add (errUbNat zetaMax 0 ev)
      (Nat.add 1
        (cdivNat (Nat.add (rphUbNat zetaMax od) (Nat.mul zMax (errUbNat zetaMax 0 od))) dEval))
  let deg := Nat.mul 4 (Nat.add N 1)
  Nat.ble 2 dEval &&
  allGeOne ev &&
  allGeOne od &&
  Nat.ble hornerNum SER_TO_EVAL &&
  Nat.ble (Nat.mul B_EVAL (powNat T deg)) (factNat deg)

/-- Single dyadic subinterval midpoint Taylor check on `[cur / 65536, (cur + 2 * hk) / 65536]`. -/
def checkSingleOmegaStep (d : Nat) (evD odD evD2 odD2 : List Nat)
    (mMinNum mMinDen cur hk : Nat) : Bool :=
  let mid := Nat.add cur hk
  let mid2 := Nat.mul mid mid
  let u := Nat.mul U_SCALE_DYADIC mid2
  let w := Nat.mul W_SCALE_DYADIC (Nat.mul mid2 mid2)
  let v0 := evalSeriesUW d evD odD u w
  let v2 := evalSeriesUW (Nat.add d 2) evD2 odD2 u w
  let twoDD2 := Nat.mul 2 (Nat.mul d DYADIC_DEN2)
  let baseVal := sMulNat (sSub v0 (sOfNat 3)) twoDD2
  let dropVal :=
    Nat.add (Nat.mul (Nat.mul 2 (Nat.mul mid hk)) (Nat.add v2.mag 3))
      (Nat.mul (Nat.mul hk hk) B_EVAL)
  let lhs := sMulNat (sSub baseVal (sOfNat dropVal)) mMinDen
  let rhs := sNegNat (Nat.mul mMinNum (Nat.mul twoDD2 B_EVAL))
  sLe rhs lhs

/-- Checks a chain of dyadic half-widths `steps` starting from `cur / 65536` up to
`bandEnd / 65536` (within global prefix `[0, maxGrid / 65536]`). -/
def checkOmegaStepsBand (d : Nat) (evD odD evD2 odD2 : List Nat)
    (mMinNum mMinDen maxGrid bandEnd : Nat) : Nat → List Nat → Bool
  | cur, [] => Nat.beq cur bandEnd
  | cur, hk :: rest =>
    let next := Nat.add cur (Nat.mul 2 hk)
    Nat.ble 1 hk &&
    Nat.ble next maxGrid &&
    Nat.ble next bandEnd &&
    checkSingleOmegaStep d evD odD evD2 odD2 mMinNum mMinDen cur hk &&
    checkOmegaStepsBand d evD odD evD2 odD2 mMinNum mMinDen maxGrid bandEnd next rest

/-- Full compact-prefix `[0, T]` checker for low dimensions (`d ∈ {3, 4, 8}`). -/
def checkOmegaMinPrefixFast (d T N mMinNum mMinDen : Nat) (steps : List Nat) : Bool :=
  let evD := omEvenDensFast d 0 N
  let odD := omOddDensFast d 0 N
  let d2 := Nat.add d 2
  let evD2 := omEvenDensFast d2 0 N
  let odD2 := omOddDensFast d2 0 N
  let endGrid := Nat.mul T DYADIC_DEN
  Nat.ble 2 d &&
  Nat.ble 1 mMinDen &&
  checkSeriesEnvWith d T N evD odD &&
  checkSeriesEnvWith d2 T N evD2 odD2 &&
  checkOmegaStepsBand d evD odD evD2 odD2 mMinNum mMinDen endGrid endGrid 0 steps

/-- Precomputed literal denominator tables for `d = 24` and `d = 26` (`N = 52`), avoiding any
runtime list construction during `decide +kernel` band checks. -/
def ev24D : List Nat :=
  [1248, 10080, 32640, 76608, 151200, 267168, 436800, 673920, 993888, 1413600, 1951488, 2627520,
   3463200, 4481568, 5707200, 7166208, 8886240, 10896480, 13227648, 15912000, 18983328, 22476960,
   26429760, 30880128, 35868000, 41434848, 47623680, 54479040, 62047008, 70375200, 79512768,
   89510400, 100420320, 112296288, 125193600, 139169088, 154281120, 170589600, 188155968,
   207043200, 227315808, 249039840, 272282880, 297114048, 323604000, 351824928, 381850560,
   413756160, 447618528, 483516000, 521528448, 561737280]

def od24D : List Nat :=
  [4368, 19200, 51408, 109440, 203280, 344448, 546000, 822528, 1190160, 1666560, 2270928, 3024000,
   3948048, 5066880, 6405840, 7991808, 9853200, 12019968, 14523600, 17397120, 20675088, 24393600,
   28590288, 33304320, 38576400, 44448768, 50965200, 58171008, 66113040, 74839680, 84400848,
   94848000, 106234128, 118613760, 132042960, 146579328, 162282000, 179211648, 197430480,
   217002240, 237992208, 260467200, 284495568, 310147200, 337493520, 366607488, 397563600,
   430437888, 465307920, 502252800, 541353168, 582691200]

def ev26D : List Nat :=
  [1456, 11520, 36720, 85120, 166320, 291456, 473200, 725760, 1064880, 1507840, 2073456, 2782080,
   3655600, 4717440, 5992560, 7507456, 9290160, 11370240, 13778800, 16548480, 19713456, 23309440,
   27373680, 31944960, 37063600, 42771456, 49111920, 56129920, 63871920, 72385920, 81721456,
   91929600, 103062960, 115175680, 128323440, 142563456, 157954480, 174556800, 192432240,
   211644160, 232257456, 254338560, 277955440, 303177600, 330076080, 358723456, 389193840,
   421562880, 455907760, 492307200, 530841456, 571592320]

def od26D : List Nat :=
  [5040, 21760, 57456, 120960, 222640, 374400, 589680, 883456, 1272240, 1774080, 2408560, 3196800,
   4161456, 5326720, 6718320, 8363520, 10291120, 12531456, 15116400, 18079360, 21455280, 25280640,
   29593456, 34433280, 39841200, 45859840, 52533360, 59907456, 68029360, 76947840, 86713200,
   97377280, 108993456, 121616640, 135303280, 150111360, 166100400, 183331456, 201867120,
   221771520, 243110320, 265950720, 290361456, 316412800, 344176560, 373726080, 405136240,
   438483456, 473845680, 511302400, 550934640, 592824960]

/-- Checks a single 24D sub-band `[bandStart / 65536, bandEnd / 65536] ⊆ [0, 60]`
for `-4755 / 10000000 ≤ sphericalOmega 24 x`. -/
def check24DBand (bandStart bandEnd : Nat) (steps : List Nat) : Bool :=
  checkOmegaStepsBand 24 ev24D od24D ev26D od26D 4755 10000000 3932160 bandEnd bandStart steps

end TruthMines.Results.EuclideanRamseySimplices

end
