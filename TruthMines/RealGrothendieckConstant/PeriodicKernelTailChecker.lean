import Mathlib.Data.Int.Notation
import Mathlib.Data.Nat.Sqrt

/-!
# Pure-`Nat` Packed Complex-Ball Kernel Checker for Periodic Tail Certificates

Separates the pure integer/boolean kernel verification (`checkInner165`, `checkOuter512`,
`checkPanels192`, `all_three_tail_certificates_true`) from heavy `MeasureTheory` imports so that
`decide +kernel` runs in minimal memory (`< 900 MB` RSS under `-M 4096`).
-/

set_option autoImplicit false

namespace TruthMines.RealGrothendieckConstant
def tailScale : ℕ := 1073741824

lemma tailScale_pos : 0 < tailScale := by decide


def tailMulHi (a b : ℕ) : ℕ := (1073741823 + a * b) / tailScale

def tailMulLo (a b : ℕ) : ℕ := (a * b) / tailScale

def isqrtHi (n : ℕ) : ℕ := if n = 0 then 0 else Nat.sqrt n + 1

def sqrtSHi (aS : ℕ) : ℕ := isqrtHi (aS * tailScale)


/-- Integer upper bound on `tailScale * Real.exp (-xn / xd)` (`0 < xd`). -/
def expNegHiS (xn xd : ℕ) : ℕ :=
  let yd := 16 * xd
  let y2n := xn * xn
  let y2d := yd * yd
  let pLo :=
    tailScale +
    (tailScale * xn) / yd +
    (tailScale * y2n) / (2 * y2d) +
    (tailScale * xn * y2n) / (6 * yd * y2d) +
    (tailScale * y2n * y2n) / (24 * y2d * y2d)
  let c0 := (tailScale * tailScale + pLo - 1) / pLo
  let c1 := tailMulHi c0 c0
  let c2 := tailMulHi c1 c1
  let c3 := tailMulHi c2 c2
  tailMulHi c3 c3


def csrOff : ℕ := 0x200000000
def csrOff2 : ℕ := 0x40000000000000000
def fourOffS : ℕ := 0x20000000000000000
def threeOff : ℕ := 0x600000000
def mask64 : ℕ := 0xffffffffffffffff

def fastSqrtSHi (aS : ℕ) : ℕ :=
  if aS == 0 then 0
  else
    let n := aS <<< 30
    let x0 : ℕ := 1 <<< 32
    let x1 := (x0 + n / x0) >>> 1
    let x2 := (x1 + n / x1) >>> 1
    let x3 := (x2 + n / x2) >>> 1
    let x4 := (x3 + n / x3) >>> 1
    let x5 := (x4 + n / x4) >>> 1
    let x6 := (x5 + n / x5) >>> 1
    let x7 := (x6 + n / x6) >>> 1
    let x8 := (x7 + n / x7) >>> 1
    x8 + 2

def fastIsqrtLo (n : ℕ) : ℕ :=
  if n == 0 then 0
  else
    let x0 : ℕ := 1 <<< 32
    let x1 := (x0 + n / x0) >>> 1
    let x2 := (x1 + n / x1) >>> 1
    let x3 := (x2 + n / x2) >>> 1
    let x4 := (x3 + n / x3) >>> 1
    let x5 := (x4 + n / x4) >>> 1
    let x6 := (x5 + n / x5) >>> 1
    let x7 := (x6 + n / x6) >>> 1
    let x8 := (x7 + n / x7) >>> 1
    x8 - 2


def packCSR (cOff sOff r : ℕ) : ℕ :=
  cOff + (sOff <<< 64) + (r <<< 128)

def unpackCSR (b : ℕ) : ℤ × ℤ × ℕ :=
  ((((b &&& mask64 : ℕ) : ℤ) - (csrOff : ℤ)),
   ((((b >>> 64) &&& mask64 : ℕ) : ℤ) - (csrOff : ℤ)),
   b >>> 128)

def validCSR (b : ℕ) : Bool :=
  let c := b &&& mask64
  let s := (b >>> 64) &&& mask64
  let r := b >>> 128
  (5 * tailScale ≤ c) && (c ≤ 11 * tailScale) &&
  (5 * tailScale ≤ s) && (s ≤ 11 * tailScale) &&
  (r ≤ tailScale)

def cMulNatCore (c1 s1 r1 c2 s2 r2 : ℕ) : ℕ :=
  let pRePos := c1 * c2 + csrOff2 + csrOff * (s1 + s2) + fourOffS
  let pReNeg := csrOff * (c1 + c2) + s1 * s2 + csrOff2
  let cnOff := ((pRePos - pReNeg) >>> 30) - threeOff
  let pImPos := c1 * s2 + s1 * c2 + 2 * csrOff2 + fourOffS
  let pImNeg := csrOff * (c1 + s2 + s1 + c2)
  let snOff := ((pImPos - pImNeg) >>> 30) - threeOff
  let ac1 := if c1 ≥ csrOff then c1 - csrOff else csrOff - c1
  let as1 := if s1 ≥ csrOff then s1 - csrOff else csrOff - s1
  let ac2 := if c2 ≥ csrOff then c2 - csrOff else csrOff - c2
  let as2 := if s2 ≥ csrOff then s2 - csrOff else csrOff - s2
  let err := r1 * (ac2 + as2 + 2 * r2) + r2 * (ac1 + as1)
  let rn := ((0x3fffffff + err) >>> 30) + 1
  packCSR cnOff snOff rn

def cMulNat (b1 b2 : ℕ) : ℕ :=
  let c1 := b1 &&& mask64
  let s1 := (b1 >>> 64) &&& mask64
  let r1 := b1 >>> 128
  let c2 := b2 &&& mask64
  let s2 := (b2 >>> 64) &&& mask64
  let r2 := b2 >>> 128
  if c1 + s1 + r1 + c2 + s2 + r2 == 0 then 0
  else cMulNatCore c1 s1 r1 c2 s2 r2

def sqIterNatValid : ℕ → ℕ → (Bool × ℕ)
  | 0, b => (validCSR b, b)
  | k + 1, b =>
      if !(validCSR b) then (false, 0)
      else
        let next := cMulNat b b
        if next == 0 then sqIterNatValid k 0 else sqIterNatValid k next

def trigNat12K (k num den : ℕ) : ℕ :=
  let d12 := 4096 * den
  let u2n := num * num
  let u2d := d12 * d12
  let c0Off := csrOff + tailScale - (tailScale * u2n) / (2 * u2d)
  let s0Off := csrOff + (tailScale * num) / d12 - (tailScale * num * u2n) / (6 * d12 * u2d)
  (sqIterNatValid k (packCSR c0Off s0Off 2)).2

def trigNat12ValidK (k num den : ℕ) : Bool :=
  let d12 := 4096 * den
  let u2n := num * num
  let u2d := d12 * d12
  let c0Off := csrOff + tailScale - (tailScale * u2n) / (2 * u2d)
  let s0Off := csrOff + (tailScale * num) / d12 - (tailScale * num * u2n) / (6 * d12 * u2d)
  (sqIterNatValid k (packCSR c0Off s0Off 2)).1

def trigNat12 (num den : ℕ) : ℕ := trigNat12K 12 num den

def trigNat12Valid (num den : ℕ) : Bool := trigNat12ValidK 12 num den

def withPhaseNat {α : Type} (m b : ℕ) (f : ℕ → ℕ → ℕ → α) : α :=
  let cOff := b &&& mask64
  let sOff := (b >>> 64) &&& mask64
  let r := b >>> 128
  let cSign := if cOff ≥ csrOff then 1 else 0
  let cMag := if cOff ≥ csrOff then cOff - csrOff else csrOff - cOff
  let sSign := if sOff ≥ csrOff then 1 else 0
  let sMag := if sOff ≥ csrOff then sOff - csrOff else csrOff - sOff
  let rem := m % 4
  if rem == 0 then f sSign sMag r
  else if rem == 1 then f cSign cMag r
  else if rem == 2 then f (1 - sSign) sMag r
  else f (1 - cSign) cMag r

def inAmpSign (m i : ℕ) : ℕ :=
  match m, i with
  | 1, 0 => 1
  | 1, 1 => 0
  | 1, 2 => 1
  | 1, 3 => 0
  | 1, 4 => 0
  | 1, 5 => 1
  | 1, 6 => 0
  | 1, 7 => 1
  | 1, 8 => 0
  | 1, 9 => 1
  | 2, 0 => 1
  | 2, 1 => 0
  | 2, 2 => 1
  | 2, 3 => 0
  | 2, 4 => 0
  | 2, 5 => 1
  | 2, 6 => 0
  | 2, 7 => 1
  | 2, 8 => 0
  | 2, 9 => 1
  | 3, 0 => 1
  | 3, 1 => 0
  | 3, 2 => 1
  | 3, 3 => 0
  | 3, 4 => 0
  | 3, 5 => 1
  | 3, 6 => 0
  | 3, 7 => 1
  | 3, 8 => 0
  | 3, 9 => 1
  | 4, 0 => 1
  | 4, 1 => 0
  | 4, 2 => 1
  | 4, 3 => 0
  | 4, 4 => 0
  | 4, 5 => 1
  | 4, 6 => 0
  | 4, 7 => 1
  | 4, 8 => 0
  | 4, 9 => 1
  | _, _ => 1

def inAmpMag (m i : ℕ) : ℕ :=
  match m, i with
  | 1, 0 => 1106901528
  | 1, 1 => 221380306
  | 1, 2 => 44276061
  | 1, 3 => 4517966
  | 1, 4 => 1477941481
  | 1, 5 => 677815928
  | 1, 6 => 364531835
  | 1, 7 => 182041248
  | 1, 8 => 76508793
  | 1, 9 => 20645597
  | 2, 0 => 138362691
  | 2, 1 => 83017615
  | 2, 2 => 27672538
  | 2, 3 => 3953220
  | 2, 4 => 1108456111
  | 2, 5 => 1016723892
  | 2, 6 => 820196627
  | 2, 7 => 546123745
  | 2, 8 => 286907971
  | 2, 9 => 92905188
  | 3, 0 => 17295336
  | 3, 1 => 31131606
  | 3, 2 => 17295336
  | 3, 3 => 3459068
  | 3, 4 => 831342083
  | 3, 5 => 1525085839
  | 3, 6 => 1845442411
  | 3, 7 => 1638371237
  | 3, 8 => 1075904889
  | 3, 9 => 418073348
  | 4, 0 => 2161917
  | 4, 1 => 11674353
  | 4, 2 => 10809585
  | 4, 3 => 3026684
  | 4, 4 => 623506563
  | 4, 5 => 2287628758
  | 4, 6 => 4152245424
  | 4, 7 => 4915113711
  | 4, 8 => 4034643332
  | 4, 9 => 1881330069
  | _, _ => 0

def outAmpSign (m i : ℕ) : ℕ :=
  match m, i with
  | 0, 0 => 1
  | 0, 1 => 0
  | 0, 2 => 1
  | 0, 3 => 0
  | 0, 4 => 0
  | 0, 5 => 1
  | 0, 6 => 0
  | 0, 7 => 1
  | 1, 0 => 1
  | 1, 1 => 0
  | 1, 2 => 1
  | 1, 3 => 0
  | 1, 4 => 0
  | 1, 5 => 1
  | 1, 6 => 0
  | 1, 7 => 1
  | 2, 0 => 1
  | 2, 1 => 0
  | 2, 2 => 1
  | 2, 3 => 0
  | 2, 4 => 0
  | 2, 5 => 1
  | 2, 6 => 0
  | 2, 7 => 1
  | 3, 0 => 1
  | 3, 1 => 0
  | 3, 2 => 1
  | 3, 3 => 0
  | 3, 4 => 0
  | 3, 5 => 1
  | 3, 6 => 0
  | 3, 7 => 1
  | 4, 0 => 1
  | 4, 1 => 0
  | 4, 2 => 1
  | 4, 3 => 0
  | 4, 4 => 0
  | 4, 5 => 1
  | 4, 6 => 0
  | 4, 7 => 1
  | _, _ => 1

def outAmpMag (m i : ℕ) : ℕ :=
  match m, i with
  | 0, 0 => 5138022400
  | 0, 1 => 342534827
  | 0, 2 => 41104179
  | 0, 3 => 2995932
  | 0, 4 => 146815896
  | 0, 5 => 90302129
  | 0, 6 => 45890140
  | 0, 7 => 16388452
  | 1, 0 => 1284505600
  | 1, 1 => 256901120
  | 1, 2 => 51380224
  | 1, 3 => 5242880
  | 1, 4 => 293631792
  | 1, 5 => 361208517
  | 1, 6 => 275340837
  | 1, 7 => 131107617
  | 2, 0 => 321126400
  | 2, 1 => 192675840
  | 2, 2 => 64225280
  | 2, 3 => 9175040
  | 2, 4 => 587263584
  | 2, 5 => 1444834069
  | 2, 6 => 1652045022
  | 2, 7 => 1048860943
  | 3, 0 => 80281600
  | 3, 1 => 144506880
  | 3, 2 => 80281600
  | 3, 3 => 16056320
  | 3, 4 => 1174527167
  | 3, 5 => 5779336279
  | 3, 6 => 9912270129
  | 3, 7 => 8390887544
  | 4, 0 => 20070400
  | 4, 1 => 108380160
  | 4, 2 => 100352000
  | 4, 3 => 28098560
  | 4, 4 => 2349054334
  | 4, 5 => 23117345117
  | 4, 6 => 59473620770
  | 4, 7 => 67127100357
  | _, _ => 0

def pengAmpSign : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | 2 => 0
  | 3 => 1
  | 4 => 0
  | 5 => 1
  | 6 => 0
  | 7 => 1
  | 8 => 1
  | 9 => 0
  | 10 => 0
  | 11 => 1
  | 12 => 1
  | 13 => 0
  | 14 => 0
  | 15 => 1
  | 16 => 1
  | 17 => 0
  | 18 => 0
  | 19 => 0
  | 20 => 1
  | 21 => 1
  | 22 => 1
  | 23 => 0
  | 24 => 0
  | 25 => 0
  | 26 => 1
  | 27 => 1
  | 28 => 1
  | 29 => 0
  | 30 => 0
  | 31 => 0
  | 32 => 0
  | 33 => 1
  | 34 => 1
  | 35 => 1
  | 36 => 0
  | 37 => 0
  | 38 => 0
  | 39 => 0
  | 40 => 1
  | _ => 1

def pengAmpMag : ℕ → ℕ
  | 0 => 972367056
  | 1 => 101263196
  | 2 => 71
  | 3 => 8
  | 4 => 2
  | 5 => 35446
  | 6 => 41257
  | 7 => 2138
  | 8 => 5058
  | 9 => 6533
  | 10 => 1692
  | 11 => 3653
  | 12 => 837
  | 13 => 2339
  | 14 => 1068
  | 15 => 1367
  | 16 => 1409
  | 17 => 284
  | 18 => 1243
  | 19 => 607
  | 20 => 526
  | 21 => 877
  | 22 => 299
  | 23 => 437
  | 24 => 620
  | 25 => 204
  | 26 => 330
  | 27 => 515
  | 28 => 263
  | 29 => 155
  | 30 => 396
  | 31 => 311
  | 32 => 8
  | 33 => 275
  | 34 => 351
  | 35 => 196
  | 36 => 63
  | 37 => 255
  | 38 => 276
  | 39 => 132
  | 40 => 75
  | _ => 0

def accumSineNat (m : ℕ) (aSignFn aMagFn : ℕ → ℕ) : List ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ × ℕ)
  | [], _, posS, negS, errS =>
      let absVal := if posS ≥ negS then posS - negS else negS - posS
      (absVal, errS)
  | b :: bs, idx, posS, negS, errS =>
      withPhaseNat m b fun pSign pMag r =>
        let aSign := aSignFn idx
        let aMag := aMagFn idx
        let prod := aMag * pMag
        let nPos := if aSign == pSign then posS + prod else posS
        let nNeg := if aSign == pSign then negS else negS + prod
        let nErr := errS + aMag * r + pMag + r
        if nPos + nNeg + nErr == 0 then accumSineNat m aSignFn aMagFn bs (idx + 1) 0 0 0
        else accumSineNat m aSignFn aMagFn bs (idx + 1) nPos nNeg nErr

def evalAbsErrNat (m : ℕ) (aSignFn aMagFn : ℕ → ℕ) (zbs : List ℕ) : ℕ × ℕ :=
  accumSineNat m aSignFn aMagFn zbs 0 0 0 0

def evalUbNat (m mvtHi : ℕ) (aSignFn aMagFn : ℕ → ℕ) (zbs : List ℕ) : ℕ :=
  let res := evalAbsErrNat m aSignFn aMagFn zbs
  (((0x3fffffff + (res.1 + res.2)) >>> 30) + 1) + mvtHi

def innerDerivBoundS : ℕ → ℕ
  | 0 => 12197707121
  | 1 => 4176640947
  | 2 => 4124457095
  | 3 => 7403557251
  | 4 => 17922254282
  | 5 => 51597052740
  | _ => 0

def outerDerivBoundS : ℕ → ℕ
  | 0 => 5841155523
  | 1 => 2135031465
  | 2 => 5320207129
  | 3 => 25578151598
  | 4 => 152324129004
  | 5 => 991287041852
  | _ => 0

def innerWaveMomCapS : ℕ → ℕ
  | 0 => 56018596
  | 1 => 68197537
  | 2 => 433531760
  | 3 => 3876386738
  | 4 => 140312487
  | 5 => 128961832
  | 6 => 375834412
  | 7 => 1912040975
  | 8 => 77726404
  | 9 => 307083438
  | 10 => 172098157
  | _ => 0

def innerWaveSqrtMomCapS : ℕ → ℕ
  | 0 => 245253971
  | 1 => 270604044
  | 2 => 682276472
  | 3 => 2040156507
  | 4 => 388148666
  | 5 => 372117876
  | 6 => 635255168
  | 7 => 1432842758
  | 8 => 288891142
  | 9 => 574219760
  | 10 => 429870900
  | _ => 0

def invSqrtTwoPiHiS : ℕ := 428361014
def twoDivPiHiS : ℕ := 683565279
def piDivTwoHiS : ℕ := 1686629719

def invSqrt1mr2HiS : ℕ → ℕ
  | 164 => 1875978793
  | 174 => 2177746837
  | _ => 0

def outerPsiCapS : ℕ → ℕ → ℕ → ℕ
  | 164, 0, 0 => 1073741824
  | 164, 0, 1 => 1346565937
  | 164, 0, 2 => 6751129751
  | 164, 0, 3 => 58820830797
  | 164, 0, 4 => 691591949113
  | 164, 1, 0 => 1132410700
  | 164, 1, 1 => 2364450443
  | 164, 1, 2 => 16349319585
  | 164, 1, 3 => 173068482126
  | 164, 2, 0 => 1791987588
  | 164, 2, 1 => 6658597596
  | 164, 2, 2 => 57487763509
  | 164, 3, 0 => 5293600061
  | 164, 3, 1 => 24825933666
  | 164, 4, 0 => 19746167048
  | 174, 0, 0 => 1073741824
  | 174, 0, 1 => 1469721587
  | 174, 0, 2 => 8080849472
  | 174, 0, 3 => 77706401775
  | 174, 0, 4 => 998336305983
  | 174, 1, 0 => 1220095141
  | 174, 1, 1 => 2986225416
  | 174, 1, 2 => 23581986945
  | 174, 1, 3 => 277974863205
  | 174, 2, 0 => 2308456800
  | 174, 2, 1 => 9988071873
  | 174, 2, 2 => 98845007099
  | 174, 3, 0 => 7957948533
  | 174, 3, 1 => 43777668328
  | 174, 4, 0 => 34940960168
  | _, _, _ => 0

def innerFdb4CapS : ℕ → ℕ
  | 164 => 15190738999525900
  | 174 => 31071766469219328
  | _ => 0

def innerMomTermS (idx u1 u2 u3 u4 : ℕ) : ℕ :=
  let u1_2 := tailMulHi u1 u1
  let u1_4 := tailMulHi u1_2 u1_2
  let u1_6 := tailMulHi u1_4 u1_2
  let u1_8 := tailMulHi u1_4 u1_4
  let u2_2 := tailMulHi u2 u2
  let u2_4 := tailMulHi u2_2 u2_2
  let u3_2 := tailMulHi u3 u3
  let u4_2 := tailMulHi u4 u4
  match idx with
  | 0 => u1_2 | 1 => u1_4 | 2 => u1_6 | 3 => u1_8
  | 4 => u2_2 | 5 => u2_4 | 6 => u3_2 | 7 => u4_2
  | 8 => tailMulHi u1_2 u2_2
  | 9 => tailMulHi u1_4 u2_2
  | 10 => tailMulHi u1_2 u3_2
  | _ => 0

def addList11 : List ℕ → List ℕ → List ℕ
  | a :: as_, b :: bs =>
      let s := a + b
      if s == 0 then 0 :: addList11 as_ bs else s :: addList11 as_ bs
  | _, _ => []

def runInner165 : ℕ → ℕ → ℕ → List ℕ → (Bool × List ℕ)
  | 0, _, _, acc => (true, acc)
  | rem + 1, zCur, zStep, acc =>
      let b := 165 - (rem + 1)
      let okInit := if b % 8 == 0 then trigNat12Valid (2 * b + 1) 480 else true
      let z1 := if b % 8 == 0 then trigNat12 (2 * b + 1) 480 else zCur
      if !okInit || !(validCSR z1) then (false, []) else
      let z2 := cMulNat z1 z1; if !(validCSR z2) then (false, []) else
      let z3 := cMulNat z2 z1; if !(validCSR z3) then (false, []) else
      let z5 := cMulNat z3 z2; if !(validCSR z5) then (false, []) else
      let z6 := cMulNat z3 z3; if !(validCSR z6) then (false, []) else
      let z7 := cMulNat z5 z2; if !(validCSR z7) then (false, []) else
      let z12 := cMulNat z6 z6; if !(validCSR z12) then (false, []) else
      let z18 := cMulNat z12 z6; if !(validCSR z18) then (false, []) else
      let z24 := cMulNat z12 z12; if !(validCSR z24) then (false, []) else
      let z30 := cMulNat z24 z6; if !(validCSR z30) then (false, []) else
      let z36 := cMulNat z18 z18; if !(validCSR z36) then (false, []) else
      let zbs := [z1, z3, z5, z7, z6, z12, z18, z24, z30, z36]
      let u1 := evalUbNat 1 ((innerDerivBoundS 2 + 59) / 60) (inAmpSign 1) (inAmpMag 1) zbs
      let u2 := evalUbNat 2 ((innerDerivBoundS 3 + 59) / 60) (inAmpSign 2) (inAmpMag 2) zbs
      let u3 := evalUbNat 3 ((innerDerivBoundS 4 + 59) / 60) (inAmpSign 3) (inAmpMag 3) zbs
      let u4 := evalUbNat 4 ((innerDerivBoundS 5 + 59) / 60) (inAmpSign 4) (inAmpMag 4) zbs
      let ehi := expNegHiS (b * b) 1800
      let wt := (tailMulHi invSqrtTwoPiHiS ehi + 14) / 15
      let row := (List.range 11).map fun idx => tailMulHi wt (innerMomTermS idx u1 u2 u3 u4)
      let zNext := cMulNat z1 zStep
      if !(validCSR zNext) then (false, [])
      else runInner165 rem zNext zStep (addList11 acc row)

def checkInner165 : Bool :=
  if !(trigNat12Valid 2 480) then false else
  let zStep := trigNat12 2 480
  if !(validCSR zStep) then false else
  let res := runInner165 165 zStep zStep (List.replicate 11 0)
  if !res.1 then false else
  let top (idx : ℕ) :=
    innerMomTermS idx (innerDerivBoundS 1) (innerDerivBoundS 2)
      (innerDerivBoundS 3) (innerDerivBoundS 4)
  (List.range 11).all fun idx =>
    res.2.getD idx 0 + tailMulHi 580 (top idx) ≤ innerWaveMomCapS idx &&
    innerWaveMomCapS idx * tailScale ≤ innerWaveSqrtMomCapS idx * innerWaveSqrtMomCapS idx &&
    0 < innerWaveSqrtMomCapS idx

def checkOneRadiusAtBox (rn lLo lHi u1 u2 u3 u4 : ℕ) : Bool :=
  let inv1mr2 := (40000 * tailScale + (40000 - rn * rn) - 1) / (40000 - rn * rn)
  let p1 := tailMulHi twoDivPiHiS (invSqrt1mr2HiS rn)
  let p2 := tailMulHi p1 inv1mr2
  let p3 := tailMulHi p2 inv1mr2
  let p4 := tailMulHi p3 inv1mr2
  let q2_0 := (rn * tailScale + 199) / 200
  let q2_1 := ((200 - rn) * tailScale + 199) / 200
  let q3_0 := ((2 * rn * rn + 40000) * tailScale + 39999) / 40000
  let q3_1 := ((2 * (200 - rn) * (2 * rn - 200)) * tailScale + 39999) / 40000
  let q3_2 := (((200 - rn) * (200 - rn)) * tailScale + 39999) / 40000
  let d3 := 8000000
  let q4_0 := ((3 * rn * (2 * rn * rn + 120000)) * tailScale + d3 - 1) / d3
  let q4_1 := ((9 * (200 - rn) * (2 * rn * rn + 40000 - 400 * rn)) * tailScale + d3 - 1) / d3
  let q4_2 := ((3 * ((200 - rn) * (200 - rn)) * (3 * rn - 400)) * tailScale + d3 - 1) / d3
  let q4_3 := (((200 - rn) * (200 - rn) * (200 - rn)) * tailScale + d3 - 1) / d3
  let ehi := expNegHiS (tailMulLo lLo lLo * 200) (tailScale * (200 + rn))
  let xHi := (tailMulHi lHi lHi * 200 + (200 + rn) - 1) / (200 + rn)
  let x2Hi := tailMulHi xHi xHi
  let x3Hi := tailMulHi x2Hi xHi
  let ew1 := tailMulHi p1 ehi
  let ew2 := tailMulHi (tailMulHi p2 ehi) (q2_0 + tailMulHi q2_1 xHi)
  let ew3 := tailMulHi (tailMulHi p3 ehi)
    (q3_0 + tailMulHi q3_1 xHi + tailMulHi q3_2 x2Hi)
  let ew4 := tailMulHi (tailMulHi p4 ehi)
    (q4_0 + tailMulHi q4_1 xHi + tailMulHi q4_2 x2Hi + tailMulHi q4_3 x3Hi)
  let s1 := fastSqrtSHi ew1
  let s2 := fastSqrtSHi ew2
  let s3 := fastSqrtSHi ew3
  let s4 := fastSqrtSHi ew4
  let u1_2 := tailMulHi u1 u1
  let u1_3 := tailMulHi u1_2 u1
  let u1_4 := tailMulHi u1_2 u1_2
  ew1 * tailScale ≤ s1 * s1 &&
  ew2 * tailScale ≤ s2 * s2 &&
  ew3 * tailScale ≤ s3 * s3 &&
  ew4 * tailScale ≤ s4 * s4 &&
  s1 ≤ outerPsiCapS rn 1 0 &&
  s2 ≤ outerPsiCapS rn 2 0 &&
  s3 ≤ outerPsiCapS rn 3 0 &&
  s4 ≤ outerPsiCapS rn 4 0 &&
  tailMulHi s1 u1 ≤ outerPsiCapS rn 0 1 &&
  tailMulHi s2 u1 ≤ outerPsiCapS rn 1 1 &&
  tailMulHi s3 u1 ≤ outerPsiCapS rn 2 1 &&
  tailMulHi s4 u1 ≤ outerPsiCapS rn 3 1 &&
  tailMulHi s2 u1_2 + tailMulHi s1 u2 ≤ outerPsiCapS rn 0 2 &&
  tailMulHi s3 u1_2 + tailMulHi s2 u2 ≤ outerPsiCapS rn 1 2 &&
  tailMulHi s4 u1_2 + tailMulHi s3 u2 ≤ outerPsiCapS rn 2 2 &&
  tailMulHi s3 u1_3 + 3 * tailMulHi s2 (tailMulHi u1 u2) + tailMulHi s1 u3 ≤
    outerPsiCapS rn 0 3 &&
  tailMulHi s4 u1_3 + 3 * tailMulHi s3 (tailMulHi u1 u2) + tailMulHi s2 u3 ≤
    outerPsiCapS rn 1 3 &&
  tailMulHi s4 u1_4 + 6 * tailMulHi s3 (tailMulHi u1_2 u2) +
    tailMulHi s2 (3 * tailMulHi u2 u2 + 4 * tailMulHi u1 u3) +
    tailMulHi s1 u4 ≤ outerPsiCapS rn 0 4

def runOuter512 : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | rem + 1, zCur, zStep =>
      let b := 512 - (rem + 1)
      let okInit := if b % 16 == 0 then trigNat12Valid ((2 * b + 1) * 1257) 409600 else true
      let z1 := if b % 16 == 0 then trigNat12 ((2 * b + 1) * 1257) 409600 else zCur
      if !okInit || !(validCSR z1) then false else
      let z2 := cMulNat z1 z1; if !(validCSR z2) then false else
      let z3 := cMulNat z2 z1; if !(validCSR z3) then false else
      let z5 := cMulNat z3 z2; if !(validCSR z5) then false else
      let z7 := cMulNat z5 z2; if !(validCSR z7) then false else
      let z8 := cMulNat z7 z1; if !(validCSR z8) then false else
      let z16 := cMulNat z8 z8; if !(validCSR z16) then false else
      let z24 := cMulNat z16 z8; if !(validCSR z24) then false else
      let z32 := cMulNat z16 z16; if !(validCSR z32) then false else
      let zbs := [z1, z3, z5, z7, z8, z16, z24, z32]
      let res0 := evalAbsErrNat 0 (outAmpSign 0) (outAmpMag 0) zbs
      let rad0 := ((0x3fffffff + res0.2) >>> 30) + 1 +
        (102399 + outerDerivBoundS 1 * 1257) / 102400
      let lLo := (res0.1 >>> 30) - rad0
      let lHi := ((0x3fffffff + res0.1) >>> 30) + rad0
      let u1 := evalUbNat 1 ((102399 + outerDerivBoundS 2 * 1257) / 102400)
        (outAmpSign 1) (outAmpMag 1) zbs
      let u2 := evalUbNat 2 ((102399 + outerDerivBoundS 3 * 1257) / 102400)
        (outAmpSign 2) (outAmpMag 2) zbs
      let u3 := evalUbNat 3 ((102399 + outerDerivBoundS 4 * 1257) / 102400)
        (outAmpSign 3) (outAmpMag 3) zbs
      let u4 := evalUbNat 4 ((102399 + outerDerivBoundS 5 * 1257) / 102400)
        (outAmpSign 4) (outAmpMag 4) zbs
      let zNext := cMulNat z1 zStep
      if !(validCSR zNext) then false else
      if checkOneRadiusAtBox 164 lLo lHi u1 u2 u3 u4 &&
         checkOneRadiusAtBox 174 lLo lHi u1 u2 u3 u4 then
        runOuter512 rem zNext zStep
      else false

def checkOuter512 : Bool :=
  if !(trigNat12Valid 2514 409600) then false else
  let zStep := trigNat12 2514 409600
  if !(validCSR zStep) then false else
  runOuter512 512 zStep zStep

def evalPengPolyLoop (bases : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → (Bool × ℕ × ℕ × ℕ × ℕ × ℕ)
  | 0, _, _, rp, rn, ip, in_, err => (true, rp, rn, ip, in_, err)
  | rem + 1, zcIn, z2, rp, rn, ip, in_, err =>
      let d := 41 - (rem + 1)
      let zcB := if d % 8 == 0 then bases (d / 8) else zcIn
      if !(validCSR zcB) then (false, 0, 0, 0, 0, 0) else
      let cOff := zcB &&& mask64
      let sOff := (zcB >>> 64) &&& mask64
      let zr := zcB >>> 128
      let zcSign := if cOff ≥ csrOff then 1 else 0
      let zcMag := if cOff ≥ csrOff then cOff - csrOff else csrOff - cOff
      let zsSign := if sOff ≥ csrOff then 1 else 0
      let zsMag := if sOff ≥ csrOff then sOff - csrOff else csrOff - sOff
      let pSign := pengAmpSign d
      let pMag := pengAmpMag d
      let pr := pMag * zcMag
      let pi := pMag * zsMag
      let nrp := if pSign == zcSign then rp + pr else rp
      let nrn := if pSign == zcSign then rn else rn + pr
      let nip := if pSign == zsSign then ip + pi else ip
      let nin := if pSign == zsSign then in_ else in_ + pi
      let nerr := err + pMag * zr + zcMag + zsMag + 2 * zr
      let zNext := if rem == 0 || (d + 1) % 8 == 0 then zcB else cMulNat zcB z2
      if nrp + nrn + nip + nin + nerr + zNext == 0 then
        evalPengPolyLoop bases rem 0 z2 0 0 0 0 0
      else
        evalPengPolyLoop bases rem zNext z2 nrp nrn nip nin nerr

def evalPengPolyK (pLen : ℕ) (bases : ℕ → ℕ) (z1 z2 : ℕ) :
    Bool × ℕ × ℕ × ℕ × ℕ × ℕ :=
  evalPengPolyLoop bases pLen z1 z2 0 0 0 0 0

def evalPengPoly41 (bases : ℕ → ℕ) (z1 z2 : ℕ) :
    Bool × ℕ × ℕ × ℕ × ℕ × ℕ :=
  evalPengPolyK 41 bases z1 z2

def eulerA1S : ℕ := 1278182268
def eulerA2S : ℕ := 1932305787
def eulerA3S : ℕ := 5563378513
def eulerA4S : ℕ := 104676083945

def fdb4Nat (m10 m01 m20 m11 m02 m30 m21 m12 m03 m40 m31 m22 m13 m04 : ℕ) : ℕ :=
  let c20 := 4 * tailMulHi eulerA1S eulerA3S + 3 * tailMulHi eulerA2S eulerA2S
  let c11 := 4 * eulerA3S + 6 * eulerA2S + 4 * eulerA1S
  let a1_2 := tailMulHi eulerA1S eulerA1S
  let a1_3 := tailMulHi a1_2 eulerA1S
  let a1_4 := tailMulHi a1_2 a1_2
  let c30 := 6 * tailMulHi a1_2 eulerA2S
  let c21 := 12 * tailMulHi eulerA1S eulerA2S + 6 * a1_2
  let c12 := 6 * eulerA2S + 12 * eulerA1S
  tailMulHi eulerA4S m10 + m01 +
  tailMulHi c20 m20 + tailMulHi c11 m11 + 7 * m02 +
  tailMulHi c30 m30 + tailMulHi c21 m21 + tailMulHi c12 m12 + 6 * m03 +
  tailMulHi a1_4 m40 + 4 * tailMulHi a1_3 m31 + 6 * tailMulHi a1_2 m22 +
  4 * tailMulHi eulerA1S m13 + m04

def g1dOuterNat (k wc wsAbs wr : ℕ) : (Bool × ℕ) :=
  if wc ≤ wr + 100000 then (false, 0) else
  let reLo := wc - wr
  let ayLo := if wsAbs ≥ wr then wsAbs - wr else 0
  let n2Lo := reLo * reLo + ayLo * ayLo
  let normLo := fastIsqrtLo n2Lo
  if normLo ≤ 100000 || !(normLo * normLo ≤ n2Lo) then (false, 0) else
  let n2HiS := (0x3fffffff + ((wc + wr) * (wc + wr) + (wsAbs + wr) * (wsAbs + wr))) >>> 30
  let normHi := fastSqrtSHi n2HiS
  if !(n2HiS * tailScale ≤ normHi * normHi) then (false, 0) else
  let ratioHi := (normHi * tailScale + reLo - 1) / reLo
  let sqRatio := fastSqrtSHi ratioHi
  if !(ratioHi * tailScale ≤ sqRatio * sqRatio) then (false, 0) else
  let invSum := (0x1000000000000000 + normLo - 1) / normLo +
    (0x1000000000000000 + reLo - 1) / reLo
  let pw :=
    match k with
    | 0 => tailScale
    | 1 => invSum
    | 2 => tailMulHi invSum invSum
    | 3 => tailMulHi (tailMulHi invSum invSum) invSum
    | _ => tailMulHi (tailMulHi invSum invSum) (tailMulHi invSum invSum)
  let odf := match k with | 0 => 1 | 1 => 1 | 2 => 3 | 3 => 15 | _ => 105
  (true, ((odf * tailMulHi sqRatio pw) + ((1 <<< k) - 1)) >>> k)

def panelBuildBases (z1 : ℕ) : Bool × ℕ × (ℕ → ℕ) :=
  let z2 := cMulNat z1 z1; if !(validCSR z2) then (false, 0, fun _ => 0) else
  let z4 := cMulNat z2 z2; if !(validCSR z4) then (false, 0, fun _ => 0) else
  let z8 := cMulNat z4 z4; if !(validCSR z8) then (false, 0, fun _ => 0) else
  let z16 := cMulNat z8 z8; if !(validCSR z16) then (false, 0, fun _ => 0) else
  let z17 := cMulNat z16 z1; if !(validCSR z17) then (false, 0, fun _ => 0) else
  let z33 := cMulNat z16 z17; if !(validCSR z33) then (false, 0, fun _ => 0) else
  let z49 := cMulNat z16 z33; if !(validCSR z49) then (false, 0, fun _ => 0) else
  let z65 := cMulNat z16 z49; if !(validCSR z65) then (false, 0, fun _ => 0) else
  let z81 := cMulNat z16 z65; if !(validCSR z81) then (false, 0, fun _ => 0) else
  let bases : ℕ → ℕ := fun q =>
    match q with | 0 => z1 | 1 => z17 | 2 => z33 | 3 => z49 | 4 => z65 | _ => z81
  (true, z2, bases)

def panelInnerBp (idx acMag asMag radA : ℕ) : Bool × ℕ :=
  let rnTarget := if idx < 15 then 164 else 174
  let na2S := (0x3fffffff + ((acMag + radA) * (acMag + radA) + (asMag + radA) * (asMag + radA))) >>> 30
  let normAHi := fastSqrtSHi na2S
  if !(na2S * tailScale ≤ normAHi * normAHi) || !(normAHi * 200 ≤ rnTarget * tailScale) then
    (false, 0)
  else
    (true, innerFdb4CapS rnTarget)

def panelOuterBp (acSign acMag asMag radA c1Off s1Off radB : ℕ) : Bool × ℕ :=
  if acMag ≥ tailScale then (false, 0) else
  let wcAp := if acSign == 1 then tailScale + acMag else tailScale - acMag
  let wcAm := if acSign == 1 then tailScale - acMag else tailScale + acMag
  let wcBp := (tailScale + csrOff) - c1Off
  let wcBm := (tailScale + c1Off) - csrOff
  let bsMag := if s1Off ≥ csrOff then s1Off - csrOff else csrOff - s1Off
  let (ok0, gp0) := g1dOuterNat 0 wcAp asMag radA
  let (ok1, gp1) := g1dOuterNat 1 wcAp asMag radA
  let (ok2, gp2) := g1dOuterNat 2 wcAp asMag radA
  let (ok3, gp3) := g1dOuterNat 3 wcAp asMag radA
  let (ok4, gp4) := g1dOuterNat 4 wcAp asMag radA
  let (ok5, gm0) := g1dOuterNat 0 wcAm asMag radA
  let (ok6, gm1) := g1dOuterNat 1 wcAm asMag radA
  let (ok7, gm2) := g1dOuterNat 2 wcAm asMag radA
  let (ok8, gm3) := g1dOuterNat 3 wcAm asMag radA
  let (ok9, gm4) := g1dOuterNat 4 wcAm asMag radA
  let (ok10, hp0) := g1dOuterNat 0 wcBp bsMag radB
  let (ok11, hp1) := g1dOuterNat 1 wcBp bsMag radB
  let (ok12, hp2) := g1dOuterNat 2 wcBp bsMag radB
  let (ok13, hp3) := g1dOuterNat 3 wcBp bsMag radB
  let (ok14, hp4) := g1dOuterNat 4 wcBp bsMag radB
  let (ok15, hm0) := g1dOuterNat 0 wcBm bsMag radB
  let (ok16, hm1) := g1dOuterNat 1 wcBm bsMag radB
  let (ok17, hm2) := g1dOuterNat 2 wcBm bsMag radB
  let (ok18, hm3) := g1dOuterNat 3 wcBm bsMag radB
  let (ok19, hm4) := g1dOuterNat 4 wcBm bsMag radB
  if !(ok0 && ok1 && ok2 && ok3 && ok4 && ok5 && ok6 && ok7 && ok8 && ok9 &&
       ok10 && ok11 && ok12 && ok13 && ok14 && ok15 && ok16 && ok17 && ok18 && ok19) then
    (false, 0)
  else
    let pa0 := tailMulHi gp0 gm0
    let pa1 := tailMulHi gp0 gm1 + tailMulHi gp1 gm0
    let pa2 := tailMulHi gp0 gm2 + 2 * tailMulHi gp1 gm1 + tailMulHi gp2 gm0
    let pa3 := tailMulHi gp0 gm3 + 3 * tailMulHi gp1 gm2 + 3 * tailMulHi gp2 gm1 + tailMulHi gp3 gm0
    let pa4 := tailMulHi gp0 gm4 + 4 * tailMulHi gp1 gm3 + 6 * tailMulHi gp2 gm2 +
      4 * tailMulHi gp3 gm1 + tailMulHi gp4 gm0
    let d0 := tailMulHi hp0 hm0
    let d1 := tailMulHi hp0 hm1 + tailMulHi hp1 hm0
    let d2 := tailMulHi hp0 hm2 + 2 * tailMulHi hp1 hm1 + tailMulHi hp2 hm0
    let d3_ := tailMulHi hp0 hm3 + 3 * tailMulHi hp1 hm2 + 3 * tailMulHi hp2 hm1 + tailMulHi hp3 hm0
    let d4 := tailMulHi hp0 hm4 + 4 * tailMulHi hp1 hm3 + 6 * tailMulHi hp2 hm2 +
      4 * tailMulHi hp3 hm1 + tailMulHi hp4 hm0
    let d0_2 := tailMulHi d0 d0; let d0_3 := tailMulHi d0_2 d0; let d0_4 := tailMulHi d0_2 d0_2
    let d1_2 := tailMulHi d1 d1; let d1_3 := tailMulHi d1_2 d1; let d1_4 := tailMulHi d1_2 d1_2
    let d2_2 := tailMulHi d2 d2
    let aux0 := d0_4
    let aux1 := 4 * tailMulHi d1 d0_3
    let aux2 := 4 * tailMulHi d2 d0_3 + 12 * tailMulHi d1_2 d0_2
    let aux3 := 4 * tailMulHi d3_ d0_3 + 36 * tailMulHi (tailMulHi d2 d1) d0_2 + 24 * tailMulHi d1_3 d0
    let aux4 := 4 * tailMulHi d4 d0_3 + 48 * tailMulHi (tailMulHi d3_ d1) d0_2 +
      36 * tailMulHi d2_2 d0_2 + 144 * tailMulHi (tailMulHi d2 d1_2) d0 + 24 * d1_4
    let mOut (paV auxV : ℕ) := tailMulHi piDivTwoHiS (tailMulHi paV auxV)
    let bp := fdb4Nat
      (mOut pa1 aux0) (mOut pa0 aux1)
      (mOut pa2 aux0) (mOut pa1 aux1) (mOut pa0 aux2)
      (mOut pa3 aux0) (mOut pa2 aux1) (mOut pa1 aux2) (mOut pa0 aux3)
      (mOut pa4 aux0) (mOut pa3 aux1) (mOut pa2 aux2) (mOut pa1 aux3) (mOut pa0 aux4)
    (true, bp)

def runPanels192 : ℕ → ℕ → ℕ → ℕ → (Bool × ℕ)
  | 0, _, _, intSq => (true, intSq)
  | rem + 1, zCur, zStep, intSq =>
      let idx := 192 - (rem + 1)
      let dTh : ℕ := 1920000000
      let step : ℕ := 15707960
      let tLoN := idx * step
      let tHiN := if idx == 191 then 192 * 15707964 else (idx + 1) * step
      let dthN := tHiN - tLoN
      let okInit :=
        if idx == 191 then trigNat12Valid (tLoN + tHiN) (2 * dTh)
        else if idx % 4 == 0 then trigNat12Valid ((2 * idx + 1) * step) (2 * dTh)
        else true
      let z1 :=
        if idx == 191 then trigNat12 (tLoN + tHiN) (2 * dTh)
        else if idx % 4 == 0 then trigNat12 ((2 * idx + 1) * step) (2 * dTh)
        else zCur
      if !okInit || !(validCSR z1) then (false, 0) else
      let (okB, z2, bases) := panelBuildBases z1
      if !okB then (false, 0) else
      let (okP, rp, rn, ip, in_, aErr) := evalPengPoly41 bases z1 z2
      if !okP then (false, 0) else
      let acSign := if rp ≥ rn then 1 else 0
      let acMag := (if rp ≥ rn then rp - rn else rn - rp) >>> 30
      let asMag := (if ip ≥ in_ then ip - in_ else in_ - ip) >>> 30
      let radA := 2003 + ((0x3fffffff + aErr) >>> 30) +
        ((2 * dTh - 1) + eulerA1S * dthN) / (2 * dTh)
      let c1Off := z1 &&& mask64
      let s1Off := (z1 >>> 64) &&& mask64
      let r1 := z1 >>> 128
      let radB := 2000 + r1 + ((2 * dTh - 1) + tailScale * dthN) / (2 * dTh)
      let zNext := if idx < 191 && (idx + 1) % 4 != 0 then cMulNat z1 zStep else z1
      if !(validCSR zNext) then (false, 0) else
      let (okBp, bp) :=
        if idx < 65 then panelInnerBp idx acMag asMag radA
        else panelOuterBp acSign acMag asMag radA c1Off s1Off radB
      if !okBp then (false, 0) else
      let dthS := ((dTh - 1) + dthN * tailScale) / dTh
      let nextSq := intSq + dthS * ((0x3fffffff + bp * bp) >>> 30)
      if nextSq == 0 then runPanels192 rem zNext zStep 0
      else runPanels192 rem zNext zStep nextSq

def certifiedC4Cap : ℕ := 20390003

def checkPanels192 : Bool :=
  let dTh : ℕ := 1920000000
  let step : ℕ := 15707960
  if !(trigNat12Valid (2 * step) (2 * dTh)) then false else
  let zStep := trigNat12 (2 * step) (2 * dTh)
  if !(validCSR zStep) then false else
  let res := runPanels192 192 zStep zStep 0
  if !res.1 then false else
  let c4SqS := tailMulHi twoDivPiHiS ((0x3fffffff + res.2) >>> 30)
  c4SqS ≤ certifiedC4Cap * certifiedC4Cap * tailScale

set_option maxRecDepth 20000 in
theorem all_three_tail_certificates_true :
    checkInner165 = true ∧
    checkOuter512 = true ∧
    checkPanels192 = true := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel


end TruthMines.RealGrothendieckConstant
