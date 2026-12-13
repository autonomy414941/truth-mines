import TruthMines.RealGrothendieckConstant.OuterHermiteProfileEngine
import TruthMines.RealGrothendieckConstant.InnerWaveWitnessTables

/-!
# Active-Window Zero-List Strict SWAR Inner Wave Hermite Pure-Kernel Engine

Pure-kernel verification routines (zero Mathlib imports, zero `List Int` loops, `O(log L)` stack
depth, zero nested CPS tree continuations, strict `O(log L)` SWAR folds and `11`-step butterfly
stride expansion) for:
1. Algebraic verification of `exp(-1/128)`, normalized `1 / (8 √(k + 1))` brackets,
   and `‖H_int[n]‖₂² ≤ 2^64` for all `0 ≤ n ≤ 632`.
2. Active-window `63`-bit normalized interval enclosure (`11.3×` sparse concentration) of
   `hermiteGaussMode (m / 8) k` (`1 ≤ m ≤ 511, 0 ≤ k ≤ 2943`) packed into unsigned `192`-bit
   Kronecker rows.
3. Pure-`Nat` degree-8 Taylor + 6-squaring seed `E₁(y) = exp(i B(y) / 4)` (`M₁ = 160`) and
   4-stage zero-unpack strict SWAR dynamic-bandwidth powers `E_n` (`M ∈ {1024, 2048, 4096, 5344}`),
   certifying `∑_{n=1}^{632} 4 η_n · outerGershColNormHi(n) ≤ 11 / 10^8`.
-/

namespace TruthMines.RealGrothendieckConstant

/-- Zero-Mathlib strictness combinator for `Int`. -/
def withStrictInt {α : Type} (x : Int) (f : Int → α) : α :=
  Int.casesOn x
    (fun n => withStrictNat n fun nS => f (.ofNat nS))
    (fun n => withStrictNat n fun nS => f (.negSucc nS))

@[simp] theorem withStrictInt_eq {α : Type} (x : Int) (f : Int → α) :
    withStrictInt x f = f x := by
  cases x <;> simp [withStrictInt]

/-- Strict normalized `63`-bit mantissa `mant ∈ [2^62, 2^63)` with signed exponent `exp : Int`
representing `mant * 2^(-exp)` (so large powers `m^16 ≥ 2^63` have negative `exp` without `Nat` underflow). -/
structure MantExp63 where
  mant : Nat
  exp  : Int

/-- Downward-rounded `63`-bit normalized product `(m1 * 2^-s1) * (m2 * 2^-s2)`. -/
def mul63Lo (m1 : Nat) (s1 : Int) (m2 : Nat) (s2 : Int) : Nat × Int :=
  let p := m1 * m2
  if p >= (1 <<< 125) then (p >>> 63, s1 + s2 - 63)
  else (p >>> 62, s1 + s2 - 62)

/-- Strict non-CPS `mul63Lo` returning `MantExp63` (`O(1)` stack frames, zero closures). -/
def mul63LoStrict (m1 : Nat) (s1 : Int) (m2 : Nat) (s2 : Int) : MantExp63 :=
  withStrictNat (m1 * m2) fun p =>
  if p >= (1 <<< 125) then
    withStrictNat (p >>> 63) fun m' => withStrictInt (s1 + s2 - 63) fun s' => .mk m' s'
  else
    withStrictNat (p >>> 62) fun m' => withStrictInt (s1 + s2 - 62) fun s' => .mk m' s'

@[simp] theorem mul63LoStrict_eq (m1 : Nat) (s1 : Int) (m2 : Nat) (s2 : Int) :
    mul63LoStrict m1 s1 m2 s2 = .mk (mul63Lo m1 s1 m2 s2).1 (mul63Lo m1 s1 m2 s2).2 := by
  unfold mul63LoStrict mul63Lo
  simp only [withStrictNat_eq, withStrictInt_eq]
  split <;> rfl

/-- Upward-rounded `63`-bit normalized product `(m1 * 2^-s1) * (m2 * 2^-s2)`. -/
def mul63Hi (m1 : Nat) (s1 : Int) (m2 : Nat) (s2 : Int) : Nat × Int :=
  let m63 := 1 <<< 63
  let m62 := 1 <<< 62
  let p := m1 * m2
  if p >= (1 <<< 125) then
    let q := (p + m63 - 1) >>> 63
    if q >= m63 then ((q + 1) >>> 1, s1 + s2 - 64) else (q, s1 + s2 - 63)
  else
    let q := (p + m62 - 1) >>> 62
    if q >= m63 then ((q + 1) >>> 1, s1 + s2 - 63) else (q, s1 + s2 - 62)

/-- Strict non-CPS `mul63Hi` returning `MantExp63`. -/
def mul63HiStrict (m1 : Nat) (s1 : Int) (m2 : Nat) (s2 : Int) : MantExp63 :=
  let m63 := 1 <<< 63
  let m62 := 1 <<< 62
  withStrictNat (m1 * m2) fun p =>
  if p >= (1 <<< 125) then
    withStrictNat ((p + m63 - 1) >>> 63) fun q =>
    if q >= m63 then
      withStrictNat ((q + 1) >>> 1) fun m' => withStrictInt (s1 + s2 - 64) fun s' => .mk m' s'
    else
      withStrictInt (s1 + s2 - 63) fun s' => .mk q s'
  else
    withStrictNat ((p + m62 - 1) >>> 62) fun q =>
    if q >= m63 then
      withStrictNat ((q + 1) >>> 1) fun m' => withStrictInt (s1 + s2 - 63) fun s' => .mk m' s'
    else
      withStrictInt (s1 + s2 - 62) fun s' => .mk q s'

@[simp] theorem mul63HiStrict_eq (m1 : Nat) (s1 : Int) (m2 : Nat) (s2 : Int) :
    mul63HiStrict m1 s1 m2 s2 = .mk (mul63Hi m1 s1 m2 s2).1 (mul63Hi m1 s1 m2 s2).2 := by
  unfold mul63HiStrict mul63Hi
  simp only [withStrictNat_eq, withStrictInt_eq]
  split
  · split <;> rfl
  · split <;> rfl

def pow63LoStrict : Nat → Nat → Int → Nat → Nat → Int → MantExp63
  | 0, _, _, _, rm, rs => .mk rm rs
  | fuel + 1, bm, bs, e, rm, rs =>
      if e == 0 then .mk rm rs
      else if (e &&& 1) == 1 then
        match mul63LoStrict rm rs bm bs with
        | .mk rm' rs' =>
          match mul63LoStrict bm bs bm bs with
          | .mk bm' bs' => pow63LoStrict fuel bm' bs' (e >>> 1) rm' rs'
      else
        match mul63LoStrict bm bs bm bs with
        | .mk bm' bs' => pow63LoStrict fuel bm' bs' (e >>> 1) rm rs

def pow63HiStrict : Nat → Nat → Int → Nat → Nat → Int → MantExp63
  | 0, _, _, _, rm, rs => .mk rm rs
  | fuel + 1, bm, bs, e, rm, rs =>
      if e == 0 then .mk rm rs
      else if (e &&& 1) == 1 then
        match mul63HiStrict rm rs bm bs with
        | .mk rm' rs' =>
          match mul63HiStrict bm bs bm bs with
          | .mk bm' bs' => pow63HiStrict fuel bm' bs' (e >>> 1) rm' rs'
      else
        match mul63HiStrict bm bs bm bs with
        | .mk bm' bs' => pow63HiStrict fuel bm' bs' (e >>> 1) rm rs

def toSf64Lo (m : Nat) (s : Int) : Nat :=
  if s >= 64 then
    let sh := (s - 64).toNat
    if sh >= 64 then 0 else m >>> sh
  else
    m <<< (64 - s).toNat

def toSf64Hi (m : Nat) (s : Int) : Nat :=
  if s >= 64 then
    let sh := (s - 64).toNat
    if sh >= 64 then 1 else (m + (1 <<< sh) - 1) >>> sh
  else
    m <<< (64 - s).toNat

/-- Normalize `1 ≤ m ≤ 511` to `(m <<< sh, (sh : Int))` with `2^62 ≤ m <<< sh < 2^63`. -/
def normSmallMode63 (m : Nat) : Nat × Int :=
  let rec findSh : Nat → Nat → Nat × Int
    | 0, sh => (m <<< sh, (sh : Int))
    | fuel + 1, sh =>
        if (m <<< sh) >= (1 <<< 62) then (m <<< sh, (sh : Int))
        else findSh fuel (sh + 1)
  findSh 12 53

/-- Bottom-up zero-closure balanced binary-tree packer of nonnegative integers (`< 2^65`) into
unsigned `192`-bit limbs (`O(log L)` stack depth, zero continuations). -/
def packUnsigned192 (vals : List Nat) : Nat :=
  packSlotsTree 192 12 vals

/-- Direct `O(d)`-depth sum of squares of `count` `36`-bit biased slots (`count ≤ 2048`, zero closures). -/
def sumSqPacked36Direct (m36 : Nat) : Nat → Nat → Nat → Nat
  | 0, count, u =>
      if count == 0 then 0
      else
        let (_, a) := decodeSlot36 (u &&& m36)
        a * a
  | d + 1, count, u =>
      if count == 0 then 0
      else
        let half := 1 <<< d
        if count <= half then
          sumSqPacked36Direct m36 d count u
        else
          withStrictNat u fun uS =>
          let halfBits := half * 36
          withStrictNat (uS &&& ((1 <<< halfBits) - 1)) fun lo =>
          withStrictNat (uS >>> halfBits) fun hi =>
          let s1 := sumSqPacked36Direct m36 d half lo
          let s2 := sumSqPacked36Direct m36 d (count - half) hi
          withStrictNat (s1 + s2) id

@[simp] theorem sumSqPacked36Direct_eq (m36 d count u : Nat) :
    sumSqPacked36Direct m36 d count u = sumSqPacked36Aux m36 d count u := by
  induction d generalizing count u with
  | zero =>
      unfold sumSqPacked36Direct sumSqPacked36Aux
      by_cases hc : (count == 0) = true <;> simp [hc]
  | succ d ih =>
      unfold sumSqPacked36Direct sumSqPacked36Aux
      by_cases hc : (count == 0) = true
      · simp [hc]
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, withStrictNat_eq, id_eq]
        by_cases hh : count <= (1 <<< d)
        · simp [hh, ih]
        · simp [hh, ih]

/-- Verify `innerExpNeg128Lo63`, `innerExpNeg128Hi63`, `innerInv8SqrtNorm`, row `n = 0`,
and `‖H_int[n]‖₂² ≤ 2^64` for all `0 ≤ n ≤ 632` using pure-`Nat` `O(log L)`-depth checks. -/
def verifyInnerStaticTables : Bool :=
  let m62 := 1 <<< 62
  let m63 := 1 <<< 63
  let fac10 : Int := 3628800
  let p128_10 : Int := ((1 <<< 70 : Nat) : Int)
  let denTay : Int := p128_10 * fac10
  let tayNum : Int :=
    (List.range 11).foldl (fun (acc, term) j =>
      let acc' := acc + term
      let term' := if j < 10 then -(term / (128 * ((j + 1 : Nat) : Int))) else 0
      (acc', term')) (0, denTay) |>.1
  let e10_24 : Int := 1000000000000000000000000
  let lhsLo : Int := (innerExpNeg128Lo63 : Int) * denTay * e10_24
  let rhsLo : Int := (tayNum * e10_24 - denTay) * (m63 : Int)
  let lhsHi : Int := (tayNum * e10_24 + denTay) * (m63 : Int)
  let rhsHi : Int := (innerExpNeg128Hi63 : Int) * denTay * e10_24
  let okE0 := (m62 <= innerExpNeg128Lo63) && (innerExpNeg128Lo63 < innerExpNeg128Hi63) &&
              (innerExpNeg128Hi63 < m63) && (lhsLo <= rhsLo) && (lhsHi <= rhsHi)
  let rec checkInv : Nat → List (Nat × Nat × Nat) → Bool
    | _, [] => true
    | k, (lo, hi, sh) :: rest =>
        let twoSh := 1 <<< (2 * sh)
        let den := 64 * (k + 1)
        let ok := (m62 <= lo) && (hi == lo + 1) && (hi < m63) &&
                  (lo * lo * den <= twoSh) && (twoSh <= hi * hi * den)
        ok && checkInv (k + 1) rest
  let okInv := (innerInv8SqrtNorm.length == 2943) && checkInv 0 innerInv8SqrtNorm
  withStrictNat (repLimbMaskStrict 1472 36 (1 <<< 35)) fun zeroRow36 =>
  let okRow0 := (allInnerEvenRows36.length == 633) &&
                (allInnerOddRows36.length == 633) &&
                (allInnerEvenRows36.headD 0 == zeroRow36 + (1 <<< 32)) &&
                (allInnerOddRows36.headD 0 == zeroRow36)
  let maxNormSq := 1 <<< 64
  let m36 := (1 <<< 36) - 1
  let rec checkNorms : List Nat → List Nat → Bool
    | [], [] => true
    | he :: hes, ho :: hos =>
        withStrictNat he fun heS =>
        withStrictNat ho fun hoS =>
        let sqE := sumSqPacked36Direct m36 11 1472 heS
        let sqO := sumSqPacked36Direct m36 11 1472 hoS
        if sqE + sqO <= maxNormSq then checkNorms hes hos else false
    | _, _ => false
  okE0 && okInv && okRow0 && checkNorms allInnerEvenRows36 allInnerOddRows36

/-- Force a `List (Nat × Nat)` to WHNF in `O(L)` steps. -/
def strictRevPairs {α : Type} : List (Nat × Nat) → List (Nat × Nat) → (List (Nat × Nat) → α) → α
  | [], acc, f => f acc
  | (a, b) :: xs, acc, f =>
      withStrictNat a fun aS =>
      withStrictNat b fun bS =>
      strictRevPairs xs ((aS, bS) :: acc) f

def withStrictPairList {α : Type} (xs : List (Nat × Nat)) (f : List (Nat × Nat) → α) : α :=
  strictRevPairs xs [] (fun rev => strictRevPairs rev [] f)

/-- Build 183 16-step block factors from `innerInv8SqrtNorm` without CPS frames. -/
def buildBlock16Factors : List ((Nat × Int) × (Nat × Int)) :=
  let rec fold16 : List (Nat × Nat × Nat) → Nat → Int → Nat → Int → ((Nat × Int) × (Nat × Int))
    | [], mlo, slo, mhi, shi => ((mlo, slo), (mhi, shi))
    | (ilo, ihi, ish) :: rest, mlo, slo, mhi, shi =>
        match mul63LoStrict mlo slo ilo (ish : Int) with
        | .mk mlo' slo' =>
          match mul63HiStrict mhi shi ihi (ish : Int) with
          | .mk mhi' shi' => fold16 rest mlo' slo' mhi' shi'
  let rec go : Nat → List (Nat × Nat × Nat) → List ((Nat × Int) × (Nat × Int))
    | 0, _ => []
    | rem + 1, xs =>
        let chunk := xs.take 16
        fold16 chunk (1 <<< 62) 62 (1 <<< 62) 62 :: go rem (xs.drop 16)
  go 183 innerInv8SqrtNorm

structure StepBlock63Res where
  mlo : Nat
  slo : Int
  mhi : Nat
  shi : Int

structure ActiveWinRes where
  ok    : Bool
  evOut : List Nat
  odOut : List Nat
  endM  : Nat
  endS  : Int

/-- Build and certify all `512` active-window packed `(rLo, gPacked192)` even and odd rows with `O(1)` stack depth! -/
def buildCertifiedGaussRows192CPS {α : Type}
    (kRet : Bool → List (Nat × Nat) → List (Nat × Nat) → α) : α :=
  let blocks := buildBlock16Factors
  let sf := 1 <<< 64
  let rec pairInv : List (Nat × Nat × Nat) → List ((Nat × Nat × Nat) × (Nat × Nat × Nat))
    | a :: b :: rest => (a, b) :: pairInv rest
    | [a] => [(a, (1 <<< 62, 1 <<< 62, 62))]
    | [] => []
  let invPairs := pairInv innerInv8SqrtNorm
  let rec stepBlocks : Nat → List ((Nat × Int) × (Nat × Int)) →
      Nat → Int → Nat → Int → Nat → Int → Nat → Int → StepBlock63Res
    | 0, _, _, _, _, _, mlo, slo, mhi, shi => .mk mlo slo mhi shi
    | rem + 1, ((bloM, bloS), (bhiM, bhiS)) :: bs, m16Lo, s16Lo, m16Hi, s16Hi, mlo, slo, mhi, shi =>
        match mul63LoStrict mlo slo m16Lo s16Lo with
        | .mk nlo1 nslo1 =>
          match mul63LoStrict nlo1 nslo1 bloM bloS with
          | .mk nlo2 nslo2 =>
            match mul63HiStrict mhi shi m16Hi s16Hi with
            | .mk nhi1 nshi1 =>
              match mul63HiStrict nhi1 nshi1 bhiM bhiS with
              | .mk nhi2 nshi2 =>
                stepBlocks rem bs m16Lo s16Lo m16Hi s16Hi nlo2 nslo2 nhi2 nshi2
    | _, [], _, _, _, _, mlo, slo, mhi, shi => .mk mlo slo mhi shi
  let rec runActiveWindow : Nat → Nat → Nat → Int →
      List ((Nat × Nat × Nat) × (Nat × Nat × Nat)) →
      Nat → Int → Nat → Int → List Nat → List Nat → Bool → ActiveWinRes
    | 0, _, _, _, _, _, _, mhi, shi, evRev, odRev, okAcc =>
        .mk okAcc evRev.reverse odRev.reverse mhi shi
    | rem + 1, rCur, mn, ms, ((ilo0, ihi0, ish0), (ilo1, ihi1, ish1)) :: pRest,
      mlo, slo, mhi, shi, evRev, odRev, okAcc =>
        let glo0 := toSf64Lo mlo slo
        let ghi0 := toSf64Hi mhi shi
        let mid0 := (glo0 + ghi0) >>> 1
        let rad0 := if ghi0 - mid0 >= mid0 - glo0 then ghi0 - mid0 else mid0 - glo0
        match mul63LoStrict mlo slo mn ms with
        | .mk mloA sloA =>
          match mul63LoStrict mloA sloA ilo0 (ish0 : Int) with
          | .mk mlo1 slo1 =>
            match mul63HiStrict mhi shi mn ms with
            | .mk mhiA shiA =>
              match mul63HiStrict mhiA shiA ihi0 (ish0 : Int) with
              | .mk mhi1 shi1 =>
                let glo1 := toSf64Lo mlo1 slo1
                let ghi1 := toSf64Hi mhi1 shi1
                let mid1 := (glo1 + ghi1) >>> 1
                let rad1 := if ghi1 - mid1 >= mid1 - glo1 then ghi1 - mid1 else mid1 - glo1
                let okHere := okAcc && (rad0 <= 65535) && (rad1 <= 65535)
                if rCur + 1 < 1472 then
                  match mul63LoStrict mlo1 slo1 mn ms with
                  | .mk mloB sloB =>
                    match mul63LoStrict mloB sloB ilo1 (ish1 : Int) with
                    | .mk nlo2 nslo2 =>
                      match mul63HiStrict mhi1 shi1 mn ms with
                      | .mk mhiB shiB =>
                        match mul63HiStrict mhiB shiB ihi1 (ish1 : Int) with
                        | .mk nhi2 nshi2 =>
                          withStrictNat mid0 fun mid0S =>
                          withStrictNat mid1 fun mid1S =>
                          runActiveWindow rem (rCur + 1) mn ms pRest nlo2 nslo2 nhi2 nshi2
                            (mid0S :: evRev) (mid1S :: odRev) okHere
                else
                  withStrictNat mid0 fun mid0S =>
                  withStrictNat mid1 fun mid1S =>
                  .mk okHere (mid0S :: evRev).reverse (mid1S :: odRev).reverse mhi1 shi1
    | _, _, _, _, [], _, _, mhi, shi, evRev, odRev, okAcc =>
        .mk okAcc evRev.reverse odRev.reverse mhi shi
  let rec loopModes : Nat → List (Nat × Nat) → Bool → List (Nat × Nat) → List (Nat × Nat) → α
    | _, [], okAll, evAccRev, odAccRev =>
        withStrictPairList ((0, sf) :: evAccRev.reverse) fun gEvS =>
        withStrictPairList ((0, 0) :: odAccRev.reverse) fun gOdS =>
        kRet okAll gEvS gOdS
    | m, (bLo, rHi) :: wRest, okAll, evAccRev, odAccRev =>
        let (mn, ms) := normSmallMode63 m
        match pow63LoStrict 24 mn ms 16 (1 <<< 62) 62 with
        | .mk m16Lo s16Lo =>
          match pow63HiStrict 24 mn ms 16 (1 <<< 62) 62 with
          | .mk m16Hi s16Hi =>
            match pow63LoStrict 24 innerExpNeg128Lo63 63 (m * m) (1 <<< 62) 62 with
            | .mk iLoM iLoS =>
              match pow63HiStrict 24 innerExpNeg128Hi63 63 (m * m) (1 <<< 62) 62 with
              | .mk iHiM iHiS =>
                match stepBlocks bLo blocks m16Lo s16Lo m16Hi s16Hi iLoM iLoS iHiM iHiS with
                | .mk wLoM wLoS wHiM wHiS =>
                  let rLo := 8 * bLo
                  let okLeft := (bLo <= 183) && (rLo < rHi) && (rHi <= 1472) &&
                    (if bLo == 0 then true
                     else (64 * 16 * bLo <= m * m) && (toSf64Hi wHiM wHiS <= 1))
                  let countR := rHi - rLo
                  match runActiveWindow countR rLo mn ms (invPairs.drop rLo) wLoM wLoS wHiM wHiS [] [] true with
                  | .mk okMid evVals odVals endHiM endHiS =>
                    let okRight :=
                      if rHi == 1472 then true
                      else (m * m <= 64 * (2 * rHi + 1)) && (toSf64Hi endHiM endHiS <= 1)
                    withStrictNat (packUnsigned192 evVals) fun evPack =>
                    withStrictNat (packUnsigned192 odVals) fun odPack =>
                    withStrictBool (okAll && okLeft && okMid && okRight) fun okNext =>
                    loopModes (m + 1) wRest okNext ((rLo, evPack) :: evAccRev) ((rLo, odPack) :: odAccRev)
  loopModes 1 innerGaussWindowSpecs (innerGaussWindowSpecs.length == 511) [] []

/-- Pure-`Nat` strict round-to-nearest signed division on a `160`-bit `+ 2^158`-biased limb. -/
def roundDivBiased160 (uLimb denom : Nat) : StrictPairNat :=
  let bias := 1 <<< 158
  let half := denom / 2
  if uLimb >= bias then
    let mag := uLimb - bias
    let qMag := (mag + half) / denom
    let qProd := qMag * denom
    let rem := if mag >= qProd then mag - qProd else qProd - mag
    withStrictNat (bias + qMag) fun uOut =>
    withStrictNat rem fun remS => .mk uOut remS
  else
    let mag := bias - uLimb
    let qMag := (mag + half) / denom
    let qProd := qMag * denom
    let rem := if mag >= qProd then mag - qProd else qProd - mag
    withStrictNat (bias - qMag) fun uOut =>
    withStrictNat rem fun remS => .mk uOut remS

def roundWindow160 (denom m160 : Nat) : Nat → Nat → Nat → StrictPairNat
  | _, 0, _ => .mk 0 0
  | 0, _, u => roundDivBiased160 (u &&& m160) denom
  | d + 1, count, u =>
      let half := 1 <<< d
      if count <= half then
        roundWindow160 denom m160 d count u
      else
        withStrictNat u fun uS =>
        let halfBits := half * 160
        withStrictNat (uS &&& ((1 <<< halfBits) - 1)) fun uLo =>
        withStrictNat (uS >>> halfBits) fun uHi =>
        match roundWindow160 denom m160 d half uLo with
        | .mk outLo remLo =>
          match roundWindow160 denom m160 d (count - half) uHi with
          | .mk outHi remHi =>
            withStrictNat (outLo + (outHi <<< halfBits)) fun merged =>
            withStrictNat (remLo + remHi) fun remTot =>
            .mk merged remTot

def sumAbsTwos160CPS {α : Type} (m polyTwos : Nat) (k : Bool → Nat → α) : α :=
  let len := 2 * m + 1
  withStrictNat ((1 <<< (len * 160)) - 1) fun mask =>
  withStrictNat (repLimbMaskStrict len 160 (1 <<< 158)) fun bias =>
  withStrictNat ((polyTwos + bias) &&& mask) fun u =>
  swarSumAbsCPS (mkSwarSumSpecStrict len 160 158 10) u k

def addCenteredTwos160CPS {α : Type} (fkeep mnt accTwos ntTwos : Nat)
    (k : Bool → Nat → α) : α :=
  let lnt := 2 * mnt + 1
  let lkeep := 2 * fkeep + 1
  let pad := fkeep - mnt
  let biasVal := 1 <<< 158
  withStrictNat ((1 <<< (lnt * 160)) - 1) fun maskNt =>
  withStrictNat (repLimbMaskStrict lnt 160 biasVal) fun biasNt =>
  withStrictNat (repLimbMaskStrict lnt 160 ((1 <<< 159) - 1)) fun lowNt =>
  withStrictNat ((ntTwos + biasNt) &&& maskNt) fun uNt =>
  withStrictBool ((uNt &&& lowNt) == uNt) fun gOk =>
  withStrictNat (1 <<< (lkeep * 160)) fun modKeep =>
  withStrictNat (modKeep - 1) fun maskKeep =>
  let padBits := pad * 160
  withStrictNat ((accTwos + (uNt <<< padBits) + modKeep - (biasNt <<< padBits)) &&& maskKeep) fun res =>
  k gOk res

/-- Pure-`Nat` symmetric seed convolution for `E₁` at `W = 160, SF = 2^64`. -/
def convInnerSeedCPS {α : Type} (aTwos ma bTwos mb mkeep extraDiv : Nat)
    (k : Bool → Nat → Nat → Nat → α) : α :=
  let sf := 1 <<< 64
  let biasVal := 1 <<< 158
  let la := 2 * ma + 1
  let lb := 2 * mb + 1
  let lc := la + lb - 1
  withStrictNat (1 <<< (lc * 160)) fun modC =>
  withStrictNat (modC - 1) fun maskC =>
  withStrictNat ((1 <<< (la * 160)) - 1) fun maskA =>
  withStrictNat (repLimbMaskStrict la 160 biasVal) fun biasA =>
  withStrictNat (repLimbMaskStrict la 160 ((1 <<< 159) - 1)) fun lowA =>
  withStrictNat ((aTwos + biasA) &&& maskA) fun ua =>
  withStrictBool ((ua &&& lowA) == ua) fun gA =>
  withStrictNat ((ua + modC - biasA) &&& maskC) fun pa =>
  withStrictNat ((1 <<< (lb * 160)) - 1) fun maskB =>
  withStrictNat (repLimbMaskStrict lb 160 biasVal) fun biasB =>
  withStrictNat (repLimbMaskStrict lb 160 ((1 <<< 159) - 1)) fun lowB =>
  withStrictNat ((bTwos + biasB) &&& maskB) fun ub =>
  withStrictBool ((ub &&& lowB) == ub) fun gB =>
  withStrictNat ((ub + modC - biasB) &&& maskC) fun pb =>
  withStrictNat ((pa * pb) &&& maskC) fun prod =>
  withStrictNat (repLimbMaskStrict lc 160 biasVal) fun biasC =>
  withStrictNat (repLimbMaskStrict lc 160 ((1 <<< 159) - 1)) fun lowC =>
  withStrictNat ((prod + biasC) &&& maskC) fun uProd =>
  withStrictBool ((uProd &&& lowC) == uProd) fun gC =>
  let mc := ma + mb
  let mout := if mc <= mkeep then mc else mkeep
  let loIdx := mc - mout
  let winLen := 2 * mout + 1
  let runRest (gTail : Bool) (errTail : Nat) : α :=
    let denom := extraDiv * sf
    withStrictNat ((1 <<< (winLen * 160)) - 1) fun maskOut =>
    withStrictNat ((uProd >>> (loIdx * 160)) &&& maskOut) fun uWin =>
    match roundWindow160 denom ((1 <<< 160) - 1) 10 winLen uWin with
    | .mk uOut errWin =>
      withStrictNat (1 <<< (winLen * 160)) fun modOut =>
      withStrictNat (repLimbMaskStrict winLen 160 biasVal) fun biasOut =>
      withStrictNat ((uOut + modOut - biasOut) &&& maskOut) fun outTwos =>
      withStrictNat ((errTail + errWin + denom - 1) / denom) fun errTot =>
      withStrictBool (gA && gB && gC && gTail) fun gAll =>
      k gAll outTwos mout errTot
  if loIdx == 0 then
    runRest true 0
  else
    let specT := mkSwarSumSpecStrict loIdx 160 158 9
    withStrictNat (uProd &&& ((1 <<< (loIdx * 160)) - 1)) fun uLo =>
    withStrictNat (uProd >>> ((loIdx + winLen) * 160)) fun uHi =>
    swarSumAbsCPS specT uLo fun g1 s1 =>
    swarSumAbsCPS specT uHi fun g2 s2 =>
    runRest (g1 && g2) (s1 + s2)

/-- Pure-`Nat` CPS seed `E₁(y) = exp(i B(y) / 4)` (`321 × 160`-bit two's-complement) and `errE1`. -/
def buildInnerE1SeedCPS {α : Type} (kRet : Bool → Nat → Nat → α) : α :=
  let sfNat := 1 <<< 64
  let sf : Int := (sfNat : Int)
  let ellNum : Int := 17234670337576735171
  let ellDen : Nat := 20000000000000000000
  let modes : List (Nat × Int × Nat) := [
    (1,  2 * ellNum * 1225, ellDen * 256),
    (3, -2 * ellNum * 245,  ellDen * 768),
    (5,  2 * ellNum * 49,   ellDen * 1280),
    (7, -2 * ellNum * 5,    ellDen * 1792),
    (6,  -91762684324025364521, 50000000000000000000),
    (12,  2630271982013917217,  6250000000000000000),
    (18, -7544371695907842207,  50000000000000000000),
    (24,  1412826035912896311,  25000000000000000000),
    (30, -1900116405707627717,  100000000000000000000),
    (36,  106820616638860551,   25000000000000000000)
  ]
  let rec setAt : List Int → Nat → Int → List Int
    | [], _, _ => []
    | _ :: xs, 0, v => v :: xs
    | x :: xs, i + 1, v => x :: setAt xs i v
  let (z0List, z0QErr) := modes.foldl (fun (arr, qErr) (m, num, den) =>
    let (q, rem) := roundDivSigned (num * sf) (512 * den)
    let arr1 := setAt arr (36 + m) q
    let arr2 := setAt arr1 (36 - m) (-q)
    (arr2, if rem != 0 then qErr + 2 else qErr)) (List.replicate 73 (0 : Int), 0)
  withStrictNat (z0List.foldl (fun acc x => acc + x.natAbs) 0) fun w1Z0 =>
  withStrictNat z0QErr fun z0QErr =>
  withStrictNat (packIntListPow2 160 (1 <<< 158) z0List) fun z0Twos =>
  addCenteredTwos160CPS 160 0 0 sfNat fun g0 acc0 =>
  let rec tayLoop : Nat → Nat → Nat → Nat → Nat → Nat → Bool → (Bool → Nat → Nat → α) → α
    | 0, _, _, _, acc, errT, gAcc, k => k gAcc acc errT
    | rem + 1, m, term, mTerm, acc, errT, gAcc, k =>
        sumAbsTwos160CPS mTerm term fun gTW termW1 =>
        convInnerSeedCPS term mTerm z0Twos 36 160 m fun gC nt mNt eS =>
        withStrictNat ((errT * w1Z0 + z0QErr * termW1 + z0QErr * errT + m * sfNat - 1) /
          (m * sfNat) + eS) fun errT' =>
        addCenteredTwos160CPS 160 mNt acc nt fun gAdd acc' =>
        withStrictBool (gAcc && gTW && gC && gAdd) fun gNext =>
        tayLoop rem (m + 1) nt mNt acc' errT' gNext k
  tayLoop 8 1 sfNat 0 acc0 0 g0 fun gTay eTay errTe =>
  let rec sqLoop : Nat → Nat → Nat → Bool → (Bool → Nat → Nat → α) → α
    | 0, eCur, errCur, gAcc, k => k gAcc eCur errCur
    | rem + 1, eCur, errCur, gAcc, k =>
        sumAbsTwos160CPS 160 eCur fun gE w1Ec =>
        convInnerSeedCPS eCur 160 eCur 160 160 1 fun gSq eNext _ eSq =>
        withStrictNat ((errCur * (sfNat + w1Ec) + sfNat - 1) / sfNat + eSq) fun errNext =>
        withStrictBool (gAcc && gE && gSq) fun gNext =>
        sqLoop rem eNext errNext gNext k
  sqLoop 6 eTay (errTe + 1000) gTay kRet

/-- Stage parameters + precomputed `192`-bit target/diff masks for zero-list SWAR inner steps. -/
structure InnerPowerStage where
  mBuf                 : Nat
  lBuf                 : Nat
  modL                 : Nat
  maskL                : Nat
  biasL                : Nat
  rHalfL               : Nat
  kShiftL              : Nat
  bAfterL              : Nat
  modP                 : Nat
  maskP                : Nat
  biasP                : Nat
  e1P                  : Nat
  specL                : SwarSumSpec
  specTail             : SwarSumSpec
  maskTail             : Nat
  mod192Full           : Nat
  mask192Full          : Nat
  bias192Full          : Nat
  spec192              : SwarSumSpec
  exp36To192           : List (Nat × Nat × Nat)
  evenComb192          : Nat
  oddTwo36_192         : Nat
  rep1472_192_131      : Nat
  rep1472_192_sfMinus1 : Nat
  rep1472_192_mask120  : Nat
  rep1472_192_1        : Nat

def mkInnerPowerStageCPS {α : Type} (mBuf depthL e1Twos321 : Nat)
    (k : InnerPowerStage → α) : α :=
  let lBuf := 2 * mBuf + 1
  let lProd := lBuf + 320
  let biasIn := 1 <<< 158
  withStrictNat (1 <<< (lBuf * 160)) fun modL =>
  withStrictNat (modL - 1) fun maskL =>
  withStrictNat (repLimbMaskStrict lBuf 160 biasIn) fun biasL =>
  withStrictNat (repLimbMaskStrict lBuf 160 (1 <<< 63)) fun rHalfL =>
  withStrictNat (repLimbMaskStrict lBuf 160 ((1 <<< 96) - 1)) fun kShiftL =>
  withStrictNat (repLimbMaskStrict lBuf 160 (1 <<< 94)) fun bAfterL =>
  withStrictNat (1 <<< (lProd * 160)) fun modP =>
  withStrictNat (modP - 1) fun maskP =>
  withStrictNat (repLimbMaskStrict lProd 160 biasIn) fun biasP =>
  withStrictNat (repLimbMaskStrict 321 160 biasIn) fun bias321 =>
  withStrictNat ((e1Twos321 + bias321) &&& ((1 <<< (321 * 160)) - 1)) fun uE1 =>
  withStrictNat ((uE1 + modP - bias321) &&& maskP) fun e1P =>
  withStrictNat ((1 <<< (160 * 160)) - 1) fun maskTail =>
  withStrictNat (1 <<< (1472 * 192)) fun mod192Full =>
  withStrictNat (mod192Full - 1) fun mask192Full =>
  withStrictNat (repLimbMaskStrict 1472 192 (1 <<< 190)) fun bias192Full =>
  withStrictNat (repLimbMaskStrict 736 384 ((1 <<< 192) - 1)) fun evenComb192 =>
  withStrictNat ((repLimbMaskStrict 736 384 (1 <<< 36)) <<< 192) fun oddTwo36_192 =>
  withStrictNat (repLimbMaskStrict 1472 192 (1 <<< 131)) fun rep1472_192_131 =>
  withStrictNat (repLimbMaskStrict 1472 192 ((1 <<< 64) - 1)) fun rep1472_192_sfMinus1 =>
  withStrictNat (repLimbMaskStrict 1472 192 ((1 <<< 120) - 1)) fun rep1472_192_mask120 =>
  withStrictNat (repLimbMaskStrict 1472 192 1) fun rep1472_192_1 =>
  k { mBuf                 := mBuf
      lBuf                 := lBuf
      modL                 := modL
      maskL                := maskL
      biasL                := biasL
      rHalfL               := rHalfL
      kShiftL              := kShiftL
      bAfterL              := bAfterL
      modP                 := modP
      maskP                := maskP
      biasP                := biasP
      e1P                  := e1P
      specL                := mkSwarSumSpecStrict lBuf 160 158 depthL
      specTail             := mkSwarSumSpecStrict 160  160 158 8
      maskTail             := maskTail
      mod192Full           := mod192Full
      mask192Full          := mask192Full
      bias192Full          := bias192Full
      spec192              := mkSwarSumSpecStrict 1472 192 190 11
      exp36To192           := mkExpandStrideSteps 11 36 192
      evenComb192          := evenComb192
      oddTwo36_192         := oddTwo36_192
      rep1472_192_131      := rep1472_192_131
      rep1472_192_sfMinus1 := rep1472_192_sfMinus1
      rep1472_192_mask120  := rep1472_192_mask120
      rep1472_192_1        := rep1472_192_1 }

/-- Lift packed inner vector from `mOld` to larger `stNew` in pure `Nat` using `repLimbMaskStrict`! -/
def liftInnerStageMod (curMod mOld : Nat) (stNew : InnerPowerStage) : Nat :=
  if mOld == stNew.mBuf then curMod
  else
    let lOld := 2 * mOld + 1
    let pad := stNew.mBuf - mOld
    withStrictNat ((1 <<< (lOld * 160)) - 1) fun maskOld =>
    withStrictNat (repLimbMaskStrict lOld 160 (1 <<< 158)) fun biasOld =>
    withStrictNat ((curMod + biasOld) &&& maskOld) fun uOld =>
    withStrictNat (repLimbMaskStrict pad 160 (1 <<< 158)) fun padBias =>
    withStrictNat (padBias + (uOld <<< (pad * 160)) +
      (padBias <<< ((pad + lOld) * 160))) fun uNew =>
    (uNew + stNew.modL - stNew.biasL) &&& stNew.maskL

/-- State of the inner wave verification at frequency `n`. -/
structure InnerWaveState where
  curMod    : Nat
  errCur    : Nat
  propAcc96 : Nat
  okAll     : Bool
  deriving DecidableEq

def withStrictInnerWaveState {α : Type} (s : InnerWaveState) (f : InnerWaveState → α) : α :=
  withStrictNat s.curMod fun cS =>
  withStrictNat s.errCur fun eS =>
  withStrictNat s.propAcc96 fun pS =>
  withStrictBool s.okAll fun oS =>
  f { curMod := cS, errCur := eS, propAcc96 := pS, okAll := oS }

@[simp] theorem withStrictInnerWaveState_eq {α : Type}
    (s : InnerWaveState) (f : InnerWaveState → α) :
    withStrictInnerWaveState s f = f s := by
  cases s; simp [withStrictInnerWaveState]

def addShifted192Strict (r1 v1 r2 v2 : Nat) : StrictPairNat :=
  if v1 == 0 then .mk r2 v2
  else if v2 == 0 then .mk r1 v1
  else if r1 <= r2 then
    withStrictNat (v1 + (v2 <<< (192 * (r2 - r1)))) fun v => .mk r1 v
  else
    withStrictNat (v2 + (v1 <<< (192 * (r1 - r2)))) fun v => .mk r2 v

/-- Strict result bundle for `O(d)`-depth non-CPS active-mode contraction (`depth = 9`, zero closures). -/
structure ModeContractRes where
  rPE    : Nat
  vPE    : Nat
  rNE    : Nat
  vNE    : Nat
  rPO    : Nat
  vPO    : Nat
  rNO    : Nat
  vNO    : Nat
  sCS    : Nat
  gesOut : List (Nat × Nat)
  gosOut : List (Nat × Nat)

def contractModesNat (m160 twoB : Nat) :
    Nat → Nat → Nat → Nat → List (Nat × Nat) → List (Nat × Nat) → ModeContractRes
  | _, 0, _, _, ges, gos => .mk 0 0 0 0 0 0 0 0 0 ges gos
  | _, _, _, _, [], gos => .mk 0 0 0 0 0 0 0 0 0 [] gos
  | _, _, _, _, ges, [] => .mk 0 0 0 0 0 0 0 0 0 ges []
  | 0, _, uHi, uLoRev, (rLoE, geP) :: ges, (rLoO, goP) :: gos =>
      withStrictNat (uHi &&& m160) fun uPos =>
      withStrictNat (uLoRev &&& m160) fun uNeg =>
      let sumPN := uPos + uNeg
      let (cmSign, cmMag) :=
        if sumPN > twoB then (1, sumPN - twoB)
        else if sumPN < twoB then (2, twoB - sumPN)
        else (0, 0)
      let (smSign, smMag) :=
        if uPos > uNeg then (1, uPos - uNeg)
        else if uPos < uNeg then (2, uNeg - uPos)
        else (0, 0)
      withStrictNat (cmMag + smMag) fun sCS =>
      let (rPE, vPE, rNE, vNE) :=
        if cmSign == 1 then (rLoE, cmMag * geP, 0, 0)
        else if cmSign == 2 then (0, 0, rLoE, cmMag * geP)
        else (0, 0, 0, 0)
      let (rPO, vPO, rNO, vNO) :=
        if smSign == 1 then (rLoO, smMag * goP, 0, 0)
        else if smSign == 2 then (0, 0, rLoO, smMag * goP)
        else (0, 0, 0, 0)
      withStrictNat vPE fun vPE =>
      withStrictNat vNE fun vNE =>
      withStrictNat vPO fun vPO =>
      withStrictNat vNO fun vNO =>
      .mk rPE vPE rNE vNE rPO vPO rNO vNO sCS ges gos
  | d + 1, count, uHi, uLoRev, ges, gos =>
      let half := 1 <<< d
      if count <= half then
        contractModesNat m160 twoB d count uHi uLoRev ges gos
      else
        let rem := count - half
        withStrictNat uHi fun uHiS =>
        withStrictNat uLoRev fun uLoS =>
        withStrictNat (uHiS &&& ((1 <<< (half * 160)) - 1)) fun uHi1 =>
        withStrictNat (uHiS >>> (half * 160)) fun uHi2 =>
        withStrictNat (uLoS >>> (rem * 160)) fun uLo1 =>
        withStrictNat (uLoS &&& ((1 <<< (rem * 160)) - 1)) fun uLo2 =>
        match contractModesNat m160 twoB d half uHi1 uLo1 ges gos with
        | .mk rPE1 vPE1 rNE1 vNE1 rPO1 vPO1 rNO1 vNO1 s1 ges1 gos1 =>
          match contractModesNat m160 twoB d rem uHi2 uLo2 ges1 gos1 with
          | .mk rPE2 vPE2 rNE2 vNE2 rPO2 vPO2 rNO2 vNO2 s2 ges2 gos2 =>
            match addShifted192Strict rPE1 vPE1 rPE2 vPE2 with
            | .mk rPE vPE =>
              match addShifted192Strict rNE1 vNE1 rNE2 vNE2 with
              | .mk rNE vNE =>
                match addShifted192Strict rPO1 vPO1 rPO2 vPO2 with
                | .mk rPO vPO =>
                  match addShifted192Strict rNO1 vNO1 rNO2 vNO2 with
                  | .mk rNO vNO =>
                    withStrictNat (s1 + s2) fun sTot =>
                    .mk rPE vPE rNE vNE rPO vPO rNO vNO sTot ges2 gos2

/-- Pure-`Nat` `11`-step butterfly target expansion `36 -> 192` bits with alternating `(-1)^r * 2^96`! -/
def expandAlt36To192 (st : InnerPowerStage) (row36 : Nat) : Nat :=
  withStrictNat (applyStrideSteps st.exp36To192 row36) fun u192 =>
  withStrictNat (u192 &&& st.evenComb192) fun uEven =>
  let uOdd := u192 - uEven
  withStrictNat (uEven + (st.oddTwo36_192 - uOdd)) fun uAlt =>
  ((uAlt <<< 96) + st.mod192Full - st.rep1472_192_131) &&& st.mask192Full

/-- Pure-`Nat` `O(d)`-depth divide-and-conquer sum of squares of `count` unsigned `192`-bit limbs! -/
def sumSqUnsigned192Direct (m192 : Nat) : Nat → Nat → Nat → Nat
  | _, 0, _ => 0
  | 0, _, u =>
      let x := u &&& m192
      x * x
  | d + 1, count, u =>
      let half := 1 <<< d
      if count <= half then
        sumSqUnsigned192Direct m192 d count u
      else
        withStrictNat u fun uS =>
        let halfBits := half * 192
        withStrictNat (uS &&& ((1 <<< halfBits) - 1)) fun uLo =>
        withStrictNat (uS >>> halfBits) fun uHi =>
        let s1 := sumSqUnsigned192Direct m192 d half uLo
        let s2 := sumSqUnsigned192Direct m192 d (count - half) uHi
        withStrictNat (s1 + s2) id

/-- Guarded pure-`Nat` SWAR `∑_{r=0}^{1471} (ceil(|diff_r| / 2^64) + radCoord64)^2`! -/
def sumSqCeilDiff192CPS {α : Type} (st : InnerPowerStage) (radCoord64 diffMod : Nat)
    (k : Bool → Nat → α) : α :=
  withStrictNat ((diffMod + st.bias192Full) &&& st.mask192Full) fun uDiff =>
  withStrictNat (swarAbsPackedStrict st.spec192 uDiff) fun absP =>
  withStrictBool (((uDiff &&& st.spec192.lowMaskK) == uDiff) &&
                  ((absP &&& st.spec192.capMaskK) == absP) &&
                  (radCoord64 < (1 <<< 60))) fun gOk =>
  withStrictNat ((((absP + st.rep1472_192_sfMinus1) >>> 64) &&& st.rep1472_192_mask120) +
                 st.rep1472_192_1 * radCoord64) fun d64P =>
  withStrictNat (sumSqUnsigned192Direct ((1 <<< 192) - 1) 11 1472 d64P) fun sq =>
  k gOk sq

/-- Run `count` inner frequency steps inside a single `InnerPowerStage` in pure-`Nat` strict SWAR! -/
def runInnerStageSteps (st : InnerPowerStage) (errE1 : Nat)
    (gEvRows gOdRows : List (Nat × Nat)) :
    Nat → Nat → List Nat → List Nat → List Nat → List Nat → InnerWaveState → InnerWaveState
  | 0, _, _, _, _, _, state => state
  | steps + 1, n, hevRem, hodRem, etaRem, colRem, state =>
      if !state.okAll then state
      else
        let sf := 1 <<< 64
        let m160 := (1 <<< 160) - 1
        let bias160 := 1 <<< 158
        withStrictNat ((state.curMod + st.biasL) &&& st.maskL) fun uAll =>
        swarSumAbsCPS st.specL uAll fun gOkL w1N =>
        withStrictNat (uAll >>> ((st.mBuf - 511) * 160)) fun uFromM511 =>
        withStrictNat (uFromM511 &&& ((1 <<< (511 * 160)) - 1)) fun uLo511 =>
        withStrictNat ((uFromM511 >>> (511 * 160)) &&& m160) fun c0U =>
        withStrictNat ((uFromM511 >>> (512 * 160)) &&& ((1 <<< (511 * 160)) - 1)) fun uHi511 =>
        let (_, g0P) := gEvRows.headD (0, 0)
        let (initPosEv, initNegEv, c0Abs) :=
          if c0U > bias160 then ((c0U - bias160) * g0P, 0, c0U - bias160)
          else if c0U < bias160 then (0, (bias160 - c0U) * g0P, bias160 - c0U)
          else (0, 0, 0)
        withStrictNat initPosEv fun initPosEv =>
        withStrictNat initNegEv fun initNegEv =>
        withStrictNat c0Abs fun c0Abs =>
        match contractModesNat m160 (1 <<< 159) 9 511 uHi511 uLo511
                (gEvRows.drop 1) (gOdRows.drop 1) with
        | .mk rPE vPE rNE vNE rPO vPO rNO vNO treeCS _ _ =>
          let finish192 (r v : Nat) : Nat := if v == 0 then 0 else v <<< (192 * r)
          withStrictNat (initPosEv + finish192 rPE vPE) fun posEv =>
          withStrictNat (initNegEv + finish192 rNE vNE) fun negEv =>
          withStrictNat (finish192 rPO vPO) fun posOd =>
          withStrictNat (finish192 rNO vNO) fun negOd =>
          withStrictNat (c0Abs + treeCS) fun sumAbsCS =>
          withStrictNat (expandAlt36To192 st (hevRem.headD 0)) fun tEvP =>
          withStrictNat (expandAlt36To192 st (hodRem.headD 0)) fun tOdP =>
          withStrictNat ((posEv + (st.mod192Full - (negEv &&& st.mask192Full)) +
            (st.mod192Full - tEvP)) &&& st.mask192Full) fun diffEvMod =>
          withStrictNat ((posOd + (st.mod192Full - (negOd &&& st.mask192Full)) +
            (st.mod192Full - tOdP)) &&& st.mask192Full) fun diffOdMod =>
          withStrictNat ((sumAbsCS * 65536 + sf - 1) >>> 64) fun radCoord64 =>
          sumSqCeilDiff192CPS st radCoord64 diffEvMod fun gDiffEv sqEv =>
          sumSqCeilDiff192CPS st radCoord64 diffOdMod fun gDiffOd sqOd =>
          withStrictNat (sqEv + sqOd) fun sqDisc64 =>
          let etaWit := etaRem.headD 0
          let okEta := (etaWit >= state.errCur + 1) &&
            (let budgetDisc := etaWit - state.errCur - 1; sqDisc64 <= budgetDisc * budgetDisc)
          withStrictNat (state.propAcc96 + 4 * etaWit * (colRem.headD 0)) fun propAcc' =>
          let finishStep (nextMod nextErr : Nat) (gOkTail : Bool) : InnerWaveState :=
            let state' : InnerWaveState := {
              curMod    := nextMod
              errCur    := nextErr
              propAcc96 := propAcc'
              okAll     := state.okAll && gOkL && gDiffEv && gDiffOd && gOkTail && okEta
            }
            withStrictInnerWaveState state' fun stS =>
              runInnerStageSteps st errE1 gEvRows gOdRows
                steps (n + 1) (hevRem.drop 1) (hodRem.drop 1) (etaRem.drop 1) (colRem.drop 1) stS
          if n < 632 then
            withStrictNat ((uAll + st.modP - st.biasL) &&& st.maskP) fun curP =>
            withStrictNat ((st.e1P * curP) &&& st.maskP) fun rawP =>
            withStrictNat ((rawP + st.biasP) &&& st.maskP) fun uP =>
            withStrictNat (uP &&& st.maskTail) fun uTLo =>
            withStrictNat (uP >>> ((160 + st.lBuf) * 160)) fun uTHi =>
            swarSumAbsCPS st.specTail uTLo fun gTLo tailLo =>
            swarSumAbsCPS st.specTail uTHi fun gTHi tailHi =>
            withStrictNat ((tailLo + tailHi + sf - 1) >>> 64) fun eTail =>
            withStrictNat ((uP >>> (160 * 160)) &&& st.maskL) fun centralU =>
            withStrictNat (((centralU + st.rHalfL) >>> 64) &&& st.kShiftL) fun nxtSh =>
            withStrictNat ((nxtSh + st.modL - st.bAfterL) &&& st.maskL) fun nxtM =>
            let eStep := eTail + (st.mBuf + 1)
            withStrictNat (state.errCur + ((w1N * errE1 + sf - 1) >>> 64) + eStep) fun nErr =>
            finishStep nxtM nErr (gTLo && gTHi)
          else
            finishStep state.curMod state.errCur true

/-- Precomputed `36`-bit binary split tree avoiding `373,000+` big-shift mask allocations. -/
inductive SplitTree36 where
  | leaf (m36 : Nat)
  | node (half halfBits loMask : Nat) (child : SplitTree36)

def mkSplitTree36 : Nat → SplitTree36
  | 0 => .leaf ((1 <<< 36) - 1)
  | d + 1 =>
      let child := mkSplitTree36 d
      let half := 1 <<< d
      let halfBits := half * 36
      withStrictNat ((1 <<< halfBits) - 1) fun loMask =>
      .node half halfBits loMask child

def sumSqPacked36Split : SplitTree36 → Nat → Nat → Nat
  | .leaf m36, count, u =>
      if count == 0 then 0
      else
        let (_, a) := decodeSlot36 (u &&& m36)
        a * a
  | .node half halfBits loMask child, count, u =>
      if count == 0 then 0
      else if count <= half then
        sumSqPacked36Split child count u
      else
        withStrictNat u fun uS =>
        withStrictNat (uS &&& loMask) fun lo =>
        withStrictNat (uS >>> halfBits) fun hi =>
        let s1 := sumSqPacked36Split child half lo
        let s2 := sumSqPacked36Split child (count - half) hi
        withStrictNat (s1 + s2) id

@[simp] theorem sumSqPacked36Split_eq (d count u : Nat) :
    sumSqPacked36Split (mkSplitTree36 d) count u =
      sumSqPacked36Direct ((1 <<< 36) - 1) d count u := by
  induction d generalizing count u with
  | zero =>
      simp [mkSplitTree36, sumSqPacked36Split, sumSqPacked36Direct]
  | succ d ih =>
      simp only [mkSplitTree36, withStrictNat_eq, sumSqPacked36Split, sumSqPacked36Direct]
      by_cases hc : (count == 0) = true
      · simp [hc]
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        by_cases hh : count <= (1 <<< d)
        · simp [hh, ih]
        · simp [hh, ih]

/-- Strict 4-bit nibble step for SWAR bit-slice squaring across all `1472` `80`-bit limbs. -/
def swarBitSlice4Sq : List (Nat × Nat × Nat × Nat) → Nat → Nat → Nat
  | [], _, acc => acc
  | (m3, m2, m1, m0) :: ms, u80, acc =>
      withStrictNat ((acc <<< 4) + ((u80 &&& m3) <<< 3) + ((u80 &&& m2) <<< 2) +
        ((u80 &&& m1) <<< 1) + (u80 &&& m0)) fun acc1 =>
      swarBitSlice4Sq ms u80 acc1

/-- Compute `(guardOk, ∑_{r=0}^{1471} x_r^2)` for a `36`-bit `+2^35`-biased row `u36` in `33` SWAR ops! -/
def swarSumSqRow36CPS {α : Type}
    (absSpec : SwarSumSpec) (cap33Mask : Nat) (exp36To80 : List (Nat × Nat × Nat))
    (one80 limbMask80 : Nat) (folds80 : List (Nat × Nat)) (u36 : Nat)
    (k : Bool → Nat → α) : α :=
  withStrictNat u36 fun uS =>
  withStrictNat (swarAbsPackedStrict absSpec uS) fun absP =>
  withStrictBool (((uS &&& absSpec.lowMaskK) == uS) && ((absP &&& cap33Mask) == absP)) fun gOk =>
  withStrictNat (applyStrideSteps exp36To80 absP) fun u80 =>
  let mkPlane (b : Nat) : Nat := (((u80 >>> b) &&& one80) * limbMask80)
  withStrictNat (mkPlane 32) fun m32 =>
  let rec buildQuads : Nat → List (Nat × Nat × Nat × Nat) → (List (Nat × Nat × Nat × Nat) → α) → α
    | 0, acc, kf => kf acc
    | j + 1, acc, kf =>
        let base := 7 - j
        let sh := 4 * base
        withStrictNat (mkPlane (sh + 3)) fun b3 =>
        withStrictNat (mkPlane (sh + 2)) fun b2 =>
        withStrictNat (mkPlane (sh + 1)) fun b1 =>
        withStrictNat (mkPlane sh) fun b0 =>
        buildQuads j ((b3, b2, b1, b0) :: acc) kf
  buildQuads 8 [] fun quads =>
  withStrictNat (swarBitSlice4Sq quads u80 (u80 &&& m32)) fun sq80 =>
  withStrictNat (swarFoldDownStrict folds80 sq80) fun sumSq =>
  k gOk sumSq

/-- Check `‖H_int[n]‖₂² ≤ 2^64` (and `|H_int[n, r]| < 2^33`) for a carrier table pair `(evRows, odRows)`
in `O(rows * log L)` SWAR operations (`< 35` kernel ops per row, zero per-limb WHNF bloat). -/
def checkInnerCarrierNorms (evRows odRows : List Nat) : Bool :=
  let maxNormSq := 1 <<< 64
  let absSpec := mkSwarSumSpecStrict 1472 36 35 0
  withStrictNat (repLimbMaskStrict 1472 36 ((1 <<< 33) - 1)) fun cap33Mask =>
  let exp36To80 := mkExpandStrideSteps 11 36 80
  withStrictNat (repLimbMaskStrict 1472 80 1) fun one80 =>
  withStrictNat ((1 <<< 80) - 1) fun limbMask80 =>
  let foldSpec80 := mkSwarSumSpecStrict 1472 80 78 11
  let rec go : List Nat → List Nat → Bool
    | [], [] => true
    | he :: hes, ho :: hos =>
        swarSumSqRow36CPS absSpec cap33Mask exp36To80 one80 limbMask80 foldSpec80.folds he fun gE sqE =>
        swarSumSqRow36CPS absSpec cap33Mask exp36To80 one80 limbMask80 foldSpec80.folds ho fun gO sqO =>
        if gE && gO && (sqE + sqO <= maxNormSq) then go hes hos else false
    | _, _ => false
  (evRows.length == odRows.length) && go evRows odRows

/-- Static bracket & row-0 header verification (without scanning all 633 rows in one theorem). -/
def verifyInnerStaticHeader : Bool :=
  let m62 := 1 <<< 62
  let m63 := 1 <<< 63
  let fac10 : Int := 3628800
  let p128_10 : Int := ((1 <<< 70 : Nat) : Int)
  let denTay : Int := p128_10 * fac10
  let tayNum : Int :=
    (List.range 11).foldl (fun (acc, term) j =>
      let acc' := acc + term
      let term' := if j < 10 then -(term / (128 * ((j + 1 : Nat) : Int))) else 0
      (acc', term')) (0, denTay) |>.1
  let e10_24 : Int := 1000000000000000000000000
  let lhsLo : Int := (innerExpNeg128Lo63 : Int) * denTay * e10_24
  let rhsLo : Int := (tayNum * e10_24 - denTay) * (m63 : Int)
  let lhsHi : Int := (tayNum * e10_24 + denTay) * (m63 : Int)
  let rhsHi : Int := (innerExpNeg128Hi63 : Int) * denTay * e10_24
  let okE0 := (m62 <= innerExpNeg128Lo63) && (innerExpNeg128Lo63 < innerExpNeg128Hi63) &&
              (innerExpNeg128Hi63 < m63) && (lhsLo <= rhsLo) && (lhsHi <= rhsHi)
  let rec checkInv : Nat → List (Nat × Nat × Nat) → Bool
    | _, [] => true
    | k, (lo, hi, sh) :: rest =>
        let twoSh := 1 <<< (2 * sh)
        let den := 64 * (k + 1)
        let ok := (m62 <= lo) && (hi == lo + 1) && (hi < m63) &&
                  (lo * lo * den <= twoSh) && (twoSh <= hi * hi * den)
        ok && checkInv (k + 1) rest
  let okInv := (innerInv8SqrtNorm.length == 2943) && checkInv 0 innerInv8SqrtNorm
  withStrictNat (repLimbMaskStrict 1472 36 (1 <<< 35)) fun zeroRow36 =>
  let okRow0 := (allInnerEvenRows36.length == 633) &&
                (allInnerOddRows36.length == 633) &&
                (allInnerEvenRows36.headD 0 == zeroRow36 + (1 <<< 32)) &&
                (allInnerOddRows36.headD 0 == zeroRow36)
  okE0 && okInv && okRow0 && (innerGaussWindowSpecs.length == 511)

/-- Build and certify a slice `[mStart .. mStart + count - 1]` of `64`-bit active-window Gaussian rows! -/
def buildCertifiedGaussSlice64CPS {α : Type} (mStart count : Nat)
    (kRet : Bool → List (Nat × Nat) → List (Nat × Nat) → α) : α :=
  let blocks := buildBlock16Factors
  let rec pairInv : List (Nat × Nat × Nat) → List ((Nat × Nat × Nat) × (Nat × Nat × Nat))
    | a :: b :: rest => (a, b) :: pairInv rest
    | [a] => [(a, (1 <<< 62, 1 <<< 62, 62))]
    | [] => []
  let invPairs := pairInv innerInv8SqrtNorm
  let rec stepBlocks : Nat → List ((Nat × Int) × (Nat × Int)) →
      Nat → Int → Nat → Int → Nat → Int → Nat → Int → StepBlock63Res
    | 0, _, _, _, _, _, mlo, slo, mhi, shi => .mk mlo slo mhi shi
    | rem + 1, ((bloM, bloS), (bhiM, bhiS)) :: bs, m16Lo, s16Lo, m16Hi, s16Hi, mlo, slo, mhi, shi =>
        match mul63LoStrict mlo slo m16Lo s16Lo with
        | .mk nlo1 nslo1 =>
          match mul63LoStrict nlo1 nslo1 bloM bloS with
          | .mk nlo2 nslo2 =>
            match mul63HiStrict mhi shi m16Hi s16Hi with
            | .mk nhi1 nshi1 =>
              match mul63HiStrict nhi1 nshi1 bhiM bhiS with
              | .mk nhi2 nshi2 =>
                stepBlocks rem bs m16Lo s16Lo m16Hi s16Hi nlo2 nslo2 nhi2 nshi2
    | _, [], _, _, _, _, mlo, slo, mhi, shi => .mk mlo slo mhi shi
  let rec runActiveWindow : Nat → Nat → Nat → Int →
      List ((Nat × Nat × Nat) × (Nat × Nat × Nat)) →
      Nat → Int → Nat → Int → List Nat → List Nat → Bool → ActiveWinRes
    | 0, _, _, _, _, _, _, mhi, shi, evRev, odRev, okAcc =>
        .mk okAcc evRev.reverse odRev.reverse mhi shi
    | rem + 1, rCur, mn, ms, ((ilo0, ihi0, ish0), (ilo1, ihi1, ish1)) :: pRest,
      mlo, slo, mhi, shi, evRev, odRev, okAcc =>
        let glo0 := toSf64Lo mlo slo
        let ghi0 := toSf64Hi mhi shi
        let mid0 := (glo0 + ghi0) >>> 1
        let rad0 := if ghi0 - mid0 >= mid0 - glo0 then ghi0 - mid0 else mid0 - glo0
        match mul63LoStrict mlo slo mn ms with
        | .mk mloA sloA =>
          match mul63LoStrict mloA sloA ilo0 (ish0 : Int) with
          | .mk mlo1 slo1 =>
            match mul63HiStrict mhi shi mn ms with
            | .mk mhiA shiA =>
              match mul63HiStrict mhiA shiA ihi0 (ish0 : Int) with
              | .mk mhi1 shi1 =>
                let glo1 := toSf64Lo mlo1 slo1
                let ghi1 := toSf64Hi mhi1 shi1
                let mid1 := (glo1 + ghi1) >>> 1
                let rad1 := if ghi1 - mid1 >= mid1 - glo1 then ghi1 - mid1 else mid1 - glo1
                let okHere := okAcc && (rad0 <= 65535) && (rad1 <= 65535)
                if rCur + 1 < 1472 then
                  match mul63LoStrict mlo1 slo1 mn ms with
                  | .mk mloB sloB =>
                    match mul63LoStrict mloB sloB ilo1 (ish1 : Int) with
                    | .mk nlo2 nslo2 =>
                      match mul63HiStrict mhi1 shi1 mn ms with
                      | .mk mhiB shiB =>
                        match mul63HiStrict mhiB shiB ihi1 (ish1 : Int) with
                        | .mk nhi2 nshi2 =>
                          withStrictNat mid0 fun mid0S =>
                          withStrictNat mid1 fun mid1S =>
                          runActiveWindow rem (rCur + 1) mn ms pRest nlo2 nslo2 nhi2 nshi2
                            (mid0S :: evRev) (mid1S :: odRev) okHere
                else
                  withStrictNat mid0 fun mid0S =>
                  withStrictNat mid1 fun mid1S =>
                  .mk okHere (mid0S :: evRev).reverse (mid1S :: odRev).reverse mhi1 shi1
    | _, _, _, _, [], _, _, mhi, shi, evRev, odRev, okAcc =>
        .mk okAcc evRev.reverse odRev.reverse mhi shi
  let rec loopModes : Nat → List (Nat × Nat) → Bool → List (Nat × Nat) → List (Nat × Nat) → α
    | _, [], okAll, evAccRev, odAccRev =>
        withStrictPairList evAccRev.reverse fun gEvS =>
        withStrictPairList odAccRev.reverse fun gOdS =>
        kRet okAll gEvS gOdS
    | m, (bLo, rHi) :: wRest, okAll, evAccRev, odAccRev =>
        let (mn, ms) := normSmallMode63 m
        match pow63LoStrict 24 mn ms 16 (1 <<< 62) 62 with
        | .mk m16Lo s16Lo =>
          match pow63HiStrict 24 mn ms 16 (1 <<< 62) 62 with
          | .mk m16Hi s16Hi =>
            match pow63LoStrict 24 innerExpNeg128Lo63 63 (m * m) (1 <<< 62) 62 with
            | .mk iLoM iLoS =>
              match pow63HiStrict 24 innerExpNeg128Hi63 63 (m * m) (1 <<< 62) 62 with
              | .mk iHiM iHiS =>
                match stepBlocks bLo blocks m16Lo s16Lo m16Hi s16Hi iLoM iLoS iHiM iHiS with
                | .mk wLoM wLoS wHiM wHiS =>
                  let rLo := 8 * bLo
                  let okLeft := (bLo <= 183) && (rLo < rHi) && (rHi <= 1472) &&
                    (if bLo == 0 then true
                     else (64 * 16 * bLo <= m * m) && (toSf64Hi wHiM wHiS <= 1))
                  let countR := rHi - rLo
                  match runActiveWindow countR rLo mn ms (invPairs.drop rLo) wLoM wLoS wHiM wHiS [] [] true with
                  | .mk okMid evVals odVals endHiM endHiS =>
                    let okRight :=
                      if rHi == 1472 then true
                      else (m * m <= 64 * (2 * rHi + 1)) && (toSf64Hi endHiM endHiS <= 1)
                    withStrictNat (packSlotsTree 68 12 evVals) fun evPack68 =>
                    withStrictNat (packSlotsTree 68 12 odVals) fun odPack68 =>
                    withStrictBool (okAll && okLeft && okMid && okRight) fun okNext =>
                    loopModes (m + 1) wRest okNext ((rLo, evPack68) :: evAccRev) ((rLo, odPack68) :: odAccRev)
  let slice := (innerGaussWindowSpecs.drop (mStart - 1)).take count
  loopModes mStart slice (slice.length == count) [] []

/-- Expand `68`-bit active-window rows (`mid ≤ 2^64 < 2^68`, `count ≤ 1472 < 2^11`) to `192`-bit rows in `11` butterfly steps. -/
def expandGaussRows68To192 (rows68 : List (Nat × Nat)) : List (Nat × Nat) :=
  let exp68To192 := mkExpandStrideSteps 11 68 192
  let rec go : List (Nat × Nat) → List (Nat × Nat) → List (Nat × Nat)
    | [], acc => withStrictPairList acc.reverse id
    | (rLo, p68) :: rs, acc =>
        withStrictNat (applyStrideSteps exp68To192 p68) fun p192 =>
        go rs ((rLo, p192) :: acc)
  go rows68 []

end TruthMines.RealGrothendieckConstant
