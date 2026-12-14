module

/-!
# Pure-Kernel Fixed-Point Interval Evaluator and Certificate Checker (`CertCore`)

Zero-Mathlib pure Lean 4 fixed-point interval arithmetic (`SC = 2 ^ 36`), self-certifying
integer square roots (`clampSqrtLo` and `certSqrtHi`), algebraic circle-arc linear bounds
(`arcDotHi`), 8D outer/inner domain evaluators (`evalOuter`, `evalInnerYEmpty`, `evalInnerCs3`),
and 256-bit word-packed byte-stream recursive certificate checker (`checkShard`) for
`q = 101 / 200`, `r = 139 / 200`.

Designed for pure Lean kernel reduction (`decide +kernel`, zero `native_decide`).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.TuranPowerSum

/-- Fixed-point scale `2 ^ 36 = 68719476736`. -/
def SC : Int := 68719476736

/-- Floor integer division `⌊a / b⌋` for `b > 0` (Lean `Int.ediv`). -/
def fdiv (a b : Int) : Int := a / b

/-- Ceiling integer division `⌈a / b⌉` for `b > 0`. -/
def cdiv (a b : Int) : Int := -((-a) / b)

def min4 (a b c d : Int) : Int := min (min a b) (min c d)

def max4 (a b c d : Int) : Int := max (max a b) (max c d)

/-- Closed fixed-point interval `[lo / SC, hi / SC]`. -/
structure Iv where
  lo : Int
  hi : Int
  deriving DecidableEq, Repr

namespace Iv

def const (num den : Int) : Iv :=
  ⟨fdiv (num * SC) den, cdiv (num * SC) den⟩

def pt (v : Int) : Iv := ⟨v, v⟩

def add (a b : Iv) : Iv := ⟨a.lo + b.lo, a.hi + b.hi⟩

def sub (a b : Iv) : Iv := ⟨a.lo - b.hi, a.hi - b.lo⟩

def neg (a : Iv) : Iv := ⟨-a.hi, -a.lo⟩

def scaleInt (a : Iv) (k : Int) : Iv :=
  if 0 ≤ k then ⟨a.lo * k, a.hi * k⟩ else ⟨a.hi * k, a.lo * k⟩

def mul (a b : Iv) : Iv :=
  let p1 := a.lo * b.lo
  let p2 := a.lo * b.hi
  let p3 := a.hi * b.lo
  let p4 := a.hi * b.hi
  ⟨fdiv (min4 p1 p2 p3 p4) SC, cdiv (max4 p1 p2 p3 p4) SC⟩

def sq (a : Iv) : Iv :=
  if 0 ≤ a.lo then
    ⟨fdiv (a.lo * a.lo) SC, cdiv (a.hi * a.hi) SC⟩
  else if a.hi ≤ 0 then
    ⟨fdiv (a.hi * a.hi) SC, cdiv (a.lo * a.lo) SC⟩
  else
    let m := max (-a.lo) a.hi
    ⟨0, cdiv (m * m) SC⟩

def divPos (a b : Iv) : Iv :=
  let lo := if 0 ≤ a.lo then fdiv (a.lo * SC) b.hi else fdiv (a.lo * SC) b.lo
  let hi := if 0 ≤ a.hi then cdiv (a.hi * SC) b.lo else cdiv (a.hi * SC) b.hi
  ⟨lo, hi⟩

def clampNN (a : Iv) : Iv := ⟨max 0 a.lo, max 0 a.hi⟩

end Iv

def cmul (aRe aIm bRe bIm : Iv) : Iv × Iv :=
  (Iv.sub (Iv.mul aRe bRe) (Iv.mul aIm bIm),
   Iv.add (Iv.mul aRe bIm) (Iv.mul aIm bRe))

/-! ### Self-Certifying Integer Square Roots -/

def initSqrtGuess (u : Nat) : Nat :=
  if u ≥ 281474976710656 then
    if u ≥ 4722366482869645213696 then
      if u ≥ 19342813113834066795298816 then
        if u ≥ 4951760157141521099596496896 then
          if u ≥ 79228162514264337593543950336 then 562949953421312 else 140737488355328
        else
          if u ≥ 309485009821345068724781056 then 35184372088832 else 8796093022208
      else
        if u ≥ 75557863725914323419136 then
          if u ≥ 1208925819614629174706176 then 2199023255552 else 549755813888
        else
          137438953472
    else
      if u ≥ 1152921504606846976 then
        if u ≥ 18446744073709551616 then
          if u ≥ 295147905179352825856 then 34359738368 else 8589934592
        else
          2147483648
      else
        if u ≥ 4503599627370496 then
          if u ≥ 72057594037927936 then 536870912 else 134217728
        else
          33554432
  else
    if u ≥ 16777216 then
      if u ≥ 68719476736 then
        if u ≥ 1099511627776 then
          if u ≥ 17592186044416 then 8388608 else 2097152
        else
          524288
      else
        if u ≥ 268435456 then
          if u ≥ 4294967296 then 131072 else 32768
        else
          8192
    else
      if u ≥ 4096 then
        if u ≥ 65536 then
          if u ≥ 1048576 then 2048 else 512
        else
          128
      else
        if u ≥ 16 then
          if u ≥ 256 then 32 else 8
        else
          2

def approxSqrt (n : Int) : Int :=
  if n ≤ 0 then 0
  else
    let u := n.toNat
    let g0 := initSqrtGuess u
    let g1 := (g0 + u / g0) / 2
    let g2 := (g1 + u / g1) / 2
    let g3 := (g2 + u / g2) / 2
    let g4 := (g3 + u / g3) / 2
    let g5 := (g4 + u / g4) / 2
    Int.ofNat g5

/-- Total self-certifying integer square-root lower bound: `0 ≤ r` and `(0 ≤ n → r * r ≤ n)`. -/
def clampSqrtLo (n g : Int) : Int :=
  if n ≤ 0 then 0
  else if 0 ≤ g ∧ g * g ≤ n then g
  else if 1 ≤ g ∧ (g - 1) * (g - 1) ≤ n then g - 1
  else 0

/-- Total self-certifying integer square-root upper bound: `0 ≤ r` and `n ≤ r * r`. -/
def certSqrtHi (n g : Int) : Int :=
  if n ≤ 0 then 0
  else if 0 ≤ g - 1 ∧ n ≤ (g - 1) * (g - 1) then g - 1
  else if 0 ≤ g ∧ n ≤ g * g then g
  else if 0 ≤ g + 1 ∧ n ≤ (g + 1) * (g + 1) then g + 1
  else n

def isqrtLo (n : Int) : Int := clampSqrtLo n (approxSqrt n)

def isqrtHi (n : Int) : Int := certSqrtHi n (approxSqrt n)

def ivSqrtNN (a : Iv) : Iv :=
  ⟨if 0 < a.lo then isqrtLo (a.lo * SC) else 0,
   if 0 < a.hi then isqrtHi (a.hi * SC) else 0⟩

/-! ### Circle-Arc Linear Upper Bound (`arcDotHi`) -/

def arcOneSideHi (br t0 t1 bi : Int) : Int :=
  let x0Lo := isqrtLo (max 0 (SC * SC - t0 * t0))
  let x0Hi := isqrtHi (max 0 (SC * SC - t0 * t0))
  let x1Lo := isqrtLo (max 0 (SC * SC - t1 * t1))
  let x1Hi := isqrtHi (max 0 (SC * SC - t1 * t1))
  let fHi (xLo xHi t : Int) : Int :=
    let tTerm := cdiv (-bi * t) SC
    let xTerm := if 0 ≤ br then cdiv (br * xHi) SC else cdiv (br * xLo) SC
    xTerm + tTerm
  if br ≤ 0 then
    max (fHi x0Lo x0Hi t0) (fHi x1Lo x1Hi t1)
  else
    let g0Lo := br * t0 + (if 0 ≤ bi then bi * x0Lo else bi * x0Hi)
    if 0 ≤ g0Lo ∧ 0 < x0Lo then
      fHi x0Lo x0Hi t0
    else
      let g1Hi := br * t1 + (if 0 ≤ bi then bi * x1Hi else bi * x1Lo)
      if g1Hi ≤ 0 ∧ 0 < x1Lo then
        fHi x1Lo x1Hi t1
      else
        isqrtHi (br * br + bi * bi)

def arcDotHi (ByRe ByIm tIv : Iv) : Int :=
  let br := ByRe.hi
  let tLo := max (-SC) tIv.lo
  let tHi := min SC tIv.hi
  if tHi ≤ 0 then
    if tLo < 0 then arcOneSideHi br tLo tHi ByIm.hi
    else br
  else
    if tLo < 0 then
      max (arcOneSideHi br tLo 0 ByIm.hi) (arcOneSideHi br 0 tHi ByIm.lo)
    else
      arcOneSideHi br tLo tHi ByIm.lo

/-! ### Precomputed Rational Constants and Multi-Band AM-GM Envelopes -/

structure Amgm1Entry where
  mug : Int
  nug : Int
  m3 : Int
  phi0 : Int
  dphi1 : Int
  dphi2 : Int
  dphi3 : Int
  kapDiv2M3 : Int
  deriving DecidableEq, Repr

structure Amgm2Entry where
  mug : Int
  nug : Int
  phi0 : Int
  dphi1 : Int
  dphi2 : Int
  deriving DecidableEq, Repr

structure EvalCtx where
  qIv : Iv
  q2Iv : Iv
  omqIv : Iv
  rIv : Iv
  r2Iv : Iv
  omrIv : Iv
  omr2Iv : Iv
  rPlusInvr : Iv
  invRIv : Iv
  xiIv : Iv
  kapIv : Iv
  cIv : Iv
  tMaxIv : Iv
  c100_61 : Iv
  c397_65 : Iv
  c3_2 : Iv
  c60_13 : Iv
  omTh1Hi0 : Int
  omTh1Hi1 : Int
  omTh1Hi2 : Int
  omTh2Hi0 : Int
  omTh2Hi1 : Int
  cm2Iv : Iv
  bm2Iv : Iv
  termXHi : Int
  coefSBHi : Int
  amgm1 : List Amgm1Entry
  amgm2 : List Amgm2Entry
  deriving DecidableEq, Repr

def mkAmgm1Entry (minM xiHi kapLo mug nug : Int) : Amgm1Entry :=
  let m0 := max minM (cdiv (3 * SC) (mug * 2 + nug * 3))
  let p0 := cdiv (xiHi * SC) m0 + cdiv m0 2
  let m1 := max m0 (cdiv (17 * SC) (mug * 3 + nug * 17))
  let p1 := max p0 (cdiv (xiHi * SC) m1 + cdiv m1 2)
  let m2 := max m1 (cdiv (19 * SC) (mug * 1 + nug * 19))
  let p2 := max p1 (cdiv (xiHi * SC) m2 + cdiv m2 2)
  let m3 := max m2 (cdiv (1 * SC) (mug * 0 + nug * 1))
  let p3 := max p2 (cdiv (xiHi * SC) m3 + cdiv m3 2)
  { mug := mug
    nug := nug
    m3 := m3
    phi0 := p0
    dphi1 := p1 - p0
    dphi2 := p2 - p1
    dphi3 := p3 - p2
    kapDiv2M3 := fdiv (kapLo * SC) (2 * m3) }

def mkAmgm2Entry (minM xiHi mug nug : Int) : Amgm2Entry :=
  let m0 := max minM (cdiv (13 * 13 * SC) (20 * (mug * 7 + nug * 13)))
  let p0 := cdiv (xiHi * SC) m0 + cdiv m0 2
  let m1 := max m0 (cdiv (22 * 22 * SC) (25 * (mug * 3 + nug * 22)))
  let p1 := max p0 (cdiv (xiHi * SC) m1 + cdiv m1 2)
  let m2 := max m1 (cdiv (1 * 1 * SC) (1 * (mug * 0 + nug * 1)))
  let p2 := max p1 (cdiv (xiHi * SC) m2 + cdiv m2 2)
  { mug := mug
    nug := nug
    phi0 := p0
    dphi1 := p1 - p0
    dphi2 := p2 - p1 }

def mkEvalCtx : EvalCtx :=
  let qNum : Int := 101
  let qDen : Int := 200
  let rNum : Int := 139
  let rDen : Int := 200
  let qIv := Iv.const qNum qDen
  let q2Iv := Iv.const (qNum * qNum) (qDen * qDen)
  let omqIv := Iv.const (qDen - qNum) qDen
  let rIv := Iv.const rNum rDen
  let r2Iv := Iv.const (rNum * rNum) (rDen * rDen)
  let omrIv := Iv.const (rDen - rNum) rDen
  let omr2Iv := Iv.const (rDen * rDen - rNum * rNum) (rDen * rDen)
  let rPlusInvr := Iv.const (rNum * rNum + rDen * rDen) (rNum * rDen)
  let invRIv := Iv.const rDen rNum
  let rDen2 := rDen * rDen
  let rDen4 := rDen2 * rDen2
  let qNum2 := qNum * qNum
  let qDen2 := qDen * qDen
  let rNum2 := rNum * rNum
  let xiNum := qNum2 * rDen4 - qDen2 * rNum2 * (rDen2 - rNum2)
  let xiDen := 2 * qDen2 * rNum2 * rDen2
  let xiIv := Iv.const xiNum xiDen
  let kapNum := qNum2 * rDen * (rDen + rNum)
  let kapDen := qDen2 * rNum2
  let kapIv := Iv.const kapNum kapDen
  let cIv := Iv.const 193 200
  let tMaxIv := Iv.const 1839 250000
  let minM := (ivSqrtNN (Iv.mul (Iv.pt (2 * SC)) xiIv)).hi
  let mugs1 : List Int := [0, 2, 6, 16, 36]
  let nugs1 : List Int := [1, 3, 8, 18]
  let amgm1 := mugs1.flatMap (fun mug =>
    nugs1.map (fun nug => mkAmgm1Entry minM xiIv.hi kapIv.lo mug nug))
  let mugs2 : List Int := [0, 2, 8, 20]
  let nugs2 : List Int := [1, 4, 10]
  let amgm2 := mugs2.flatMap (fun mug =>
    nugs2.map (fun nug => mkAmgm2Entry minM xiIv.hi mug nug))
  let cm2Iv := Iv.const (2 * rDen2) (2 * rDen2 + rNum2)
  let bm2Iv := Iv.const rNum2 (2 * rDen2 + rNum2)
  let RbaseIv := Iv.const (rDen2 + rNum2) rDen2
  let c1gIv := Iv.const 1 6
  let c0gIv := Iv.add (Iv.add (Iv.sub (Iv.mul RbaseIv c1gIv) (Iv.pt SC)) (Iv.const 25 36))
    (Iv.const qNum2 (4 * qDen2))
  let coefXIv := Iv.divPos c0gIv RbaseIv
  let coefSBIv := Iv.sub c1gIv coefXIv
  { qIv := qIv
    q2Iv := q2Iv
    omqIv := omqIv
    rIv := rIv
    r2Iv := r2Iv
    omrIv := omrIv
    omr2Iv := omr2Iv
    rPlusInvr := rPlusInvr
    invRIv := invRIv
    xiIv := xiIv
    kapIv := kapIv
    cIv := cIv
    tMaxIv := tMaxIv
    c100_61 := Iv.const 100 61
    c397_65 := Iv.const 397 65
    c3_2 := Iv.const 3 2
    c60_13 := Iv.const 60 13
    omTh1Hi0 := (Iv.const 2 5).hi
    omTh1Hi1 := (Iv.const 3 20).hi
    omTh1Hi2 := (Iv.const 1 20).hi
    omTh2Hi0 := (Iv.const 7 20).hi
    omTh2Hi1 := (Iv.const 3 25).hi
    cm2Iv := cm2Iv
    bm2Iv := bm2Iv
    termXHi := cdiv (5 * coefXIv.hi) 3
    coefSBHi := coefSBIv.hi
    amgm1 := amgm1
    amgm2 := amgm2 }

/-! ### Outer 4D Domain Evaluator (`evalOuter`) -/

structure OData where
  sIv : Iv
  rsIv : Iv
  pIv : Iv
  sqrtPIv : Iv
  omr2S : Iv
  rBigIv : Iv
  hRootLo : Int
  rhsYHi : Int
  m2Hi : Int
  vSqLo : Int
  rgRatioHi : Int
  epsVmHi : Int
  rvLo : Int
  lHi : Int
  k1sHi : Int
  b1uBaseHi : Int
  b1sBaseHi : Int
  r2SD : Iv
  r2VD : Iv
  deriving DecidableEq, Repr

inductive OuterRes where
  | pruned
  | failed
  | ok (odata : OData)
  deriving DecidableEq, Repr

def foldAmgm1 (base dVeffHi emDvHi vh mVs1 mVs2 mVs3 dVshLo : Int) :
    List Amgm1Entry → Int → Int
  | [], best => best
  | e :: es, best =>
      let val := base + e.mug * dVeffHi + e.nug * emDvHi + cdiv (e.phi0 * vh) SC +
        cdiv (e.dphi1 * mVs1) SC + cdiv (e.dphi2 * mVs2) SC + cdiv (e.dphi3 * mVs3) SC -
        fdiv (e.kapDiv2M3 * dVshLo) SC
      foldAmgm1 base dVeffHi emDvHi vh mVs1 mVs2 mVs3 dVshLo es (if val < best then val else best)

def getBstarHi (ctx : EvalCtx) (tIv sIv dVIv dVeffIv emDvIv : Iv) (invkHi vh : Int) :
    Int × Int :=
  let dVshLo := max 0 (dVIv.lo - cdiv (tIv.hi * invkHi) SC)
  let remNHi := max 0 (cdiv (2 * ctx.xiIv.hi * vh) SC + 2 * emDvIv.hi -
    fdiv (ctx.kapIv.lo * dVshLo) SC)
  let base := cdiv (ctx.rIv.hi * invkHi) SC
  let csHi := base + isqrtHi (cdiv (vh * remNHi) SC * SC)
  let mVs1 := min vh (cdiv (ctx.omTh1Hi0 * sIv.hi) SC)
  let mVs2 := min vh (cdiv (ctx.omTh1Hi1 * sIv.hi) SC)
  let mVs3 := min vh (cdiv (ctx.omTh1Hi2 * sIv.hi) SC)
  let bstHi := foldAmgm1 base dVeffIv.hi emDvIv.hi vh mVs1 mVs2 mVs3 dVshLo ctx.amgm1 csHi
  (bstHi, remNHi)

def refineVRoot (ctx : EvalCtx) (tIv sIv dVIv dVeffIv emDvIv : Iv) (invkHi : Int) :
    Nat → Int → Int → Int × Int
  | 0, vlo, vhi => (vlo, vhi)
  | k + 1, vlo, vhi =>
      let (bh, _) := getBstarHi ctx tIv sIv dVIv dVeffIv emDvIv invkHi vhi
      let numLo := SC + fdiv (dVIv.lo * SC) ctx.rIv.hi - bh
      let numHi := SC + cdiv (dVIv.hi * SC) ctx.rIv.lo + bh
      let vlo' := max vlo (fdiv (numLo * SC) ctx.rPlusInvr.hi)
      let vhi' := min vhi (cdiv (numHi * SC) ctx.rPlusInvr.lo)
      refineVRoot ctx tIv sIv dVIv dVeffIv emDvIv invkHi k vlo' vhi'

def foldAmgm2 (base dVeffHi emDvHi v1Hi mVs1 mVs2 : Int) :
    List Amgm2Entry → Int → Int
  | [], best => best
  | e :: es, best =>
      let val := base + e.mug * dVeffHi + e.nug * emDvHi + cdiv (e.phi0 * v1Hi) SC +
        cdiv (e.dphi1 * mVs1) SC + cdiv (e.dphi2 * mVs2) SC
      foldAmgm2 base dVeffHi emDvHi v1Hi mVs1 mVs2 es (if val < best then val else best)

def getB2Hi (ctx : EvalCtx) (sIv dVeffIv emDvIv : Iv) (svHi invkHi v1Hi : Int) : Int :=
  let base := cdiv (cdiv (ctx.rIv.hi * svHi) SC * invkHi) SC
  let csHi := base + isqrtHi (cdiv (v1Hi * (cdiv (2 * ctx.xiIv.hi * v1Hi) SC + 2 * emDvIv.hi)) SC * SC)
  let mVs1 := min v1Hi (cdiv (ctx.omTh2Hi0 * sIv.hi) SC)
  let mVs2 := min v1Hi (cdiv (ctx.omTh2Hi1 * sIv.hi) SC)
  foldAmgm2 base dVeffIv.hi emDvIv.hi v1Hi mVs1 mVs2 ctx.amgm2 csHi

def evalOuter (ctx : EvalCtx) (uIv wIv rhoIv vRawIv : Iv) : OuterRes :=
  let tIv := Iv.mul uIv ctx.tMaxIv
  let sIv := Iv.add ctx.rIv tIv
  let rsIv := Iv.mul ctx.rIv sIv
  let omr2S2 := Iv.mul ctx.omr2Iv (Iv.sq sIv)
  if ctx.q2Iv.hi < omr2S2.lo then
    .pruned
  else
    let pIv := Iv.clampNN (Iv.sub ctx.q2Iv omr2S2)
    let sqrtPIv := ivSqrtNN pIv
    let eIv := Iv.mul wIv tIv
    let dVeffIv := Iv.mul rhoIv eIv
    let omRhoIv := Iv.sub (Iv.pt SC) rhoIv
    let emDvIv := Iv.mul omRhoIv eIv
    let dVIv := Iv.mul (Iv.sub (Iv.pt SC) (Iv.mul wIv omRhoIv)) tIv
    let omWIv := Iv.sub (Iv.pt SC) wIv
    let invkCHi := (Iv.add (Iv.divPos (Iv.mul omWIv tIv) ctx.omrIv)
      (Iv.mul ctx.c100_61 eIv)).hi
    let denomSubLo := SC - (Iv.mul ctx.c397_65 eIv).hi
    let invkHi :=
      if 0 < denomSubLo then
        let numSubHi := (Iv.add (Iv.add (Iv.divPos (Iv.mul omWIv tIv) ctx.omrIv)
          (Iv.mul (Iv.mul ctx.c3_2 ctx.rIv) tIv)) (Iv.mul ctx.c60_13 dVeffIv)).hi
        let qUpHi := cdiv (numSubHi * SC) denomSubLo
        let x43Hi := cdiv (4 * qUpHi) 3
        let invkSubHi := cdiv (x43Hi * isqrtHi (x43Hi * SC)) SC
        min invkCHi invkSubHi
      else
        invkCHi
    let (vRootLo, vRootHi) := refineVRoot ctx tIv sIv dVIv dVeffIv emDvIv invkHi 5 0 sIv.hi
    let vLo := max vRawIv.lo vRootLo
    let vHi := min vRawIv.hi vRootHi
    if vLo > vHi then
      .pruned
    else
      let vIv : Iv := ⟨vLo, vHi⟩
      if vIv.lo ≤ 0 then
        .failed
      else
        let (bstHi, remNHi) := getBstarHi ctx tIv sIv dVIv dVeffIv emDvIv invkHi vIv.hi
        let tauIv := Iv.sub (Iv.add (Iv.pt SC) (Iv.divPos dVIv ctx.rIv))
          (Iv.mul ctx.rPlusInvr vIv)
        if tauIv.lo > bstHi ∨ tauIv.hi < -bstHi then
          .pruned
        else
          let sInvkHi := cdiv (sIv.hi * invkHi) SC
          let vmLo := vIv.lo - sInvkHi
          let denomC1s := Iv.sub (Iv.add ctx.rIv dVIv) vIv
          let gamIv := Iv.sub (Iv.divPos (Iv.add (Iv.pt SC) (Iv.divPos dVIv ctx.rIv)) vIv)
            ctx.invRIv
          if denomC1s.lo ≤ 0 ∨ vmLo ≤ 0 ∨ gamIv.lo ≤ 0 then
            .failed
          else
            let rBigIv := Iv.divPos sIv vIv
            let m1ExactIv := Iv.divPos denomC1s ctx.rIv
            let m1Lo := max 0 (max m1ExactIv.lo (fdiv (ctx.rIv.lo * vIv.lo) SC - bstHi))
            let m1Hi := min m1ExactIv.hi (cdiv (ctx.rIv.hi * vIv.hi) SC + bstHi)
            let dV1Hi := min (cdiv tIv.hi 2) dVIv.hi
            let m2Lo0 := fdiv (m1Lo * m1Lo) SC
            let svHi := max 0 (sIv.hi - vIv.lo)
            let v1Hi1 := cdiv (ctx.rIv.hi * (SC - m2Lo0)) (2 * SC) + dV1Hi
            let b2Hi1 := getB2Hi ctx sIv dVeffIv emDvIv svHi invkHi v1Hi1
            let m2Lo1 := max m2Lo0 (fdiv (ctx.bm2Iv.lo * (SC - invkHi)) SC -
              cdiv (ctx.cm2Iv.hi * b2Hi1) SC)
            let v1Hi2 := cdiv (ctx.rIv.hi * (SC - m2Lo1)) (2 * SC) + dV1Hi
            let b2Hi2 := getB2Hi ctx sIv dVeffIv emDvIv svHi invkHi v1Hi2
            let m2Hi := min m1Hi (ctx.bm2Iv.hi +
              cdiv (ctx.cm2Iv.hi * (cdiv (ctx.rIv.hi * dV1Hi) SC + b2Hi2)) SC)
            let vEffHi := cdiv (5 * vIv.hi) 3
            let bWHi := isqrtHi (cdiv (2 * vEffHi *
              (cdiv (ctx.xiIv.hi * vEffHi) SC + dVeffIv.hi)) SC * SC)
            let termEHi := cdiv (ctx.coefSBHi *
              (dVeffIv.hi + cdiv (ctx.rIv.hi * bWHi) SC)) vIv.lo
            let hRootLo := max ctx.cIv.lo (SC - (ctx.termXHi + termEHi))
            if hRootLo > SC then
              .pruned
            else
              let rgRatioHi := (Iv.divPos ctx.rIv gamIv).hi
              let lHi := cdiv (cdiv ((rsIv.hi + sqrtPIv.hi) * invkHi) SC * SC) vIv.lo
              let rsInvkIv : Iv := ⟨0, cdiv (rsIv.hi * invkHi) SC⟩
              let pythSubLo := fdiv ((Iv.sq (Iv.add tauIv rsInvkIv)).lo * SC) vIv.hi
              let remNumHi := max 0 (remNHi - pythSubLo)
              let remVarHi := cdiv (remNumHi * SC) vIv.lo
              let k1sHi := cdiv (isqrtHi (remVarHi * SC) * SC) gamIv.lo
              let rvLo := (Iv.mul ctx.rIv vIv).lo
              let b1uBaseHi := cdiv (cdiv (ctx.qIv.hi * bstHi) SC * SC) rvLo
              let epsVmHi := cdiv (sInvkHi * SC) vIv.lo
              let b1sBaseHi := cdiv (epsVmHi * ctx.qIv.hi) SC
              let rhsYHi := ctx.qIv.hi + cdiv (cdiv (ctx.omqIv.hi * rBigIv.hi) SC * invkHi) SC
              let r2SD := Iv.mul ctx.r2Iv (Iv.divPos sIv denomC1s)
              let r2VD := Iv.mul ctx.r2Iv (Iv.divPos vIv denomC1s)
              let omr2S := Iv.mul ctx.omr2Iv sIv
              let vSqLo := (Iv.sq vIv).lo
              .ok {
                sIv := sIv, rsIv := rsIv, pIv := pIv, sqrtPIv := sqrtPIv, omr2S := omr2S,
                rBigIv := rBigIv, hRootLo := hRootLo, rhsYHi := rhsYHi, m2Hi := m2Hi,
                vSqLo := vSqLo, rgRatioHi := rgRatioHi, epsVmHi := epsVmHi, rvLo := rvLo,
                lHi := lHi, k1sHi := k1sHi, b1uBaseHi := b1uBaseHi, b1sBaseHi := b1sBaseHi,
                r2SD := r2SD, r2VD := r2VD }

/-! ### Inner 4D Domain Evaluators (`evalInnerYEmpty` and `evalInnerCs3`) -/

def evalInnerYEmpty (odata : OData) (hRawIv yRawIv : Iv) : Bool :=
  let hLo := max hRawIv.lo odata.hRootLo
  let hHi := min hRawIv.hi SC
  if hLo > hHi then true
  else
    let hIv : Iv := ⟨hLo, hHi⟩
    let hSqLo := (Iv.sq hIv).lo
    let rSqLo := (Iv.sq odata.rBigIv).lo
    let numReyLo := 4 * hSqLo + rSqLo - cdiv (odata.rhsYHi * odata.rhsYHi) SC
    if numReyLo ≤ 0 then false
    else
      let denReyHi := 4 * (Iv.mul hIv odata.rBigIv).hi
      let reyMinLo := fdiv (numReyLo * SC) denReyHi
      if reyMinLo > SC then true
      else
        let yimMaxHi := isqrtHi (max 0 (SC - fdiv (reyMinLo * reyMinLo) SC) * SC)
        decide (max yRawIv.lo (-yimMaxHi) > min yRawIv.hi yimMaxHi)

def evalInnerCs3 (ctx : EvalCtx) (odata : OData) (zetaIv uReIv hRawIv yRawIv : Iv)
    (w1r w1i w2r w2i w3r w3i : Int) : Bool :=
  let hLo := max hRawIv.lo odata.hRootLo
  let hHi := min hRawIv.hi SC
  if hLo > hHi then true
  else
    let hIv : Iv := ⟨hLo, hHi⟩
    let hSqLo := (Iv.sq hIv).lo
    let rSqLo := (Iv.sq odata.rBigIv).lo
    let numReyLo := 4 * hSqLo + rSqLo - cdiv (odata.rhsYHi * odata.rhsYHi) SC
    if numReyLo ≤ 0 then false
    else
      let denReyHi := 4 * (Iv.mul hIv odata.rBigIv).hi
      let reyMinLo := fdiv (numReyLo * SC) denReyHi
      if reyMinLo > SC then true
      else
        let yimMaxHi := isqrtHi (max 0 (SC - fdiv (reyMinLo * reyMinLo) SC) * SC)
        let yLo := max yRawIv.lo (-yimMaxHi)
        let yHi := min yRawIv.hi yimMaxHi
        if yLo > yHi then true
        else
          let yImIv : Iv := ⟨yLo, yHi⟩
          let yReIv := ivSqrtNN (Iv.clampNN (Iv.sub (Iv.pt SC) (Iv.sq yImIv)))
          let zetaSqIv := Iv.sq zetaIv
          let sig2Hi := (Iv.mul (Iv.sub (Iv.pt SC) zetaSqIv) odata.pIv).hi
          let zetaSqrtPIv := Iv.mul zetaIv odata.sqrtPIv
          let reDIv := Iv.add odata.omr2S (Iv.mul uReIv (Iv.mul ctx.rIv zetaSqrtPIv))
          let termA := Iv.mul ctx.omr2Iv
            (Iv.sq (Iv.sub odata.rsIv (Iv.mul uReIv zetaSqrtPIv)))
          let omUReSq := Iv.clampNN (Iv.sub (Iv.pt SC) (Iv.sq uReIv))
          let termB := Iv.mul omUReSq (Iv.mul zetaSqIv odata.pIv)
          let imDIv := ivSqrtNN (Iv.add termA termB)
          let muReIv := Iv.divPos reDIv ctx.rIv
          let muImIv := Iv.divPos imDIv ctx.rIv
          let rhYRe := Iv.mul (Iv.mul odata.rBigIv hIv) yReIv
          let zSqLo := max 0 (rSqLo + hSqLo - 2 * rhYRe.hi)
          let rhIv := Iv.divPos odata.rBigIv hIv
          let t2uNumHi := isqrtHi (cdiv (sig2Hi *
            max 0 (odata.m2Hi - fdiv (odata.vSqLo * zSqLo) SC)) SC * SC)
          let t2uHi := cdiv (t2uNumHi * SC) odata.rvLo
          let b1uHi := t2uHi + odata.b1uBaseHi
          let b1sHi := cdiv (odata.rgRatioHi * t2uHi) SC + odata.b1sBaseHi
          let b2Hi := cdiv (odata.lHi * SC) hIv.lo
          let k2Hi := cdiv (isqrtHi (max 0 (SC - hSqLo) * SC) * SC) hIv.lo
          let hyRe := Iv.mul hIv yReIv
          let hyIm := Iv.mul hIv yImIv
          let mu0Re := Iv.pt (fdiv (muReIv.lo + muReIv.hi) 2)
          let mu0Im := Iv.pt (fdiv (muImIv.lo + muImIv.hi) 2)
          let dMuRe := Iv.sub muReIv mu0Re
          let dMuIm := Iv.sub muImIv mu0Im
          let q1Re := Iv.scaleInt odata.r2SD w1r
          let q1Im := Iv.scaleInt odata.r2SD (-w1i)
          let p1Re := Iv.add q1Re (Iv.scaleInt odata.rBigIv w3r)
          let p1Im := Iv.add q1Im (Iv.scaleInt odata.rBigIv (-w3i))
          let q2Re := Iv.scaleInt odata.r2VD w1r
          let q2Im := Iv.scaleInt odata.r2VD (-w1i)
          let p2Re := Iv.add q2Re (Iv.pt (w3r * SC))
          let p2Im := Iv.add q2Im (Iv.pt (-w3i * SC))
          let (hyP2Re, hyP2Im) := cmul hyRe hyIm p2Re p2Im
          let diffPRe := Iv.sub p1Re hyP2Re
          let diffPIm := Iv.sub p1Im hyP2Im
          let (dmDiffPRe, _) := cmul dMuRe dMuIm diffPRe diffPIm
          let (m0P1Re, _) := cmul mu0Re mu0Im p1Re p1Im
          let aReLo := 2 * w2r * SC + m0P1Re.lo + dmDiffPRe.lo
          let hm0Re := Iv.mul hIv mu0Re
          let hm0Im := Iv.mul hIv mu0Im
          let (hm0P2Re, hm0P2Im) := cmul hm0Re hm0Im p2Re p2Im
          let byRe := Iv.add hm0P2Re (Iv.scaleInt rhIv w2r)
          let byIm := Iv.add hm0P2Im (Iv.scaleInt rhIv (-w2i))
          let (hyQ2Re, hyQ2Im) := cmul hyRe hyIm q2Re q2Im
          let diffQRe := Iv.sub q1Re hyQ2Re
          let diffQIm := Iv.sub q1Im hyQ2Im
          let (dmDiffQRe, _) := cmul dMuRe dMuIm diffQRe diffQIm
          let (m0Q1Re, _) := cmul mu0Re mu0Im q1Re q1Im
          let (hm0Q2Re, hm0Q2Im) := cmul hm0Re hm0Im q2Re q2Im
          let c1sDotHi := m0Q1Re.hi + dmDiffQRe.hi +
            arcDotHi (Iv.neg hm0Q2Re) (Iv.neg hm0Q2Im) yImIv
          let shiftLossHi := cdiv (odata.epsVmHi * max 0 c1sDotHi) SC
          let lhsLo := aReLo - arcDotHi byRe byIm yImIv - shiftLossHi
          if lhsLo ≤ 0 then false
          else
            let n1Hi := isqrtHi (w1r * w1r + w1i * w1i)
            let n2Hi := isqrtHi (w2r * w2r + w2i * w2i)
            let n3Hi := isqrtHi (w3r * w3r + w3i * w3i)
            let wsr := w1r + w2r + w3r
            let wsi := w1i + w2i + w3i
            let kwHi := n1Hi * odata.k1sHi + n2Hi * k2Hi
            let radHi := isqrtHi ((wsr * wsr + wsi * wsi) * (SC * SC) + kwHi * kwHi)
            let rhsHi := n1Hi * b1sHi + n2Hi * b2Hi + n3Hi * b1uHi +
              cdiv (ctx.qIv.hi * radHi) SC
            decide (lhsLo > rhsHi)

/-! ### 256-Bit Word-Packed ByteStream and Recursive Shard Verifier -/

def Iv.splitMid (a : Iv) : Iv × Iv :=
  let m := fdiv (a.lo + a.hi) 2
  (⟨a.lo, m⟩, ⟨m, a.hi⟩)

structure ByteStream where
  words : List Nat
  cur : Nat
  rem : Nat

def ByteStream.ofWords (ws : List Nat) : ByteStream :=
  ⟨ws, 0, 0⟩

def ByteStream.readByte (bs : ByteStream) : Option (Nat × ByteStream) :=
  match bs.rem with
  | k + 1 => some (bs.cur % 256, ⟨bs.words, bs.cur / 256, k⟩)
  | 0 =>
      match bs.words with
      | [] => none
      | w :: ws => some (w % 256, ⟨ws, w / 256, 31⟩)

def ByteStream.readSigned8 (bs : ByteStream) : Option (Int × ByteStream) :=
  match bs.readByte with
  | none => none
  | some (b0, bs1) =>
      some (Int.ofNat b0 - 128, bs1)

def ByteStream.readWitness6 (bs : ByteStream) :
    Option ((Int × Int × Int × Int × Int × Int) × ByteStream) :=
  match bs.readSigned8 with
  | none => none
  | some (w1r, bs) =>
    match bs.readSigned8 with
    | none => none
    | some (w1i, bs) =>
      match bs.readSigned8 with
      | none => none
      | some (w2r, bs) =>
        match bs.readSigned8 with
        | none => none
        | some (w2i, bs) =>
          match bs.readSigned8 with
          | none => none
          | some (w3r, bs) =>
            match bs.readSigned8 with
            | none => none
            | some (w3i, bs) =>
              some ((w1r, w1i, w2r, w2i, w3r, w3i), bs)

def checkInnerFuel (ctx : EvalCtx) (odata : OData) :
    (Int × Int × Int × Int × Int × Int) → Nat → Iv → Iv → Iv → Iv → ByteStream → Option ByteStream
  | _, 0, _, _, _, _, _ => none
  | curW, fuel + 1, zIv, uIv, hIv, yIv, bs =>
      match bs.readByte with
      | none => none
      | some (tag, bs1) =>
          if tag == 0 then
            if evalInnerYEmpty odata hIv yIv then some bs1 else none
          else if tag == 1 then
            let (zL, zR) := zIv.splitMid
            match checkInnerFuel ctx odata curW fuel zL uIv hIv yIv bs1 with
            | none => none
            | some bs2 => checkInnerFuel ctx odata curW fuel zR uIv hIv yIv bs2
          else if tag == 2 then
            let (uL, uR) := uIv.splitMid
            match checkInnerFuel ctx odata curW fuel zIv uL hIv yIv bs1 with
            | none => none
            | some bs2 => checkInnerFuel ctx odata curW fuel zIv uR hIv yIv bs2
          else if tag == 3 then
            let (hL, hR) := hIv.splitMid
            match checkInnerFuel ctx odata curW fuel zIv uIv hL yIv bs1 with
            | none => none
            | some bs2 => checkInnerFuel ctx odata curW fuel zIv uIv hR yIv bs2
          else if tag == 4 then
            let (yL, yR) := yIv.splitMid
            match checkInnerFuel ctx odata curW fuel zIv uIv hIv yL bs1 with
            | none => none
            | some bs2 => checkInnerFuel ctx odata curW fuel zIv uIv hIv yR bs2
          else if tag == 5 then
            match bs1.readWitness6 with
            | none => none
            | some ((w1r, w1i, w2r, w2i, w3r, w3i), bs2) =>
                if evalInnerCs3 ctx odata zIv uIv hIv yIv w1r w1i w2r w2i w3r w3i then
                  some bs2
                else
                  none
          else if tag == 6 then
            match bs1.readWitness6 with
            | none => none
            | some (newW, bs2) =>
                checkInnerFuel ctx odata newW fuel zIv uIv hIv yIv bs2
          else if tag == 7 then
            let (w1r, w1i, w2r, w2i, w3r, w3i) := curW
            if evalInnerCs3 ctx odata zIv uIv hIv yIv w1r w1i w2r w2i w3r w3i then
              some bs1
            else
              none
          else
            none

def checkOuterFuel (ctx : EvalCtx) (ifuel : Nat) :
    Nat → Iv → Iv → Iv → Iv → ByteStream → Option ByteStream
  | 0, _, _, _, _, _ => none
  | ofuel + 1, uIv, wIv, rhoIv, vF, bs =>
      match bs.readByte with
      | none => none
      | some (tag, bs1) =>
          if tag == 0 then
            match evalOuter ctx uIv wIv rhoIv vF with
            | .pruned => some bs1
            | _ => none
          else if tag == 1 then
            let (uL, uR) := uIv.splitMid
            match checkOuterFuel ctx ifuel ofuel uL wIv rhoIv vF bs1 with
            | none => none
            | some bs2 => checkOuterFuel ctx ifuel ofuel uR wIv rhoIv vF bs2
          else if tag == 2 then
            let (wL, wR) := wIv.splitMid
            match checkOuterFuel ctx ifuel ofuel uIv wL rhoIv vF bs1 with
            | none => none
            | some bs2 => checkOuterFuel ctx ifuel ofuel uIv wR rhoIv vF bs2
          else if tag == 3 then
            let (rL, rR) := rhoIv.splitMid
            match checkOuterFuel ctx ifuel ofuel uIv wIv rL vF bs1 with
            | none => none
            | some bs2 => checkOuterFuel ctx ifuel ofuel uIv wIv rR vF bs2
          else if tag == 4 then
            let (vL, vR) := vF.splitMid
            match checkOuterFuel ctx ifuel ofuel uIv wIv rhoIv vL bs1 with
            | none => none
            | some bs2 => checkOuterFuel ctx ifuel ofuel uIv wIv rhoIv vR bs2
          else if tag == 5 then
            match evalOuter ctx uIv wIv rhoIv vF with
            | .ok odata =>
                let unitIv : Iv := ⟨0, SC⟩
                let symIv : Iv := ⟨-SC, SC⟩
                let hInitIv : Iv := ⟨odata.hRootLo, SC⟩
                let hSq0 := (Iv.sq hInitIv).lo
                let rSq0 := (Iv.sq odata.rBigIv).lo
                let numRey0 := 4 * hSq0 + rSq0 - cdiv (odata.rhsYHi * odata.rhsYHi) SC
                let yInitHi :=
                  if numRey0 ≤ 0 then SC
                  else
                    let den0 := 4 * (Iv.mul hInitIv odata.rBigIv).hi
                    let rey0 := fdiv (numRey0 * SC) den0
                    if rey0 > SC then 0
                    else min SC (isqrtHi (max 0 (SC - fdiv (rey0 * rey0) SC) * SC))
                let yInitIv : Iv := ⟨-yInitHi, yInitHi⟩
                checkInnerFuel ctx odata (0, 0, 0, 0, 0, 0) ifuel unitIv symIv hInitIv yInitIv bs1
            | _ => none
          else
            none

def checkShard (ofuel ifuel : Nat) (uIv wIv rhoIv vF : Iv) (words : List Nat) : Bool :=
  let ctx := mkEvalCtx
  match checkOuterFuel ctx ifuel ofuel uIv wIv rhoIv vF (ByteStream.ofWords words) with
  | some _ => true
  | none => false

end TruthMines.TuranPowerSum
