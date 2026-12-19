module

public import TruthMines.WeakCosmicCensorship.TrapFreeSeedCert

/-!
# Fast Quadratic-Taylor Degree-6 Chebyshev Rational Non-Trapping Barrier Certificate on `(0, ∞)`

This module certifies the pure-integer quadratic-Taylor / degree-6 Chebyshev interval positivity of
the rational level-set barrier `Φ(y) = ‖y‖² (A(z) + α₁(‖y‖²) B(z) + α₂(‖y‖²) D(z))` (`z = y₂² / ‖y‖²`)
across the flat-Kasner core `(0, 21/10]`, all 47 smooth plateau transitions, all 221 ODE segments
on `(0, 10]`, and the asymptotic invariant tail `[10, ∞)` — with maximum polynomial degree 12 per box,
zero list allocations at `z`-leaves, and at most 16 boxes per kernel verification lemma.
-/

@[expose] public section

open TruthMines.VacuumTrappedSurfaces

namespace TruthMines.WeakCosmicCensorship

/-! ### 1. Rational polynomial evaluation & quadratic-Taylor / degree-6 Chebyshev leaf verifier -/

def tfPolyA : List Int := [1000, -493, -646, 203, 108]
def tfPolyB : List Int := [0, -939, 1403, -407, -80]
def tfPolyD : List Int := [0, 1034, 328, -1704, 798]
def tfPolyAp : List Int := polyDeriv tfPolyA
def tfPolyBp : List Int := polyDeriv tfPolyB
def tfPolyDp : List Int := polyDeriv tfPolyD
def tfPolyApp : List Int := polyDeriv tfPolyAp
def tfPolyBpp : List Int := polyDeriv tfPolyBp
def tfPolyDpp : List Int := polyDeriv tfPolyDp

def polyShiftHorner : List Int → Int → Int → List Int × Int
  | [], _, _ => ([], 1)
  | [c], _, _ => ([c], 1)
  | c :: d :: cs, c0, zDen =>
    let (csPoly, csPow) := polyShiftHorner (d :: cs) c0 zDen
    let powOut := zDen * csPow
    (polyAdd [c * powOut] (polyMul [c0, 1] csPoly), powOut)

/-- Table-free Chebyshev `L¹` upper bound at scale `seedB` via `(polyChebShift, polyToChebVec)`
(avoiding kernel unfolding of `basis7`/`basis21`/`basis35`). -/
def fastPolyHiB (degS : Nat) (extraDen : Int) (p : List Int) : Int :=
  let sh := polyChebShift p
  let ch := polyToChebVec p
  let den : Int := (seedS ^ degS) * extraDen * ((2 : Int) ^ sh)
  edivHi (chebL1 ch * seedB) den

/-- Table-free Chebyshev lower bound at scale `seedB` via `(polyChebShift, polyToChebVec)`. -/
def fastPolyLoB (degS : Nat) (extraDen : Int) (p : List Int) : Int :=
  let sh := polyChebShift p
  let ch := polyToChebVec p
  let den : Int := (seedS ^ degS) * extraDen * ((2 : Int) ^ sh)
  edivLo (chebMinLb ch * seedB) den

def supOn01B (p : List Int) (baseDen : Int) : Int :=
  let (pu, ppow) := polyShiftHorner p 1 2
  fastPolyHiB 0 (baseDen * ppow) pu

def tfBMHi : Int := supOn01B tfPolyB 1000
def tfDMHi : Int := supOn01B tfPolyD 1000
def tfBpMHi : Int := supOn01B tfPolyBp 1000
def tfDpMHi : Int := supOn01B tfPolyDp 1000
def tfBppMHi : Int := supOn01B tfPolyBpp 1000
def tfDppMHi : Int := supOn01B tfPolyDpp 1000

def ivMidRadK (loB hiB : Int) : Int × Int :=
  let midB := edivLo (loB + hiB) 2
  let midK := edivLo midB tfShBK
  (midK, max |loB - midK * tfShBK| |hiB - midK * tfShBK|)

def z1mzUpperB (c0 zDen : Int) : Int :=
  let zlo := c0 - 1
  let zhi := c0 + 1
  if decide (2 * zlo ≤ zDen ∧ zDen ≤ 2 * zhi) then
    edivHi seedB 4
  else
    edivHi (max (zlo * (zDen - zlo)) (zhi * (zDen - zhi)) * seedB) (zDen * zDen)

def ivMulB (a0 a1 b0 b1 : Int) : Int × Int :=
  let p1 := a0 * b0
  let p2 := a0 * b1
  let p3 := a1 * b0
  let p4 := a1 * b1
  let lo := min (min p1 p2) (min p3 p4)
  let hi := max (max p1 p2) (max p3 p4)
  (edivLo lo seedB, edivHi hi seedB)

def dWBoundsFromBox (wLo wHi sLo sHi piLo piHi tLo tHi sigLo sigHi qLo qHi : Int) : Int × Int :=
  let (sT0, sT1) := ivMulB sLo sHi tLo tHi
  let in0 := 2 * sigLo - 3 * seedB + 6 * sT0
  let in1 := 2 * sigHi - 3 * seedB + 6 * sT1
  let (inPi0, inPi1) := ivMulB in0 in1 piLo piHi
  let (t20Raw, t21) := ivMulB tLo tHi tLo tHi
  let t20 := max 0 t20Raw
  let brk0 := inPi0 - 4 * t21
  let brk1 := inPi1 - 4 * t20
  let (piBrk0, piBrk1) := ivMulB piLo piHi brk0 brk1
  let (qPiBrk0, qPiBrk1) := ivMulB qLo qHi piBrk0 piBrk1
  ((seedB - wHi) + edivLo qPiBrk0 4, (seedB - wLo) + edivHi qPiBrk1 4)

/-- Exact scalar Horner evaluation of `p(c0 / zDen)` returning `(V, zDen^deg)` with
`V / zDen^deg = evalIntPoly p (c0 / zDen)`. -/
def evalPolyRat : List Int → Int → Int → Int × Int
  | [], _, _ => (0, 1)
  | [c], _, _ => (c, 1)
  | c :: d :: cs, c0, zDen =>
    let (v, pw) := evalPolyRat (d :: cs) c0 zDen
    let pwOut := zDen * pw
    (c * pwOut + c0 * v, pwOut)

structure QuadPolyPrep where
  p0 : List Int
  p1 : List Int
  p2 : List Int
  b3Max : Int
  scale : Int

def prepQuad (p : List Int) (scale : Int) : QuadPolyPrep :=
  let p1 := polyDeriv p
  let p2 := polyDeriv p1
  let p3 := polyDeriv p2
  { p0 := p, p1 := p1, p2 := p2, b3Max := supOn01B p3 (6 * scale), scale := scale }

def evalQuadB (qp : QuadPolyPrep) (c0 zDen : Int) : Int × Int × Int × Int :=
  let (v0, pw0) := evalPolyRat qp.p0 c0 zDen
  let (v1, pw1) := evalPolyRat qp.p1 c0 zDen
  let (v2, pw2) := evalPolyRat qp.p2 c0 zDen
  let a0B := edivLo (v0 * seedB) (qp.scale * pw0)
  let a1B := edivLo (v1 * seedB) (qp.scale * pw1 * zDen)
  let a2B := edivLo (v2 * seedB) (2 * qp.scale * pw2 * zDen * zDen)
  let remB := edivHi qp.b3Max (zDen * zDen * zDen) + 3
  (a0B, a1B, a2B, remB)

structure BarrierBox where
  al1Lo : Int
  al1Hi : Int
  al2Lo : Int
  al2Hi : Int
  wLo : Int
  wHi : Int
  dWLo : Int
  dWHi : Int
  sLo : Int
  sHi : Int
  piLo : Int
  piHi : Int
  tLo : Int
  tHi : Int
  rhoLo : Int
  rhoHi : Int
  sigLo : Int
  sigHi : Int
  qS1Lo : Int
  qS1Hi : Int

inductive ZTree where
  | leaf : ZTree
  | split : ZTree → ZTree → ZTree

inductive CoreQTree where
  | box : ZTree → CoreQTree
  | split : CoreQTree → CoreQTree → CoreQTree

inductive SegUTree where
  | box : ZTree → SegUTree
  | split : SegUTree → SegUTree → SegUTree

structure JumpWitness where
  sLo : Int
  sHi : Int
  steps : List (Int × Int × ZTree)

def checkZTreeQuad
    (qFQ qPz qG2 qNH2 qNK2 : QuadPolyPrep)
    (dFQ dPz dPzz dQPQz qpqzM pzzM : Int)
    (wM wRb dWM dWRb piM piRb qM qRb : Int)
    (mW2 dW2 m4WQFQQ d4WQFQQ mWsT dWsT mBrkK dBrkK : Int)
    (c0 zDen : Int) : ZTree → Bool
  | .leaf =>
    let z1mzB := z1mzUpperB c0 zDen
    let (fq0, fq1, fq2, fqRem) := evalQuadB qFQ c0 zDen
    let fqLoc := |fq0| + |fq1| + |fq2| + fqRem
    let (pz0, pz1, pz2, pzRem) := evalQuadB qPz c0 zDen
    let pzLoc := |pz0| + |pz1| + |pz2| + pzRem
    let (mFQ2, dFQ2) := pmulInt fqLoc dFQ fqLoc dFQ
    let (mPz2, dPz2) := pmulInt pzLoc dPz pzLoc dPz
    let (mWFQ2, dWFQ2) := pmulInt wM wRb mFQ2 dFQ2
    let (g0, g1, g2, gRem) := evalQuadB qG2 c0 zDen
    let eG := dWFQ2 + mulHi z1mzB dPz2 + gRem
    if !(decide (2 * eG < (2 * g0 + g2) - 2 * |g1| - |g2|)) then false
    else
    let gMax := |g0| + |g1| + |g2|
    let (mFQ3, dFQ3) := pmulInt mFQ2 dFQ2 fqLoc dFQ
    let (_, dtH1) := pmulInt (4 * mW2) (4 * dW2) mFQ3 dFQ3
    let mLinH := 2 * pzLoc + mulHi (2 * z1mzB) pzzM
    let dLinH := 2 * dPz + mulHi (2 * z1mzB) dPzz
    let (_, dtH2) := pmulInt (2 * mWFQ2) (2 * dWFQ2) mLinH dLinH
    let (mWFQ, dWFQ) := pmulInt wM wRb fqLoc dFQ
    let (mPzQPQz, dPzQPQz) := pmulInt pzLoc dPz qpqzM dQPQz
    let (_, dtH3Raw) := pmulInt mWFQ dWFQ mPzQPQz dPzQPQz
    let dtH3 := mulHi (8 * z1mzB) dtH3Raw
    let (mdWFQ, ddWFQ) := pmulInt dWM dWRb fqLoc dFQ
    let mBrkH4 := m4WQFQQ + mdWFQ + 2 * pzLoc
    let dBrkH4 := d4WQFQQ + ddWFQ + 2 * dPz
    let (_, dtH4) := pmulInt (mulHi z1mzB mPz2) (mulHi z1mzB dPz2) mBrkH4 dBrkH4
    let (h0, h1, h2, hRem) := evalQuadB qNH2 c0 zDen
    let eH := dtH1 + dtH2 + dtH3 + dtH4 + hRem
    if !(decide (2 * eH < (2 * h0 + h2) - 2 * |h1| - |h2|)) then false
    else
    let hMax := |h0| + |h1| + |h2|
    let (_, dtK1) := pmulInt (2 * mWFQ2) (2 * dWFQ2) (piM + seedB) piRb
    let (mFQPz, dFQPz) := pmulInt fqLoc dFQ pzLoc dPz
    let (_, dtK2Raw) := pmulInt mWsT dWsT mFQPz dFQPz
    let dtK2 := mulHi (4 * z1mzB) dtK2Raw
    let (_, dtK3) := pmulInt (mulHi z1mzB mPz2) (mulHi z1mzB dPz2) mBrkK dBrkK
    let (k0, k1, k2, kRem) := evalQuadB qNK2 c0 zDen
    let eK := dtK1 + dtK2 + dtK3 + kRem
    let kMax := |k0| + |k1| + |k2|
    let (_, eH2) := pmulInt hMax eH hMax eH
    let (mK2, eK2) := pmulInt kMax eK kMax eK
    let (mGK2, eGK2) := pmulInt gMax eG mK2 eK2
    let (_, eqGK2) := pmulInt |qM| qRb mGK2 eGK2
    let eTot := eH2 + eqGK2
    let hh0 := h0 * h0; let hh1 := 2 * h0 * h1; let hh2 := h1 * h1 + 2 * h0 * h2
    let hh3 := 2 * h1 * h2; let hh4 := h2 * h2
    let kk0 := k0 * k0; let kk1 := 2 * k0 * k1; let kk2 := k1 * k1 + 2 * k0 * k2
    let kk3 := 2 * k1 * k2; let kk4 := k2 * k2
    let gk0 := g0 * kk0
    let gk1 := g0 * kk1 + g1 * kk0
    let gk2 := g0 * kk2 + g1 * kk1 + g2 * kk0
    let gk3 := g0 * kk3 + g1 * kk2 + g2 * kk1
    let gk4 := g0 * kk4 + g1 * kk3 + g2 * kk2
    let gk5 := g1 * kk4 + g2 * kk3
    let gk6 := g2 * kk4
    let b2 := seedB * seedB
    let mc0 := b2 * hh0 - qM * gk0
    let mc1 := b2 * hh1 - qM * gk1
    let mc2 := b2 * hh2 - qM * gk2
    let mc3 := b2 * hh3 - qM * gk3
    let mc4 := b2 * hh4 - qM * gk4
    let mc5 := -(qM * gk5)
    let mc6 := -(qM * gk6)
    let t0c := 32 * mc0 + 16 * mc2 + 12 * mc4 + 10 * mc6
    let t1c := 32 * mc1 + 24 * mc3 + 20 * mc5
    let t2c := 16 * mc2 + 16 * mc4 + 15 * mc6
    let t3c := 8 * mc3 + 10 * mc5
    let t4c := 4 * mc4 + 6 * mc6
    let t5c := 2 * mc5
    let t6c := mc6
    let cheb32Lb := t0c - |t1c| - |t2c| - |t3c| - |t4c| - |t5c| - |t6c|
    let mLoB := edivLo cheb32Lb (32 * (seedB ^ 3))
    decide (eTot < mLoB)
  | .split l r =>
    checkZTreeQuad qFQ qPz qG2 qNH2 qNK2 dFQ dPz dPzz dQPQz qpqzM pzzM
      wM wRb dWM dWRb piM piRb qM qRb mW2 dW2 m4WQFQQ d4WQFQQ mWsT dWsT mBrkK dBrkK
      (2 * c0 - 1) (2 * zDen) l &&
    checkZTreeQuad qFQ qPz qG2 qNH2 qNK2 dFQ dPz dPzz dQPQz qpqzM pzzM
      wM wRb dWM dWRb piM piRb qM qRb mW2 dW2 m4WQFQQ d4WQFQQ mWsT dWsT mBrkK dBrkK
      (2 * c0 + 1) (2 * zDen) r

def checkBarrierBox (bx : BarrierBox) (zt : ZTree) : Bool :=
  if !(decide (0 ≤ bx.al1Lo ∧ bx.al1Lo ≤ bx.al1Hi ∧ bx.al1Hi ≤ seedB ∧
        0 ≤ bx.al2Lo ∧ bx.al2Lo ≤ bx.al2Hi ∧ bx.al2Hi ≤ seedB ∧
        bx.wLo ≤ bx.wHi ∧ bx.dWLo ≤ bx.dWHi ∧ bx.sLo ≤ bx.sHi ∧
        bx.piLo ≤ bx.piHi ∧ bx.tLo ≤ bx.tHi ∧ bx.rhoLo ≤ bx.rhoHi ∧
        bx.sigLo ≤ bx.sigHi ∧ 0 ≤ bx.qS1Lo ∧ bx.qS1Lo ≤ bx.qS1Hi)) then
    false
  else
  let om1Lo := seedB - bx.al1Hi; let om1Hi := seedB - bx.al1Lo
  let om2Lo := seedB - bx.al2Hi; let om2Hi := seedB - bx.al2Lo
  let f1Lo := seedB - mulHi om1Hi om1Hi; let f1Hi := seedB - edivLo (om1Lo * om1Lo) seedB
  let f2Lo := seedB - mulHi om2Hi om2Hi; let f2Hi := seedB - edivLo (om2Lo * om2Lo) seedB
  let h1Lo := edivLo (bx.al1Lo * om1Lo) seedB; let h1Hi := mulHi bx.al1Hi om1Hi
  let h2Lo := edivLo (bx.al2Lo * om2Lo) seedB; let h2Hi := mulHi bx.al2Hi om2Hi
  let g1Lo := edivLo (2 * bx.al1Lo * edivLo (om1Lo * om1Lo) seedB) seedB
  let g1Hi := mulHi (2 * bx.al1Hi) (mulHi om1Hi om1Hi)
  let g2Lo := edivLo (2 * bx.al2Lo * edivLo (om2Lo * om2Lo) seedB) seedB
  let g2Hi := mulHi (2 * bx.al2Hi) (mulHi om2Hi om2Hi)

  let (al1Mk, al1Rb) := ivMidRadK bx.al1Lo bx.al1Hi
  let (al2Mk, al2Rb) := ivMidRadK bx.al2Lo bx.al2Hi
  let (f1Mk, f1Rb) := ivMidRadK f1Lo f1Hi
  let (f2Mk, f2Rb) := ivMidRadK f2Lo f2Hi
  let (h1Mk, h1Rb) := ivMidRadK h1Lo h1Hi
  let (h2Mk, h2Rb) := ivMidRadK h2Lo h2Hi
  let (g1Mk, g1Rb) := ivMidRadK g1Lo g1Hi
  let (g2Mk, g2Rb) := ivMidRadK g2Lo g2Hi
  let (wMk, wRb) := ivMidRadK bx.wLo bx.wHi
  let (dWMk, dWRb) := ivMidRadK bx.dWLo bx.dWHi
  let (sMk, sRb) := ivMidRadK bx.sLo bx.sHi
  let (piMk, piRb) := ivMidRadK bx.piLo bx.piHi
  let (tMk, tRb) := ivMidRadK bx.tLo bx.tHi
  let (rhoMk, rhoRb) := ivMidRadK bx.rhoLo bx.rhoHi
  let (sigMk, sigRb) := ivMidRadK bx.sigLo bx.sigHi
  let (qMk, qRb) := ivMidRadK bx.qS1Lo bx.qS1Hi

  let fqP := polyAdd (polyScale tfK tfPolyA)
    (polyAdd (polyScale f1Mk tfPolyB) (polyScale f2Mk tfPolyD))
  let qfqqP := polyAdd (polyScale g1Mk tfPolyB) (polyScale g2Mk tfPolyD)
  let pzP := polyAdd (polyScale tfK tfPolyAp)
    (polyAdd (polyScale al1Mk tfPolyBp) (polyScale al2Mk tfPolyDp))
  let qpqzP := polyAdd (polyScale h1Mk tfPolyBp) (polyScale h2Mk tfPolyDp)
  let pzzP := polyAdd (polyScale tfK tfPolyApp)
    (polyAdd (polyScale al1Mk tfPolyBpp) (polyScale al2Mk tfPolyDpp))

  let zP : List Int := [0, 1]
  let z1mzP : List Int := [0, 1, -1]
  let oneMzP : List Int := [1, -1]
  let fq2P := polyMul fqP fqP
  let pz2P := polyMul pzP pzP
  let g2P := polyAdd (polyScale wMk fq2P) (polyScale tfK (polyMul z1mzP pz2P))

  let fq3P := polyMul fq2P fqP
  let tH1 := polyScale (4 * wMk * wMk) fq3P
  let linPzPzz := polyAdd (polyMul [1, -3] pzP) (polyScale 2 (polyMul z1mzP pzzP))
  let tH2 := polyScale (2 * wMk * tfK) (polyMul fq2P linPzPzz)
  let tH3 := polyScale (-(8 * wMk * tfK))
    (polyMul z1mzP (polyMul fqP (polyMul pzP qpqzP)))
  let brkH4 := polySub (polyAdd (polyScale (4 * wMk) qfqqP) (polyScale dWMk fqP))
    (polyScale (2 * tfK) (polyMul zP pzP))
  let tH4 := polyScale tfK (polyMul z1mzP (polyMul pz2P brkH4))
  let numH2P := polyAdd (polyAdd tH1 tH2) (polyAdd tH3 tH4)

  let piZm1 : List Int := [piMk - tfK, tfK]
  let tK1 := polyScale (2 * wMk * tfK) (polyMul fq2P piZm1)
  let tK2 := polyScale (4 * wMk * sMk * tMk) (polyMul z1mzP (polyMul fqP pzP))
  let sTK2 := sMk * tMk
  let c0KtK3 := ((sigMk - tfK) * tfK + 3 * sTK2) * piMk - 2 * tfK * tMk * tMk
  let c1KtK3 := ((-2 * tfK + sigMk + 2 * rhoMk) * tfK + 3 * sTK2) * tfK
  let brkK3 := polyAdd [c0KtK3] (polyScale c1KtK3 oneMzP)
  let tK3 := polyMul z1mzP (polyMul pz2P brkK3)
  let numKt2P := polyAdd tK1 (polyAdd tK2 tK3)

  let qFQ := prepQuad fqP (1000 * tfK)
  let qPz := prepQuad pzP (1000 * tfK)
  let qG2 := prepQuad g2P ((1000 ^ 2) * (tfK ^ 3))
  let qNH2 := prepQuad numH2P ((1000 ^ 3) * (tfK ^ 5))
  let qNK2 := prepQuad numKt2P ((1000 ^ 2) * (tfK ^ 5))

  let qfqqM := supOn01B qfqqP (1000 * tfK)
  let qpqzM := supOn01B qpqzP (1000 * tfK)
  let pzzM := supOn01B pzzP (1000 * tfK)

  let dFQ := mulHi f1Rb tfBMHi + mulHi f2Rb tfDMHi
  let dQFQQ := mulHi g1Rb tfBMHi + mulHi g2Rb tfDMHi
  let dPz := mulHi al1Rb tfBpMHi + mulHi al2Rb tfDpMHi
  let dQPQz := mulHi h1Rb tfBpMHi + mulHi h2Rb tfDpMHi
  let dPzz := mulHi al1Rb tfBppMHi + mulHi al2Rb tfDppMHi

  let wM := |wMk| * tfShBK; let dWM := |dWMk| * tfShBK; let sM := |sMk| * tfShBK
  let piM := |piMk| * tfShBK; let tM := |tMk| * tfShBK; let rhoM := |rhoMk| * tfShBK
  let sigM := |sigMk| * tfShBK; let qM := qMk * tfShBK

  let (mW2, dW2) := pmulInt wM wRb wM wRb
  let (m4WQFQQ, d4WQFQQ) := pmulInt (4 * wM) (4 * wRb) qfqqM dQFQQ
  let (msT, dsT) := pmulInt sM sRb tM tRb
  let (mWsT, dWsT) := pmulInt wM wRb msT dsT
  let mInK := sigM + seedB + 3 * msT
  let dInK := sigRb + 3 * dsT
  let (mInKPi, dInKPi) := pmulInt mInK dInK piM piRb
  let (mT2, dT2) := pmulInt tM tRb tM tRb
  let mBrkK := mInKPi + 2 * mT2 + (2 * seedB + sigM + 3 * msT + 2 * rhoM)
  let dBrkK := dInKPi + 2 * dT2 + (sigRb + 3 * dsT + 2 * rhoRb)

  checkZTreeQuad qFQ qPz qG2 qNH2 qNK2 dFQ dPz dPzz dQPQz qpqzM pzzM
    wM wRb dWM dWRb piM piRb qM qRb mW2 dW2 m4WQFQQ d4WQFQQ mWsT dWsT mBrkK dBrkK
    1 2 zt

def coreQSubBox (qLo qHi qDen : Int) : BarrierBox :=
  { al1Lo := edivLo (qLo * 2 * seedB) (2 * qLo + 9 * qDen)
    al1Hi := edivHi (qHi * 2 * seedB) (2 * qHi + 9 * qDen)
    al2Lo := edivLo (qLo * seedB) (qLo + 900 * qDen)
    al2Hi := edivHi (qHi * seedB) (qHi + 900 * qDen)
    wLo := seedB, wHi := seedB
    dWLo := 0, dWHi := 0
    sLo := seedB, sHi := seedB
    piLo := edivLo (4 * seedB) 3, piHi := edivHi (4 * seedB) 3
    tLo := seedB, tHi := seedB
    rhoLo := seedB / 2, rhoHi := seedB / 2
    sigLo := 0, sigHi := 0
    qS1Lo := edivLo (1296 * qLo * seedB) (625 * qDen)
    qS1Hi := edivHi (1296 * qHi * seedB) (625 * qDen) }

def checkCoreQTree (qLo qHi qDen : Int) : CoreQTree → Bool
  | .box zt => checkBarrierBox (coreQSubBox qLo qHi qDen) zt
  | .split l r =>
    let mid := qLo + qHi
    checkCoreQTree (2 * qLo) mid (2 * qDen) l &&
    checkCoreQTree mid (2 * qHi) (2 * qDen) r

def tailBarrierBox : BarrierBox :=
  let qTailLb : Int := 2000000000
  let wLo := edivLo (99 * seedB) 100; let wHi := edivHi (101 * seedB) 100
  let sLo := edivLo (99 * seedB) 100; let sHi := edivHi (101 * seedB) 100
  let piLo := -(5 * seedB); let piHi := edivHi (3 * seedB) 2
  let tLo := -(edivHi (18 * seedB) 1000); let tHi := -(edivLo (33 * seedB) 2000)
  let rhoLo := edivLo (12 * seedB) 100; let rhoHi := edivHi (14 * seedB) 100
  let sigLo := edivLo (152 * seedB) 100; let sigHi := edivHi (152 * seedB) 100
  let qLo : Int := 0; let qHi := edivHi seedB 100
  let (dWLo, dWHi) := dWBoundsFromBox wLo wHi sLo sHi piLo piHi tLo tHi sigLo sigHi qLo qHi
  { al1Lo := edivLo (2 * qTailLb * seedB) (2 * qTailLb + 9), al1Hi := seedB
    al2Lo := edivLo (qTailLb * seedB) (qTailLb + 900), al2Hi := seedB
    wLo := wLo, wHi := wHi, dWLo := dWLo, dWHi := dWHi
    sLo := sLo, sHi := sHi, piLo := piLo, piHi := piHi
    tLo := tLo, tHi := tHi, rhoLo := rhoLo, rhoHi := rhoHi
    sigLo := sigLo, sigHi := sigHi, qS1Lo := qLo, qS1Hi := qHi }

def checkJumpStepsAux
    (al1Lo al1Hi al2Lo al2Hi wLo wHi sLo sHi piLo piHi tLo tHi qLo qHi sTLo sTHi t2Lo t2Hi : Int)
    (sigCur100 sigEnd100 : Int) : List (Int × Int × ZTree) → Bool
  | [] => decide (sigEnd100 ≤ sigCur100)
  | (rhoLo, rhoHi, zt) :: rest =>
    let skHi := if sigCur100 < sigEnd100 then sigCur100 + 1 else sigCur100
    let sigLo := edivLo (sigCur100 * seedB) 100
    let sigHi := edivHi (skHi * seedB) 100
    let rLo := t2Lo + edivLo (edivLo (3 * seedB) 2 - sigHi - 3 * sTHi) 2
    let rHi := t2Hi + edivHi (edivHi (3 * seedB) 2 - sigLo - 3 * sTLo) 2
    if !(decide (0 < rhoLo ∧ mulHi rhoLo rhoLo ≤ rLo ∧ rHi ≤ edivLo (rhoHi * rhoHi) seedB)) then
      false
    else
    let (dWLo, dWHi) := dWBoundsFromBox wLo wHi sLo sHi piLo piHi tLo tHi sigLo sigHi qLo qHi
    let bx : BarrierBox :=
      { al1Lo := al1Lo, al1Hi := al1Hi, al2Lo := al2Lo, al2Hi := al2Hi
        wLo := wLo, wHi := wHi, dWLo := dWLo, dWHi := dWHi
        sLo := sLo, sHi := sHi, piLo := piLo, piHi := piHi
        tLo := tLo, tHi := tHi, rhoLo := rhoLo, rhoHi := rhoHi
        sigLo := sigLo, sigHi := sigHi, qS1Lo := qLo, qS1Hi := qHi }
    checkBarrierBox bx zt &&
      checkJumpStepsAux al1Lo al1Hi al2Lo al2Hi wLo wHi sLo sHi piLo piHi tLo tHi qLo qHi
        sTLo sTHi t2Lo t2Hi (sigCur100 + 1) sigEnd100 rest

def checkOneJumpBarrier (prevSig100 : Int) (seg : TfSeg) (jw : JumpWitness) : Bool :=
  if !seg.hasJump then false
  else
  let tp := seg.tPrevNs; let t0 := seg.t0Ns
  if !(decide (0 ≤ tp ∧ t0 = tp + 1 ∧ t0 ≤ 10 * tfTDen)) then false
  else
  let (al1Lo, al1Hi, al2Lo, al2Hi) := tfExp2tAlphaBounds tp t0
  if !(decide (0 < al1Lo ∧ 0 < al2Lo)) then false
  else
  let rInB := seg.rPrevB + edivHi (4000 * seedB) tfTDen
  let wLo := edivLo (seg.prevW3S * seedB) (3 * seedS) - 8 * rInB
  let wHi := edivHi (seg.prevW3S * seedB) (3 * seedS) + 8 * rInB
  let piLo := edivLo (seg.prevPi3S * seedB) (3 * seedS) - rInB
  let piHi := edivHi (seg.prevPi3S * seedB) (3 * seedS) + rInB
  let tLo := edivLo (seg.prevT3S * seedB) (3 * seedS) - edivHi rInB 2
  let tHi := edivHi (seg.prevT3S * seedB) (3 * seedS) + edivHi rInB 2
  if !(decide (0 < wLo ∧ 0 < jw.sLo ∧
        mulHi wHi (mulHi jw.sLo jw.sLo) ≤ seedB ∧
        seedB ≤ edivLo (wLo * edivLo (jw.sHi * jw.sHi) seedB) seedB)) then
    false
  else
  let zLo := 200 * tp - 2 * (seg.is100HiIn + 200)
  let zHi := 200 * t0 - 2 * seg.is100LoIn
  if !(decide (|zLo| ≤ 800 * tfTDen ∧ |zHi| ≤ 800 * tfTDen)) then false
  else
  let (qLoS, qHiS) := tfExp16SBounds zLo zHi
  if !(decide (0 < qLoS)) then false
  else
  let qLo := edivLo (qLoS * seedB) seedS
  let qHi := edivHi (qHiS * seedB) seedS
  let (sTLo, sTHi) := ivMulB jw.sLo jw.sHi tLo tHi
  let (t2Raw, t2Hi) := ivMulB tLo tHi tLo tHi
  let t2Lo := max 0 t2Raw
  let sigLo100 := min prevSig100 seg.sig100
  let sigHi100 := max prevSig100 seg.sig100
  !jw.steps.isEmpty &&
    checkJumpStepsAux al1Lo al1Hi al2Lo al2Hi wLo wHi jw.sLo jw.sHi piLo piHi tLo tHi
      qLo qHi sTLo sTHi t2Lo t2Hi sigLo100 sigHi100 jw.steps

def alphaFromE64AndDx (e64Lo e64Hi dxLoNs dxHiNs : Int) : Int × Int × Int × Int :=
  let xLoB := edivLo (dxLoNs * seedB) tfTDen
  let xHiB := edivHi (dxHiNs * seedB) tfTDen
  let x2LoB := edivLo (xLoB * xLoB) seedB
  let x3LoB := edivLo (x2LoB * xLoB) seedB
  let x4LoB := edivLo (x3LoB * xLoB) seedB
  let x2HiB := mulHi xHiB xHiB
  let x3HiB := mulHi x2HiB xHiB
  let x4HiB := mulHi x3HiB xHiB
  let fLoB := seedB + xLoB + edivLo x2LoB 2 + edivLo x3LoB 6 + edivLo x4LoB 24
  let fHiB := seedB + xHiB + edivHi x2HiB 2 + edivHi x3HiB 6 + edivHi x4HiB 16
  let eLo := edivLo (e64Lo * fLoB) seedB
  let eHi := edivHi (e64Hi * fHiB) seedB
  let al1Lo := edivLo (882 * eLo * seedB) (882 * eLo + 900 * seedS)
  let al1Hi := edivHi (882 * eHi * seedB) (882 * eHi + 900 * seedS)
  let al2Lo := edivLo (441 * eLo * seedB) (441 * eLo + 90000 * seedS)
  let al2Hi := edivHi (441 * eHi * seedB) (441 * eHi + 90000 * seedS)
  (al1Lo, al1Hi, al2Lo, al2Hi)

def segSubBox (seg : TfSeg) (e64Lo e64Hi uC0 uDen : Int) : BarrierBox :=
  let dt := seg.t1Ns - seg.t0Ns
  let dxLoNs := edivLo (dt * (uC0 - 1 + uDen)) uDen
  let dxHiNs := edivHi (dt * (uC0 + 1 + uDen)) uDen
  let (al1Lo, al1Hi, al2Lo, al2Hi) := alphaFromE64AndDx e64Lo e64Hi dxLoNs dxHiNs
  let sigLo := edivLo (seg.sig100 * seedB) 100
  let sigHi := edivHi (seg.sig100 * seedB) 100
  let rCap := seg.rCapB
  let sTubeB := divHi seedB seg.wSqrtB
  let sTube3B := mulHi sTubeB (mulHi sTubeB sTubeB)
  let dWB := 8 * rCap; let dTB := edivHi rCap 2
  let dsMoveB := edivHi (mulHi sTube3B dWB) 2
  let dsB := seg.errSBCert + dsMoveB
  let (_, dsTB) := pmulInt seg.sHatBCert dsB seg.pTHiBCert dTB
  let (_, dT2B) := pmulInt seg.pTHiBCert dTB seg.pTHiBCert dTB
  let dRPrho2B := seg.errRh2BCert + dT2B + edivHi (3 * dsTB) 2
  let drhoB := divHi dRPrho2B (2 * seg.rhoTubeB)
  let dqB := seg.dqBCert
  let pBounds (pS : List Int) (padB : Int) : Int × Int :=
    let (pu, upow) := polyShiftHorner pS uC0 uDen
    (fastPolyLoB 1 upow pu - padB, -(fastPolyLoB 1 upow (polyScale (-1) pu)) + padB)
  let (wLo, wHi) := pBounds seg.pW (8 * rCap)
  let (piLo, piHi) := pBounds seg.pPi rCap
  let (tLo, tHi) := pBounds seg.pT dTB
  let (sLo, sHi) := pBounds seg.ps dsB
  let (rhoLo, rhoHi) := pBounds seg.prho drhoB
  let (qLoRaw, qHi) := pBounds seg.pq dqB
  let qLo := max 0 qLoRaw
  let (dWLo, dWHi) := dWBoundsFromBox wLo wHi sLo sHi piLo piHi tLo tHi sigLo sigHi qLo qHi
  { al1Lo := al1Lo, al1Hi := al1Hi, al2Lo := al2Lo, al2Hi := al2Hi
    wLo := wLo, wHi := wHi, dWLo := dWLo, dWHi := dWHi
    sLo := sLo, sHi := sHi, piLo := piLo, piHi := piHi
    tLo := tLo, tHi := tHi, rhoLo := rhoLo, rhoHi := rhoHi
    sigLo := sigLo, sigHi := sigHi, qS1Lo := qLo, qS1Hi := qHi }

def checkSegUTreeWithE64 (seg : TfSeg) (e64Lo e64Hi uC0 uDen : Int) : SegUTree → Bool
  | .box zt =>
    let dt := seg.t1Ns - seg.t0Ns
    let dxLoNs := edivLo (dt * (uC0 - 1 + uDen)) uDen
    let dxHiNs := edivHi (dt * (uC0 + 1 + uDen)) uDen
    decide (0 ≤ dxLoNs ∧ dxLoNs ≤ dxHiNs ∧ dxHiNs ≤ tfTDen) &&
      checkBarrierBox (segSubBox seg e64Lo e64Hi uC0 uDen) zt
  | .split l r =>
    checkSegUTreeWithE64 seg e64Lo e64Hi (2 * uC0 - 1) (2 * uDen) l &&
    checkSegUTreeWithE64 seg e64Lo e64Hi (2 * uC0 + 1) (2 * uDen) r

def checkOneSegBarrier (seg : TfSeg) (ut : SegUTree) : Bool :=
  let (e64Lo, e64Hi) := tfExp64SBounds seg.t0Ns
  decide (0 ≤ seg.t0Ns ∧ seg.t0Ns ≤ seg.t1Ns ∧ seg.t1Ns ≤ 10 * tfTDen ∧ 0 < e64Lo) &&
    checkSegUTreeWithE64 seg e64Lo e64Hi 0 1 ut

/-- Unified per-chunk barrier walker certifying both smooth plateau transitions (`JumpWitness`)
and ODE segment boxes (`SegUTree`) while threading `prevSig100`. -/
def checkChunkBarriers : Int → List TfSeg → List SegUTree → List JumpWitness → Option Int
  | prevSig, [], [], [] => some prevSig
  | _, [], _, _ => none
  | _, _ :: _, [], _ => none
  | prevSig, seg :: srest, ut :: urest, jws =>
    if seg.hasJump then
      match jws with
      | [] => none
      | jw :: jrest =>
        if checkOneJumpBarrier prevSig seg jw && checkOneSegBarrier seg ut then
          checkChunkBarriers seg.sig100 srest urest jrest
        else none
    else
      if checkOneSegBarrier seg ut then
        checkChunkBarriers seg.sig100 srest urest jws
      else none

lemma checkChunkBarriers_append
    {sig0 sig1 sig2 : Int} {s1 s2 : List TfSeg} {u1 u2 : List SegUTree} {j1 j2 : List JumpWitness}
    (h1 : checkChunkBarriers sig0 s1 u1 j1 = some sig1)
    (h2 : checkChunkBarriers sig1 s2 u2 j2 = some sig2) :
    checkChunkBarriers sig0 (s1 ++ s2) (u1 ++ u2) (j1 ++ j2) = some sig2 := by
  induction s1 generalizing sig0 u1 j1 with
  | nil =>
    cases u1 with
    | nil =>
      cases j1 with
      | nil =>
        simp only [checkChunkBarriers, Option.some.injEq] at h1
        subst h1
        simpa using h2
      | cons _ _ => simp [checkChunkBarriers] at h1
    | cons _ _ => simp [checkChunkBarriers] at h1
  | cons seg srest ih =>
    cases u1 with
    | nil => simp [checkChunkBarriers] at h1
    | cons ut urest =>
      by_cases hj : seg.hasJump = true
      · cases j1 with
        | nil => simp [checkChunkBarriers, hj] at h1
        | cons jw jrest =>
          simp only [List.cons_append, checkChunkBarriers, hj, ↓reduceIte] at h1 ⊢
          by_cases hok : (checkOneJumpBarrier sig0 seg jw && checkOneSegBarrier seg ut) = true
          · simp only [hok, ↓reduceIte] at h1 ⊢
            exact ih h1
          · simp [hok] at h1
      · have hnj : seg.hasJump = false := Bool.eq_false_iff.mpr hj
        simp only [List.cons_append, checkChunkBarriers, hnj, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
        by_cases hok : checkOneSegBarrier seg ut = true
        · simp only [hok, ↓reduceIte] at h1 ⊢
          exact ih h1
        · simp [hok] at h1

lemma checkSegUTreeWithE64_split {seg : TfSeg} {e64Lo e64Hi uC0 uDen : Int} {l r : SegUTree}
    (hl : checkSegUTreeWithE64 seg e64Lo e64Hi (2 * uC0 - 1) (2 * uDen) l = true)
    (hr : checkSegUTreeWithE64 seg e64Lo e64Hi (2 * uC0 + 1) (2 * uDen) r = true) :
    checkSegUTreeWithE64 seg e64Lo e64Hi uC0 uDen (.split l r) = true := by
  simp [checkSegUTreeWithE64, hl, hr]

lemma checkOneSegBarrier_of_parts {seg : TfSeg} {ut : SegUTree} {e64Lo e64Hi : Int}
    (he : decide (tfExp64SBounds seg.t0Ns = (e64Lo, e64Hi) ∧
            0 ≤ seg.t0Ns ∧ seg.t0Ns ≤ seg.t1Ns ∧ seg.t1Ns ≤ 10 * tfTDen ∧ 0 < e64Lo) = true)
    (hut : checkSegUTreeWithE64 seg e64Lo e64Hi 0 1 ut = true) :
    checkOneSegBarrier seg ut = true := by
  have ⟨heq, h1, h2, h3, h4⟩ := of_decide_eq_true he
  unfold checkOneSegBarrier
  rw [heq]
  simp [h1, h2, h3, h4, hut]

lemma checkChunkBarriers_cons_jump
    {prevSig nextSig : Int} {seg : TfSeg} {srest : List TfSeg}
    {ut : SegUTree} {urest : List SegUTree} {jw : JumpWitness} {jrest : List JumpWitness}
    (hj : seg.hasJump = true)
    (hjw : checkOneJumpBarrier prevSig seg jw = true)
    (hseg : checkOneSegBarrier seg ut = true)
    (hrest : checkChunkBarriers seg.sig100 srest urest jrest = some nextSig) :
    checkChunkBarriers prevSig (seg :: srest) (ut :: urest) (jw :: jrest) = some nextSig := by
  simp [checkChunkBarriers, hj, hjw, hseg, hrest]

lemma checkChunkBarriers_cons_nojump
    {prevSig nextSig : Int} {seg : TfSeg} {srest : List TfSeg}
    {ut : SegUTree} {urest : List SegUTree} {jws : List JumpWitness}
    (hnj : seg.hasJump = false)
    (hseg : checkOneSegBarrier seg ut = true)
    (hrest : checkChunkBarriers seg.sig100 srest urest jws = some nextSig) :
    checkChunkBarriers prevSig (seg :: srest) (ut :: urest) jws = some nextSig := by
  simp [checkChunkBarriers, hnj, hseg, hrest]

end TruthMines.WeakCosmicCensorship
