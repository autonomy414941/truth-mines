module

public import TruthMines.Results.ChernMinimalHypersurfaceSecondGap.HarmonicFourthOrderAndCayleyHamilton

/-!
# Call-By-Value Harmonic Strip-Segment Evaluator for Pure-Kernel `decide`

Provides `fastCheckHarmonicSStripSegment`, an observationally identical call-by-value wrapper
around `checkHarmonicSStripSegment` that forces intermediate `Frac` sub-expressions to concrete
`⟨num, den⟩` pairs via pattern matching (`evalF`) before substitution, eliminating zeta-expansion
subtree duplication during pure-kernel `decide` verification.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.ChernMinimalHypersurfaceSecondGap

open Frac

/-- Compact constructor for nonnegative rational endpoints `n / d` (`n, d : Nat`). -/
abbrev hmkP (n d : Nat) : Frac := Frac.mk (Int.ofNat n) (Int.ofNat d)

/-- Compact constructor for negative rational endpoints `-(n + 1) / d` (`n, d : Nat`). -/
abbrev hmkN (n d : Nat) : Frac := Frac.mk (Int.negSucc n) (Int.ofNat d)

/-- Forces WHNF evaluation of `x.num` and `x.den` before passing `x` to continuation `k`. -/
def evalF {α : Type} (x : Frac) (k : Frac → α) : α :=
  match x.num, x.den with
  | Int.ofNat n, Int.ofNat d => k ⟨Int.ofNat n, Int.ofNat d⟩
  | Int.negSucc n, Int.ofNat d => k ⟨Int.negSucc n, Int.ofNat d⟩
  | Int.ofNat n, Int.negSucc d => k ⟨Int.ofNat n, Int.negSucc d⟩
  | Int.negSucc n, Int.negSucc d => k ⟨Int.negSucc n, Int.negSucc d⟩

@[simp] theorem evalF_eq {α : Type} (x : Frac) (k : Frac → α) : evalF x k = k x := by
  rcases x with ⟨num, den⟩
  cases num <;> cases den <;> rfl

/-- Continuation-passing `fmin` avoiding duplicate branch evaluation. -/
def fminE {α : Type} (a b : Frac) (k : Frac → α) : α :=
  if fle a b then k a else k b

@[simp] theorem fminE_eq {α : Type} (a b : Frac) (k : Frac → α) :
    fminE a b k = k (fmin a b) := by
  unfold fminE fmin
  split <;> rfl

/-- Continuation-passing `fmax` avoiding duplicate branch evaluation. -/
def fmaxE {α : Type} (a b : Frac) (k : Frac → α) : α :=
  if fle a b then k b else k a

@[simp] theorem fmaxE_eq {α : Type} (a b : Frac) (k : Frac → α) :
    fmaxE a b k = k (fmax a b) := by
  unfold fmaxE fmax
  split <;> rfl

def fastCheckRhoEndpoint (rho tStar u vhat khat z0 wD Rub : Frac) : Bool :=
  evalF (fadd f5 (fmul f4_3 u)) fun M_AB =>
  evalF (fmul rho wD) fun P0 =>
  evalF (fmul vhat vhat) fun vSq =>
  evalF (fsub (fmul f4 (fmul vSq (fadd f1 (fmul f3 rho))))
    (fmul f4 (fmul (fadd f3 (fmul f2 u)) vhat))) fun numL =>
  evalF (fadd (fmul rho (fsub (fmul f8 (fmul M_AB (fmul khat khat))) (fmul f2 wD)))
    (fdiv numL tStar)) fun L1 =>
  evalF (fdiv (fmul f24 (fmul vSq rho)) tStar) fun Q2 =>
  evalF (fadd P0 (fmul Q2 (fmul z0 z0))) fun a0 =>
  evalF (fsub L1 (fmul f2 (fmul Q2 z0))) fun a1 =>
  fle a0 Rub && fle (fadd a0 (fmul fhalf a1)) Rub

@[simp] theorem fastCheckRhoEndpoint_eq (rho tStar u vhat khat z0 wD Rub : Frac) :
    fastCheckRhoEndpoint rho tStar u vhat khat z0 wD Rub =
      checkRhoEndpoint rho tStar u vhat khat z0 wD Rub := by
  unfold fastCheckRhoEndpoint checkRhoEndpoint
  simp only [evalF_eq]

def fastTermAAtFrac (gamma D tStar dzHi u mu : Frac) : Frac :=
  evalF (fsub (fmul gamma mu) (fmul f2 u)) fun bm =>
  evalF (fmul dzHi (fmul bm bm)) fun num =>
  evalF (fadd (fmul D dzHi) tStar) fun den =>
  fadd (fmul gamma (fsub f1 mu)) (fdiv num den)

@[simp] theorem fastTermAAtFrac_eq (gamma D tStar dzHi u mu : Frac) :
    fastTermAAtFrac gamma D tStar dzHi u mu = termAAtFrac gamma D tStar dzHi u mu := by
  unfold fastTermAAtFrac termAAtFrac
  simp only [evalF_eq]

def fastCheckHarmonicUBoxResidual (sa sb : Frac) (hbp : HarmonicBandSpec)
    (tStar mu0 mu1 : Frac) (ubx : UBoxCert) : Bool :=
  evalF (fadd f4 (fmul f8_3 ubx.u)) fun gamma =>
  evalF (fadd f5 (fmul f4_3 ubx.u)) fun M_AB =>
  evalF (fadd mu0 (fmul mu1 sa)) fun mA =>
  evalF (fadd mu0 (fmul mu1 sb)) fun mB =>
  fminE mA mB fun muLo =>
  fmaxE mA mB fun muHi =>
  evalF (fadd mu0 (fmul f3 (fmul mu1 sa))) fun nA =>
  evalF (fadd mu0 (fmul f3 (fmul mu1 sb))) fun nB =>
  fmaxE nA nB fun nuHi =>
  evalF (fsub (fmul f3 (fmul nuHi gamma))
    (fmul f4 (fmul M_AB (fsub (fmul f2 ubx.khat) (fmul ubx.khat ubx.khat))))) fun rawWD =>
  fle f1 muLo && fle muHi f2 &&
    fle f0 ubx.wD && fle rawWD ubx.wD && fle f0 ubx.Rub &&
    fastCheckRhoEndpoint hbp.base.rhoLo tStar ubx.u ubx.vhat ubx.khat ubx.z0 ubx.wD ubx.Rub &&
    fastCheckRhoEndpoint hbp.base.rhoHi tStar ubx.u ubx.vhat ubx.khat ubx.z0 ubx.wD ubx.Rub

@[simp] theorem fastCheckHarmonicUBoxResidual_eq (sa sb : Frac) (hbp : HarmonicBandSpec)
    (tStar mu0 mu1 : Frac) (ubx : UBoxCert) :
    fastCheckHarmonicUBoxResidual sa sb hbp tStar mu0 mu1 ubx =
      checkHarmonicUBoxResidual sa sb hbp tStar mu0 mu1 ubx := by
  unfold fastCheckHarmonicUBoxResidual checkHarmonicUBoxResidual
  simp only [evalF_eq, fminE_eq, fmaxE_eq, fastCheckRhoEndpoint_eq]

def fastCheckHarmonicUBoxProjAndSx (sa sb sigLo sigHi xb rtXbHi YMax : Frac)
    (hbp : HarmonicBandSpec) (mu0 mu1 wHi : Frac) (ubx : UBoxCert) : Bool :=
  let bp := hbp.base
  evalF (fadd mu0 (fmul mu1 sa)) fun mA =>
  evalF (fadd mu0 (fmul mu1 sb)) fun mB =>
  fminE mA mB fun muLo =>
  fmaxE mA mB fun muHi =>
  evalF (fadd (fsub muLo f1) bp.invN2Lo) fun dMuLo =>
  evalF (fadd (fsub muHi f1) bp.invN2Hi) fun dMuHi =>
  evalF (ivSqLo (fsub ubx.ua (fmul dMuHi sigHi)) (fsub ubx.ub (fmul dMuLo sigLo))) fun VSqLo =>
  evalF (fadd VSqLo wHi) fun denTh =>
  evalF (fsub muHi f1) fun muShift =>
  evalF (fmul f8_3 (fmul (fsub f1 hbp.tauLo)
    (fmul (fmul muShift muShift) (fmul sb ubx.thetaUb)))) fun sxShiftHi =>
  evalF (fmul sigLo bp.invN2Lo) fun cLo =>
  evalF (fmul sigHi bp.invN2Hi) fun cHi =>
  fle f0 ubx.thetaUb && fle ubx.thetaUb f1 &&
    (feq ubx.thetaUb f1 || (flt f0 denTh && fle wHi (fmul ubx.thetaUb denTh))) &&
    (feq ubx.sxUb f2 ||
      fle (sxHarmCubHiFrac sa sigLo sigHi rtXbHi sxShiftHi hbp ubx) ubx.sxUb ||
      (fle (sxHarmCornerFrac xb YMax bp.alphaLo hbp.tauHi sxShiftHi ubx.ua cLo) ubx.sxUb &&
        fle (sxHarmCornerFrac xb YMax bp.alphaLo hbp.tauHi sxShiftHi ubx.ua cHi) ubx.sxUb &&
        fle (sxHarmCornerFrac xb YMax bp.alphaLo hbp.tauHi sxShiftHi ubx.ub cLo) ubx.sxUb &&
        fle (sxHarmCornerFrac xb YMax bp.alphaLo hbp.tauHi sxShiftHi ubx.ub cHi) ubx.sxUb))

@[simp] theorem fastCheckHarmonicUBoxProjAndSx_eq (sa sb sigLo sigHi xb rtXbHi YMax : Frac)
    (hbp : HarmonicBandSpec) (mu0 mu1 wHi : Frac) (ubx : UBoxCert) :
    fastCheckHarmonicUBoxProjAndSx sa sb sigLo sigHi xb rtXbHi YMax hbp mu0 mu1 wHi ubx =
      checkHarmonicUBoxProjAndSx sa sb sigLo sigHi xb rtXbHi YMax hbp mu0 mu1 wHi ubx := by
  unfold fastCheckHarmonicUBoxProjAndSx checkHarmonicUBoxProjAndSx
  simp only [evalF_eq, fminE_eq, fmaxE_eq]

def fastCheckHarmonicUBoxMaster (sa sb sigLo sigHi xa xb : Frac) (hbp : HarmonicBandSpec)
    (tStar mu0 mu1 : Frac) (ubx : UBoxCert) : Bool :=
  let bp := hbp.base
  evalF (fadd f4 (fmul f8_3 ubx.u)) fun gamma =>
  evalF (fadd f15 (fmul f4 ubx.u)) fun D =>
  evalF (fadd mu0 (fmul mu1 sa)) fun mA =>
  evalF (fadd mu0 (fmul mu1 sb)) fun mB =>
  fminE mA mB fun muLo =>
  fmaxE mA mB fun muHi =>
  evalF (fsub f1 (fmul f4_3 ubx.u)) fun linSig =>
  evalF (if fle f0 linSig then fmul linSig bp.sigB else fmul linSig bp.sigA) fun linSigHi =>
  evalF (fsub (fadd f2 (fmul f3_2 bp.sigB)) (fmul f3_8 (fsub f1 hbp.tauHi))) fun c0SlopeHi =>
  evalF (fadd (fsub (fmul c0SlopeHi tStar) f1) linSigHi) fun c0Hi =>
  evalF (fsub
    (fadd (fdiv (fadd (fsub fm3_2 (fmul f2 ubx.u)) (fmul (fmul ubx.u ubx.u) ubx.sxUb)) tStar) gamma)
    (fmul f2 (fmul (fsub f1 hbp.tauHi) ubx.u))) fun cxHi =>
  evalF (fadd cxHi (fmul ubx.Rub ubx.thetaUb)) fun slopeX =>
  evalF (fmul slopeX xa) fun sxA =>
  evalF (fmul slopeX xb) fun sxB =>
  fmaxE sxA sxB fun xTermHi =>
  evalF (fmul f1_3 (fadd (fsub f2 bp.rhoHi) (fmul f2 (fmul hbp.tauLo (fadd xa sa))))) fun dzLo =>
  evalF (fmul f1_3
    (fadd (fadd (fsub f2 bp.rhoLo) (fmul f2 (fmul hbp.tauHi (fadd xb sb))))
      (fmul f2 (fmul (fsub f1 hbp.tauLo) (fmul xb ubx.thetaUb))))) fun dzHi =>
  evalF (fastTermAAtFrac gamma D tStar dzHi ubx.u muLo) fun tALo =>
  evalF (fastTermAAtFrac gamma D tStar dzHi ubx.u muHi) fun tAHi =>
  fmaxE tALo tAHi fun csHi =>
  evalF (if fle f0 csHi then fmul sb csHi else fmul sa csHi) fun termAHi =>
  evalF (fmul (fsub (fmul gamma muLo) (fmul f2 ubx.u)) sigLo) fun bLo =>
  evalF (fmul (fsub (fmul gamma muHi) (fmul f2 ubx.u)) sigHi) fun bHi =>
  evalF (fadd ubx.ua (fmul (fsub f1 bp.invN2Hi) sigLo)) fun asLo =>
  evalF (fadd ubx.ub (fmul (fsub f1 bp.invN2Lo) sigHi)) fun asHi =>
  evalF (fmul hbp.tauLo asLo) fun tlA =>
  evalF (fmul hbp.tauHi asLo) fun thA =>
  fminE tlA thA fun hLo =>
  evalF (fmul hbp.tauLo asHi) fun tlB =>
  evalF (fmul hbp.tauHi asHi) fun thB =>
  fmaxE tlB thB fun hHi0 =>
  evalF (fadd hHi0
    (fmul (fsub f1 hbp.tauLo) (fmul (fsub muHi f1) (fmul ubx.thetaUb sigHi)))) fun hHi =>
  evalF (fmul xa hLo) fun xhLA =>
  evalF (fmul xb hLo) fun xhLB =>
  fminE xhLA xhLB fun xhLo =>
  evalF (fmul xa hHi) fun xhHA =>
  evalF (fmul xb hHi) fun xhHB =>
  fmaxE xhHA xhHB fun xhHi =>
  evalF (fsub (fmul fhalf (fmul (fsub f1 hbp.tauHi) (fmul tStar sigLo)))
    (fmul f4_3 (fmul ubx.u xhHi))) fun cLo =>
  evalF (fsub (fmul fhalf (fmul (fsub f1 hbp.tauLo) (fmul tStar sigHi)))
    (fmul f4_3 (fmul ubx.u xhLo))) fun cHi =>
  evalF (fdiv D tStar) fun D_over_t =>
  evalF (if fle f0 ubx.numBHi then fdiv ubx.numBHi (fadd (fmul D dzLo) tStar)
    else fdiv ubx.numBHi (fadd (fmul D dzHi) tStar)) fun termBHi =>
  fle (numBCornerFrac D_over_t ubx.c0Wit bLo cLo) ubx.numBHi &&
    fle (numBCornerFrac D_over_t ubx.c0Wit bLo cHi) ubx.numBHi &&
    fle (numBCornerFrac D_over_t ubx.c0Wit bHi cLo) ubx.numBHi &&
    fle (numBCornerFrac D_over_t ubx.c0Wit bHi cHi) ubx.numBHi &&
    flt (fadd (fadd c0Hi termAHi) (fadd termBHi xTermHi)) f0

@[simp] theorem fastCheckHarmonicUBoxMaster_eq (sa sb sigLo sigHi xa xb : Frac)
    (hbp : HarmonicBandSpec) (tStar mu0 mu1 : Frac) (ubx : UBoxCert) :
    fastCheckHarmonicUBoxMaster sa sb sigLo sigHi xa xb hbp tStar mu0 mu1 ubx =
      checkHarmonicUBoxMaster sa sb sigLo sigHi xa xb hbp tStar mu0 mu1 ubx := by
  unfold fastCheckHarmonicUBoxMaster checkHarmonicUBoxMaster
  simp only [evalF_eq, fminE_eq, fmaxE_eq, fastTermAAtFrac_eq]

def fastCheckHarmonicUBox (sa sb sigLo sigHi xa xb rtXbHi YMax : Frac) (hbp : HarmonicBandSpec)
    (tStar mu0 mu1 : Frac) (ubx : UBoxCert) : Bool :=
  checkHarmonicUBoxDomains hbp ubx &&
    evalF (fmul fhalf (fsub YMax (fmul hbp.base.alphaLo (ivSqLo ubx.ua ubx.ub)))) fun wJacHi =>
    evalF (wCubHiFrac sb sigLo sigHi xa rtXbHi hbp.base ubx) fun wCubHi =>
    fminE wJacHi wCubHi fun wHi =>
    (flt wHi f0 ||
      (fastCheckHarmonicUBoxResidual sa sb hbp tStar mu0 mu1 ubx &&
        fastCheckHarmonicUBoxProjAndSx sa sb sigLo sigHi xb rtXbHi YMax hbp mu0 mu1 wHi ubx &&
        fastCheckHarmonicUBoxMaster sa sb sigLo sigHi xa xb hbp tStar mu0 mu1 ubx))

@[simp] theorem fastCheckHarmonicUBox_eq (sa sb sigLo sigHi xa xb rtXbHi YMax : Frac)
    (hbp : HarmonicBandSpec) (tStar mu0 mu1 : Frac) (ubx : UBoxCert) :
    fastCheckHarmonicUBox sa sb sigLo sigHi xa xb rtXbHi YMax hbp tStar mu0 mu1 ubx =
      checkHarmonicUBox sa sb sigLo sigHi xa xb rtXbHi YMax hbp tStar mu0 mu1 ubx := by
  unfold fastCheckHarmonicUBox checkHarmonicUBox
  simp only [evalF_eq, fminE_eq, fastCheckHarmonicUBoxResidual_eq,
    fastCheckHarmonicUBoxProjAndSx_eq, fastCheckHarmonicUBoxMaster_eq]

def fastCheckHarmonicUBoxChain (sa sb sigLo sigHi xa xb rtXbHi YMax : Frac)
    (hbp : HarmonicBandSpec) (tStar mu0 mu1 : Frac) (curU : Frac) (uPinHi : Option Frac) :
    List UBoxCert → Bool
  | [] => false
  | [ubx] =>
      let topOk :=
        match uPinHi with
        | some pHi => fle pHi ubx.ub
        | none => fle f0 ubx.ub && fle YMax (fmul hbp.base.alphaLo (fmul ubx.ub ubx.ub))
      fle ubx.ua curU && topOk &&
        fastCheckHarmonicUBox sa sb sigLo sigHi xa xb rtXbHi YMax hbp tStar mu0 mu1 ubx
  | ubx :: rest =>
      fle ubx.ua curU &&
        fastCheckHarmonicUBox sa sb sigLo sigHi xa xb rtXbHi YMax hbp tStar mu0 mu1 ubx &&
        fastCheckHarmonicUBoxChain sa sb sigLo sigHi xa xb rtXbHi YMax hbp tStar mu0 mu1
          ubx.ub uPinHi rest

@[simp] theorem fastCheckHarmonicUBoxChain_eq (sa sb sigLo sigHi xa xb rtXbHi YMax : Frac)
    (hbp : HarmonicBandSpec) (tStar mu0 mu1 curU : Frac) (uPinHi : Option Frac)
    (uboxes : List UBoxCert) :
    fastCheckHarmonicUBoxChain sa sb sigLo sigHi xa xb rtXbHi YMax hbp tStar mu0 mu1 curU
        uPinHi uboxes =
      checkHarmonicUBoxChain sa sb sigLo sigHi xa xb rtXbHi YMax hbp tStar mu0 mu1 curU
        uPinHi uboxes := by
  induction uboxes generalizing curU with
  | nil => rfl
  | cons ubx rest ih =>
    cases rest with
    | nil => simp only [fastCheckHarmonicUBoxChain, checkHarmonicUBoxChain, fastCheckHarmonicUBox_eq]; rfl
    | cons ubx2 rest2 =>
      simp only [fastCheckHarmonicUBoxChain, checkHarmonicUBoxChain, fastCheckHarmonicUBox_eq, ih]

def fastCheckHarmonicXBox (sa sb sigLo sigHi : Frac) (hbp : HarmonicBandSpec)
    (tStar mu0 mu1 : Frac) (box : XBoxCert) : Bool :=
  let bp := hbp.base
  box.xa.posDen && box.xb.posDen && box.rtXbHi.posDen &&
    fle f0 box.xa && fle box.xa box.xb &&
    fle f0 box.rtXbHi && fle box.xb (fmul box.rtXbHi box.rtXbHi) &&
    evalF (fsub (fsub f1 (fmul f2 bp.sigA)) (fmul (fadd f1 bp.invN2Lo) sa)) fun jacBase =>
    evalF (fsub jacBase (fmul f2 box.xa)) fun YMax =>
    match box.uBoxes with
    | [] => flt YMax f0 || (hbp.isDim4Exact && checkDim4HankelPruned sa sb box.xa box.xb)
    | u0 :: _ =>
        (fle u0.ua f0 && fle YMax (fmul bp.alphaLo (fmul u0.ua u0.ua)) &&
          fastCheckHarmonicUBoxChain sa sb sigLo sigHi box.xa box.xb box.rtXbHi YMax hbp
            tStar mu0 mu1 u0.ua none box.uBoxes) ||
        (hbp.isDim4Exact && flt f0 box.xa &&
          let (uPinLo, uPinHi) := dim4UPinBounds sa sb sigLo sigHi box.xa box.xb
          evalF uPinLo fun pLo =>
          evalF uPinHi fun pHi =>
          fle u0.ua pLo &&
            fastCheckHarmonicUBoxChain sa sb sigLo sigHi box.xa box.xb box.rtXbHi YMax hbp
              tStar mu0 mu1 u0.ua (some pHi) box.uBoxes)

@[simp] theorem fastCheckHarmonicXBox_eq (sa sb sigLo sigHi : Frac) (hbp : HarmonicBandSpec)
    (tStar mu0 mu1 : Frac) (box : XBoxCert) :
    fastCheckHarmonicXBox sa sb sigLo sigHi hbp tStar mu0 mu1 box =
      checkHarmonicXBox sa sb sigLo sigHi hbp tStar mu0 mu1 box := by
  unfold fastCheckHarmonicXBox checkHarmonicXBox
  simp only [evalF_eq, fastCheckHarmonicUBoxChain_eq]
  rfl

def fastCheckHarmonicXBoxChain (sa sb sigLo sigHi : Frac) (hbp : HarmonicBandSpec)
    (tStar mu0 mu1 curX xHi : Frac) : List XBoxCert → Bool
  | [] => false
  | [b] =>
      fle b.xa curX && fle xHi b.xb && fastCheckHarmonicXBox sa sb sigLo sigHi hbp tStar mu0 mu1 b
  | b :: rest =>
      fle b.xa curX && fastCheckHarmonicXBox sa sb sigLo sigHi hbp tStar mu0 mu1 b &&
        fastCheckHarmonicXBoxChain sa sb sigLo sigHi hbp tStar mu0 mu1 b.xb xHi rest

@[simp] theorem fastCheckHarmonicXBoxChain_eq (sa sb sigLo sigHi : Frac) (hbp : HarmonicBandSpec)
    (tStar mu0 mu1 curX xHi : Frac) (boxes : List XBoxCert) :
    fastCheckHarmonicXBoxChain sa sb sigLo sigHi hbp tStar mu0 mu1 curX xHi boxes =
      checkHarmonicXBoxChain sa sb sigLo sigHi hbp tStar mu0 mu1 curX xHi boxes := by
  induction boxes generalizing curX with
  | nil => rfl
  | cons b rest ih =>
    cases rest with
    | nil => simp only [fastCheckHarmonicXBoxChain, checkHarmonicXBoxChain, fastCheckHarmonicXBox_eq]
    | cons b2 rest2 =>
      simp only [fastCheckHarmonicXBoxChain, checkHarmonicXBoxChain, fastCheckHarmonicXBox_eq, ih]

def fastCheckHarmonicSStrip (hbp : HarmonicBandSpec) (tStar mu0 mu1 : Frac)
    (prevCaps : List PrevCap) (gTarget : Option Frac) (st : SStripCert) : Bool :=
  st.sa.posDen && st.sb.posDen && st.sigLo.posDen && st.sigHi.posDen &&
    fle f0 st.sa && fle st.sa st.sb && fle st.sb f1 &&
    fle f0 st.sigLo && fle st.sigLo st.sigHi &&
    fle (fmul st.sigLo st.sigLo) st.sa && fle st.sb (fmul st.sigHi st.sigHi) &&
    let (xLo0, xHi0) := harmonicXStripBounds st.sa st.sb hbp prevCaps mu0 mu1 gTarget
    evalF xLo0 fun xLo =>
    evalF xHi0 fun xHi =>
    match st.xBoxes with
    | [] => flt xHi xLo
    | _ => fastCheckHarmonicXBoxChain st.sa st.sb st.sigLo st.sigHi hbp tStar mu0 mu1 xLo xHi st.xBoxes

@[simp] theorem fastCheckHarmonicSStrip_eq (hbp : HarmonicBandSpec) (tStar mu0 mu1 : Frac)
    (prevCaps : List PrevCap) (gTarget : Option Frac) (st : SStripCert) :
    fastCheckHarmonicSStrip hbp tStar mu0 mu1 prevCaps gTarget st =
      checkHarmonicSStrip hbp tStar mu0 mu1 prevCaps gTarget st := by
  unfold fastCheckHarmonicSStrip checkHarmonicSStrip
  simp only [evalF_eq, fastCheckHarmonicXBoxChain_eq]
  rfl

def fastCheckHarmonicSStripSegment (hbp : HarmonicBandSpec) (tStar mu0 mu1 : Frac)
    (prevCaps : List PrevCap) (gTarget : Option Frac) (curS endS : Frac) :
    List SStripCert → Bool
  | [] => (curS.num == endS.num) && (curS.den == endS.den)
  | st :: rest =>
      feq st.sa curS && fastCheckHarmonicSStrip hbp tStar mu0 mu1 prevCaps gTarget st &&
        fastCheckHarmonicSStripSegment hbp tStar mu0 mu1 prevCaps gTarget st.sb endS rest

@[simp] theorem fastCheckHarmonicSStripSegment_eq (hbp : HarmonicBandSpec) (tStar mu0 mu1 : Frac)
    (prevCaps : List PrevCap) (gTarget : Option Frac) (curS endS : Frac)
    (xs : List SStripCert) :
    fastCheckHarmonicSStripSegment hbp tStar mu0 mu1 prevCaps gTarget curS endS xs =
      checkHarmonicSStripSegment hbp tStar mu0 mu1 prevCaps gTarget curS endS xs := by
  induction xs generalizing curS with
  | nil => rfl
  | cons st rest ih =>
    simp only [fastCheckHarmonicSStripSegment, checkHarmonicSStripSegment,
      fastCheckHarmonicSStrip_eq, ih]

theorem fastCheckHarmonicSStripSegment_append {hbp : HarmonicBandSpec} {tStar mu0 mu1 : Frac}
    {prevCaps : List PrevCap} {gTarget : Option Frac} {s0 s1 s2 : Frac}
    {xs ys : List SStripCert}
    (h1 : fastCheckHarmonicSStripSegment hbp tStar mu0 mu1 prevCaps gTarget s0 s1 xs = true)
    (h2 : fastCheckHarmonicSStripSegment hbp tStar mu0 mu1 prevCaps gTarget s1 s2 ys = true) :
    fastCheckHarmonicSStripSegment hbp tStar mu0 mu1 prevCaps gTarget s0 s2 (xs ++ ys) = true := by
  rw [fastCheckHarmonicSStripSegment_eq] at h1 h2 ⊢
  exact checkHarmonicSStripSegment_append h1 h2

theorem fastCheckHarmonicSStripSegment_to_chain {hbp : HarmonicBandSpec} {tStar mu0 mu1 : Frac}
    {prevCaps : List PrevCap} {gTarget : Option Frac}
    {xs : List SStripCert}
    (h : fastCheckHarmonicSStripSegment hbp tStar mu0 mu1 prevCaps gTarget ⟨0, 1⟩ ⟨1, 1⟩ xs = true) :
    checkHarmonicSStripChain hbp tStar mu0 mu1 prevCaps gTarget Frac.f0 xs = true := by
  rw [fastCheckHarmonicSStripSegment_eq] at h
  exact checkHarmonicSStripSegment_to_chain h

def fastCheckHarmonicXBoxSeg (sa sb sigLo sigHi : Frac) (hbp : HarmonicBandSpec)
    (tStar mu0 mu1 curX endX : Frac) : List XBoxCert → Bool
  | [] => false
  | [b] =>
      Frac.fle b.xa curX && (b.xb.num == endX.num) && (b.xb.den == endX.den) &&
        fastCheckHarmonicXBox sa sb sigLo sigHi hbp tStar mu0 mu1 b
  | b :: b2 :: rest =>
      Frac.fle b.xa curX && fastCheckHarmonicXBox sa sb sigLo sigHi hbp tStar mu0 mu1 b &&
        fastCheckHarmonicXBoxSeg sa sb sigLo sigHi hbp tStar mu0 mu1 b.xb endX (b2 :: rest)

theorem fastCheckHarmonicXBoxSeg_append {sa sb sigLo sigHi : Frac} {hbp : HarmonicBandSpec}
    {tStar mu0 mu1 x0 x1 x2 : Frac} {xs ys : List XBoxCert}
    (h1 : fastCheckHarmonicXBoxSeg sa sb sigLo sigHi hbp tStar mu0 mu1 x0 x1 xs = true)
    (h2 : fastCheckHarmonicXBoxSeg sa sb sigLo sigHi hbp tStar mu0 mu1 x1 x2 ys = true) :
    fastCheckHarmonicXBoxSeg sa sb sigLo sigHi hbp tStar mu0 mu1 x0 x2 (xs ++ ys) = true := by
  induction xs generalizing x0 with
  | nil => cases h1
  | cons b rest ih =>
    cases rest with
    | nil =>
      cases ys with
      | nil => cases h2
      | cons y0 yrest =>
        simp only [fastCheckHarmonicXBoxSeg, List.singleton_append, Bool.and_eq_true,
          beq_iff_eq] at h1 ⊢
        have hxb : b.xb = x1 := by
          cases hbx : b.xb; cases hx1 : x1
          simp_all
        rw [hxb]
        exact ⟨⟨h1.1.1.1, h1.2⟩, h2⟩
    | cons b2 rest2 =>
      simp only [fastCheckHarmonicXBoxSeg, List.cons_append, Bool.and_eq_true] at h1 ⊢
      exact ⟨h1.1, ih h1.2⟩

theorem fastCheckHarmonicXBoxSeg_to_chain {sa sb sigLo sigHi : Frac}
    {hbp : HarmonicBandSpec} {tStar mu0 mu1 curX endX xHi : Frac} {xs : List XBoxCert}
    (hSeg : fastCheckHarmonicXBoxSeg sa sb sigLo sigHi hbp tStar mu0 mu1 curX endX xs = true)
    (hEnd : Frac.fle xHi endX = true) :
    fastCheckHarmonicXBoxChain sa sb sigLo sigHi hbp tStar mu0 mu1 curX xHi xs = true := by
  induction xs generalizing curX with
  | nil => cases hSeg
  | cons b rest ih =>
    cases rest with
    | nil =>
      simp only [fastCheckHarmonicXBoxSeg, fastCheckHarmonicXBoxChain, Bool.and_eq_true,
        beq_iff_eq] at hSeg ⊢
      have hxb : b.xb = endX := by
        cases hbx : b.xb; cases hend : endX
        simp_all
      rw [hxb]
      exact ⟨⟨hSeg.1.1.1, hEnd⟩, hSeg.2⟩
    | cons b2 rest2 =>
      simp only [fastCheckHarmonicXBoxSeg, fastCheckHarmonicXBoxChain, Bool.and_eq_true] at hSeg ⊢
      exact ⟨hSeg.1, ih hSeg.2⟩

def fastStripXLo (hbp : HarmonicBandSpec) (mu0 mu1 : Frac)
    (prevCaps : List PrevCap) (gTarget : Option Frac) (sa sb : Frac) : Frac :=
  (harmonicXStripBounds sa sb hbp prevCaps mu0 mu1 gTarget).1

def fastCheckHarmonicSStripHead (hbp : HarmonicBandSpec) (mu0 mu1 : Frac)
    (prevCaps : List PrevCap) (gTarget : Option Frac)
    (sa sb sigLo sigHi endX : Frac) : Bool :=
  Frac.feq sa sa &&
    sa.posDen && sb.posDen && sigLo.posDen && sigHi.posDen &&
    Frac.fle Frac.f0 sa && Frac.fle sa sb && Frac.fle sb Frac.f1 &&
    Frac.fle Frac.f0 sigLo && Frac.fle sigLo sigHi &&
    Frac.fle (Frac.fmul sigLo sigLo) sa && Frac.fle sb (Frac.fmul sigHi sigHi) &&
    Frac.fle (harmonicXStripBounds sa sb hbp prevCaps mu0 mu1 gTarget).2 endX

theorem fastCheckHarmonicSStripSegment_single_of_xbox_seg
    {hbp : HarmonicBandSpec} {tStar mu0 mu1 : Frac}
    {prevCaps : List PrevCap} {gTarget : Option Frac}
    {sa sb sigLo sigHi endX : Frac} {xs : List XBoxCert}
    (hHead : fastCheckHarmonicSStripHead hbp mu0 mu1 prevCaps gTarget sa sb sigLo sigHi endX = true)
    (hSeg : fastCheckHarmonicXBoxSeg sa sb sigLo sigHi hbp tStar mu0 mu1
      (fastStripXLo hbp mu0 mu1 prevCaps gTarget sa sb) endX xs = true) :
    fastCheckHarmonicSStripSegment hbp tStar mu0 mu1 prevCaps gTarget sa sb
      [SStripCert.mk sa sb sigLo sigHi xs] = true := by
  cases xs with
  | nil => cases hSeg
  | cons b0 rest =>
    simp only [fastCheckHarmonicSStripHead, Bool.and_eq_true] at hHead
    have hChain := fastCheckHarmonicXBoxSeg_to_chain hSeg hHead.2
    dsimp only [fastStripXLo] at hChain
    simp only [fastCheckHarmonicSStripSegment, fastCheckHarmonicSStrip, evalF_eq,
      Bool.and_eq_true, beq_self_eq_true]
    simp_all

end TruthMines.ChernMinimalHypersurfaceSecondGap
