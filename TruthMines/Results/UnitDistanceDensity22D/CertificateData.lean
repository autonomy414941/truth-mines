module

public import TruthMines.Results.UnitDistanceDensity22D.IntervalChecker
public import TruthMines.Results.UnitDistanceDensity24D.CertificateData

/-!
# Rational Planar-Hypermetric Dual Certificate Data for `m₁(ℝ²²) ≤ 327 / 1000000000`

Exact integer parameters at denominator `W_DEN = 10^13` (`bBoundNum = 3270000`, so
`B = 327 / 1000000000 = 0.000000327 < 1 / 3058103`) combining the eleven-rung spherical Bessel
scale-derivative ladder `(Ω₂₂, Ω₂₀, Ω₁₈, Ω₁₆, Ω₁₄, Ω₁₂, Ω₁₀, Ω₈, Ω₆, Ω₄, J₂)` with two dyadic
collinear three-point hypermetric cuts (`(1/128, 3/128)` and `(1/64, 1/64)`) across five rational
radii `[1/128, 3/128, 1/64, 1/32, 1]` and asymptotic tail cutoff `sTail = 52` (`tTail = 2704`).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.UnitDistanceDensity22D

open TruthMines.Core.Verification.KernelFixedPoint
open TruthMines.UnitDistanceDensity24D

def cert22DGlobal : GlobalCert22D where
  bBoundNum := 3270000
  c22 := ⟨false, 13683878307226⟩
  c20 := ⟨true, 45085858541383⟩
  c18 := ⟨false, 82727600434748⟩
  c16 := ⟨true, 80550441902491⟩
  c14 := ⟨false, 54947279019988⟩
  c12 := ⟨true, 21249686293089⟩
  c10 := ⟨false, 6271957953833⟩
  c8 := ⟨true, 844649922899⟩
  c6 := ⟨false, 102206126466⟩
  c4 := ⟨true, 2288452399⟩
  cBesselTwo := ⟨true, 78382792⟩
  rads := [
    ⟨1, 128, 2199023255552, ⟨false, 2558110⟩⟩,
    ⟨1, 64, 4398046511104, ⟨false, 1248612⟩⟩,
    ⟨3, 128, 6597069766656, ⟨false, 2558110⟩⟩,
    ⟨1, 32, 8796093022208, ⟨true, 3182416⟩⟩,
    ⟨1, 1, 281474976710656, ⟨false, 27367756614452⟩⟩
  ]
  cuts := [
    { -- dyadic collinear three-point hypermetric cut (1 of 2)
      arity := 3
      coordDen := 128
      pts := [(⟨false, 0⟩, ⟨false, 0⟩), (⟨false, 1⟩, ⟨false, 0⟩), (⟨false, 4⟩, ⟨false, 0⟩)]
      bs := [⟨false, 1⟩, ⟨true, 1⟩, ⟨false, 1⟩]
      weightNum := 1279055
      distIdxMat := [
        [0, 1, 4],
        [1, 0, 3],
        [4, 3, 0]
      ]
    },
    { -- dyadic collinear three-point hypermetric cut (2 of 2)
      arity := 3
      coordDen := 128
      pts := [(⟨false, 0⟩, ⟨false, 0⟩), (⟨false, 2⟩, ⟨false, 0⟩), (⟨false, 4⟩, ⟨false, 0⟩)]
      bs := [⟨false, 1⟩, ⟨true, 1⟩, ⟨false, 1⟩]
      weightNum := 312153
      distIdxMat := [
        [0, 2, 4],
        [2, 0, 2],
        [4, 2, 0]
      ]
    }
  ]
  zZeroScaled := 3357584
  mQuadUb := 18952683750864
  errG := 7136233145839612
  errL := 300582997899978760
  sTail := 52

theorem cert22DGlobal_valid : checkGlobalCert22D cert22DGlobal = true := by
  decide +kernel

/-! ### Call-by-Value Forced Kernel Evaluator Equivalent to `checkBandChain22D` -/

private theorem shiftRight_136_div_eq22D (X d : Nat) :
    Nat.div (Nat.shiftRight X 136) d = Nat.div X (Nat.mul d B_SER) := by
  change (X >>> 136) / d = X / (d * B_SER)
  rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
  have hb : (2 ^ 136 : Nat) = B_SER := by decide +kernel
  rw [hb, Nat.mul_comm]

private theorem shiftRight_96_eq22D (X : Nat) :
    Nat.shiftRight X 96 = Nat.div X SER_TO_EVAL := by
  change X >>> 96 = X / SER_TO_EVAL
  rw [Nat.shiftRight_eq_div_pow]
  have hpow : (2 ^ 96 : Nat) = SER_TO_EVAL := by decide +kernel
  rw [hpow]

private theorem shiftRight_136_eq22D (X : Nat) :
    Nat.shiftRight X 136 = Nat.div X B_SER := by
  change X >>> 136 = X / B_SER
  rw [Nat.shiftRight_eq_div_pow]
  have hpow : (2 ^ 136 : Nat) = B_SER := by decide +kernel
  rw [hpow]

private theorem fastPosHornerShift_eq22D (w : Nat) :
    ∀ ds : List Nat, fastPosHornerShift w ds = evalPosHorner w ds
  | [] => rfl
  | d :: ds => by
    simp only [fastPosHornerShift, evalPosHorner, fastPosHornerShift_eq22D w ds, shiftRight_136_div_eq22D]
    rfl

private theorem fastHorner_om20Even_eq22D (w : Nat) :
    fastHorner_om20Even w = evalPosHorner w om20EvenDens := by
  rw [← fastPosHornerShift_eq22D]; rfl

private theorem fastHorner_om20Odd_eq22D (w : Nat) :
    fastHorner_om20Odd w = evalPosHorner w om20OddDens := by
  rw [← fastPosHornerShift_eq22D]; rfl

private theorem fastHorner_om22Even_eq22D (w : Nat) :
    fastHorner_om22Even w = evalPosHorner w om22EvenDens := by
  rw [← fastPosHornerShift_eq22D]; rfl

private theorem fastHorner_om22Odd_eq22D (w : Nat) :
    fastHorner_om22Odd w = evalPosHorner w om22OddDens := by
  rw [← fastPosHornerShift_eq22D]; rfl

private theorem finishSeriesUW_eq22D (nuPlus1 : Nat) (evenDens oddDens : List Nat) (u w : Nat) :
    finishSeriesUW nuPlus1 (evalPosHorner w evenDens) (evalPosHorner w oddDens) u =
      evalSeriesUW nuPlus1 evenDens oddDens u w := by
  unfold finishSeriesUW evalSeriesUW sOfNat
  simp only [shiftRight_136_div_eq22D, shiftRight_96_eq22D]

private theorem congr3_eq22D {α β γ δ : Type} (F : α → β → γ → δ)
    {a₁ a₂ : α} {b₁ b₂ : β} {c₁ c₂ : γ}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) :
    F a₁ b₁ c₁ = F a₂ b₂ c₂ := by
  subst ha; subst hb; subst hc; rfl

def letOm2022UW (u w : Nat) : Bool × SInt × SInt :=
  (true,
    finishSeriesUW 10 (fastHorner_om20Even w) (fastHorner_om20Odd w) u,
    finishSeriesUW 11 (fastHorner_om22Even w) (fastHorner_om22Odd w) u)

private theorem letOm2022UW_eq (u w : Nat) : letOm2022UW u w = refOm2022Series22D u w := by
  unfold letOm2022UW refOm2022Series22D
  simp only [fastHorner_om20Even_eq22D, fastHorner_om20Odd_eq22D,
    fastHorner_om22Even_eq22D, fastHorner_om22Odd_eq22D, finishSeriesUW_eq22D]

def letOm2022 (rNum rDen rHi t0Num : Nat) : Bool × SInt × SInt :=
  evalOm20Om22With22D letOm2022UW (fun x => Nat.shiftRight x 136) letHankel rNum rDen rHi t0Num

theorem letOm2022_eq (rNum rDen rHi t0Num : Nat) :
    letOm2022 rNum rDen rHi t0Num = evalOm20Om22Nat rNum rDen rHi t0Num :=
  congr3_eq22D
    (fun a b c => evalOm20Om22With22D a b c rNum rDen rHi t0Num)
    (funext fun u => funext (letOm2022UW_eq u))
    (funext shiftRight_136_eq22D)
    (funext fun a => funext fun b => funext fun c => funext (letHankel_eq a b c))

def letUnit22D (t0Num : Nat) :
    Bool × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt :=
  let (ok, j1, j2, om4, om6, om8, om10, om12, om14, om16, om18, om20, _) := letUnit t0Num
  (ok, j1, j2, om4, om6, om8, om10, om12, om14, om16, om18, om20)

theorem letUnit22D_eq (t0Num : Nat) :
    letUnit22D t0Num = evalUnitBessel22D t0Num := by
  unfold letUnit22D evalUnitBessel22D
  rw [letUnit_eq]

def letAccum22D (t0Num tLoNum : Nat) :
    List RationalRadius → SInt → SInt → Nat → Nat → Bool × SInt × SInt × Nat × Nat
  | [], gAcc, lAcc, constAcc, decayAcc => (true, gAcc, lAcc, constAcc, decayAcc)
  | r :: rs, gAcc, lAcc, constAcc, decayAcc =>
    let (ok, om20, om22) := letOm2022 r.rNum r.rDen r.rHi t0Num
    if !ok then (false, sZero, sZero, 0, 0) else
    let gNext := sAdd gAcc (sMul r.alpha om22)
    let lNext := sAdd lAcc (sMul (sMulNat r.alpha 20) (sAdd om20 (sNeg om22)))
    if Nat.ble (Nat.mul (Nat.mul 16 T_GRID) r.rDen) (Nat.mul r.rNum tLoNum) then
      letAccum22D t0Num tLoNum rs gNext lNext constAcc (Nat.add decayAcc (Nat.mul 3 r.alpha.mag))
    else
      let rCurv := cdivNat (Nat.mul r.alpha.mag (Nat.mul r.rNum r.rNum)) (Nat.mul 4 (Nat.mul r.rDen r.rDen))
      letAccum22D t0Num tLoNum rs gNext lNext (Nat.add constAcc rCurv) decayAcc

private theorem accum_step_eq22D {α : Type}
    (p₁ p₂ : Bool × SInt × SInt) (hp : p₁ = p₂)
    (z : α) (cond : Bool)
    (mkT₁ mkT₂ mkF₁ mkF₂ : SInt → SInt → α)
    (hT : ∀ x y, mkT₁ x y = mkT₂ x y)
    (hF : ∀ x y, mkF₁ x y = mkF₂ x y) :
    (let (ok, x, y) := p₁; if !ok then z else if cond then mkT₁ x y else mkF₁ x y) =
    (let (ok, x, y) := p₂; if !ok then z else if cond then mkT₂ x y else mkF₂ x y) := by
  subst hp
  rcases p₁ with ⟨_ | _, x, y⟩
  · rfl
  · cases cond
    · exact hF x y
    · exact hT x y

theorem letAccum22D_eq (t0Num tLoNum : Nat) :
    ∀ (rs : List RationalRadius) (gAcc lAcc : SInt) (cAcc dAcc : Nat),
      letAccum22D t0Num tLoNum rs gAcc lAcc cAcc dAcc =
        accumRadiiMidpoint22D t0Num tLoNum rs gAcc lAcc cAcc dAcc
  | [], _, _, _, _ => rfl
  | r :: rs, gAcc, lAcc, cAcc, dAcc =>
    accum_step_eq22D
      (letOm2022 r.rNum r.rDen r.rHi t0Num)
      (evalOm20Om22Nat r.rNum r.rDen r.rHi t0Num)
      (letOm2022_eq r.rNum r.rDen r.rHi t0Num)
      (false, sZero, sZero, 0, 0)
      (Nat.ble (Nat.mul (Nat.mul 16 T_GRID) r.rDen) (Nat.mul r.rNum tLoNum))
      (fun om20 om22 =>
        letAccum22D t0Num tLoNum rs
          (sAdd gAcc (sMul r.alpha om22))
          (sAdd lAcc (sMul (sMulNat r.alpha 20) (sAdd om20 (sNeg om22))))
          cAcc (Nat.add dAcc (Nat.mul 3 r.alpha.mag)))
      (fun om20 om22 =>
        accumRadiiMidpoint22D t0Num tLoNum rs
          (sAdd gAcc (sMul r.alpha om22))
          (sAdd lAcc (sMul (sMulNat r.alpha 20) (sAdd om20 (sNeg om22))))
          cAcc (Nat.add dAcc (Nat.mul 3 r.alpha.mag)))
      (fun om20 om22 =>
        letAccum22D t0Num tLoNum rs
          (sAdd gAcc (sMul r.alpha om22))
          (sAdd lAcc (sMul (sMulNat r.alpha 20) (sAdd om20 (sNeg om22))))
          (Nat.add cAcc (cdivNat (Nat.mul r.alpha.mag (Nat.mul r.rNum r.rNum)) (Nat.mul 4 (Nat.mul r.rDen r.rDen))))
          dAcc)
      (fun om20 om22 =>
        accumRadiiMidpoint22D t0Num tLoNum rs
          (sAdd gAcc (sMul r.alpha om22))
          (sAdd lAcc (sMul (sMulNat r.alpha 20) (sAdd om20 (sNeg om22))))
          (Nat.add cAcc (cdivNat (Nat.mul r.alpha.mag (Nat.mul r.rNum r.rNum)) (Nat.mul 4 (Nat.mul r.rDen r.rDen))))
          dAcc)
      (fun _ _ => letAccum22D_eq t0Num tLoNum rs _ _ _ _)
      (fun _ _ => letAccum22D_eq t0Num tLoNum rs _ _ _ _)

def fastMidpoint22D (cert : GlobalCert22D) (t0Num hNum : Nat) : Bool :=
  checkMidpointWith22D letSqrt letUnit22D letAccum22D cert t0Num hNum

theorem fastMidpoint22D_eq (cert : GlobalCert22D) (t0Num hNum : Nat) :
    fastMidpoint22D cert t0Num hNum = checkMidpointAt22D cert t0Num hNum :=
  congr3_eq22D
    (fun a b c => checkMidpointWith22D a b c cert t0Num hNum)
    (funext letSqrt_eq)
    (funext letUnit22D_eq)
    (funext fun t0 => funext fun tLo => funext fun rs => funext fun g => funext fun l =>
      funext fun c => funext (letAccum22D_eq t0 tLo rs g l c))

def fastBandChain22D (cert : GlobalCert22D) : Nat → Nat → List Nat → Bool
  | cur, targetEnd, [] => Nat.beq cur targetEnd
  | cur, targetEnd, h :: hs =>
    Nat.ble T_HALF cur &&
    fastMidpoint22D cert (Nat.add cur h) h &&
    forceNat (Nat.add cur (Nat.mul 2 h)) (fun nxt => fastBandChain22D cert nxt targetEnd hs)

theorem fastBandChain22D_eq (cert : GlobalCert22D) :
    ∀ (cur targetEnd : Nat) (hs : List Nat),
      fastBandChain22D cert cur targetEnd hs = checkBandChain22D cert cur targetEnd hs
  | cur, targetEnd, [] => rfl
  | cur, targetEnd, h :: hs => by
    simp only [fastBandChain22D, checkBandChain22D, forceNat_eq, fastMidpoint22D_eq,
      fastBandChain22D_eq cert (Nat.add cur (Nat.mul 2 h)) targetEnd hs]

theorem checkBandChain22D_of_fast {cert : GlobalCert22D} {cur targetEnd : Nat} {hs : List Nat}
    (h : fastBandChain22D cert cur targetEnd hs = true) :
    checkBandChain22D cert cur targetEnd hs = true := by
  rwa [← fastBandChain22D_eq]

theorem checkBandChain22D_append (cert : GlobalCert22D) (cur mid targetEnd : Nat)
    (hsFirst hsSecond : List Nat)
    (hFirst : checkBandChain22D cert cur mid hsFirst = true)
    (hSecond : checkBandChain22D cert mid targetEnd hsSecond = true) :
    checkBandChain22D cert cur targetEnd (hsFirst ++ hsSecond) = true := by
  induction hsFirst generalizing cur with
  | nil =>
    have hcm : cur = mid := Nat.beq_eq.mp hFirst
    subst hcm
    exact hSecond
  | cons h hs ih =>
    simp only [List.cons_append, checkBandChain22D, Bool.and_eq_true] at hFirst ⊢
    exact ⟨hFirst.1, ih (Nat.add cur (Nat.mul 2 h)) hFirst.2⟩

end TruthMines.UnitDistanceDensity22D
