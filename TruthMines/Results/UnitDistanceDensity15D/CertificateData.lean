module

public import TruthMines.Results.UnitDistanceDensity15D.IntervalChecker

/-!
# Rational Dual Certificate Data for `m₁(ℝ¹⁵) ≤ 2023 / 50000000`
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.UnitDistanceDensity15D

def cert15D : GlobalCert15D where
  bBoundNum := 40460000
  c15 := sOfNat 1314008889749
  c13 := sNegNat 2320215354812
  c11 := sOfNat 2791144752590
  c9 := sNegNat 1198057393337
  c7 := sOfNat 446124413953
  c5 := sNegNat 37143240015
  c3 := sOfNat 4097471877
  zZeroScaled := 3500634
  mQuadUb := 725463185642
  smallRQuad2 := 74938
  unitA2Mag := 2628017779498
  errG := 567763535176740
  errL := 10986574269962570
  tTail := 2800
  cuts := [
    { iNum := 1, jNum := 21, coordDen := 256, weightNum := 3467573, idx1 := 0, idx2 := 15, idxSum := 16 },
    { iNum := 2, jNum := 20, coordDen := 256, weightNum := 3510540, idx1 := 1, idx2 := 14, idxSum := 16 },
    { iNum := 3, jNum := 20, coordDen := 256, weightNum := 3102983, idx1 := 2, idx2 := 14, idxSum := 17 },
    { iNum := 4, jNum := 19, coordDen := 256, weightNum := 4448214, idx1 := 3, idx2 := 13, idxSum := 17 },
    { iNum := 5, jNum := 19, coordDen := 256, weightNum := 900378, idx1 := 4, idx2 := 13, idxSum := 18 },
    { iNum := 6, jNum := 18, coordDen := 256, weightNum := 7072369, idx1 := 5, idx2 := 12, idxSum := 18 },
    { iNum := 8, jNum := 17, coordDen := 256, weightNum := 2946348, idx1 := 6, idx2 := 11, idxSum := 19 },
    { iNum := 9, jNum := 16, coordDen := 256, weightNum := 6019475, idx1 := 7, idx2 := 10, idxSum := 19 },
    { iNum := 11, jNum := 15, coordDen := 256, weightNum := 7241803, idx1 := 8, idx2 := 9, idxSum := 20 }
  ]
  rads := [
    { rNum := 1, rDen := 256, rHi := 1099511627776, alpha := sOfNat 6935146 },
    { rNum := 1, rDen := 128, rHi := 2199023255552, alpha := sOfNat 7021080 },
    { rNum := 3, rDen := 256, rHi := 3298534883328, alpha := sOfNat 6205966 },
    { rNum := 1, rDen := 64, rHi := 4398046511104, alpha := sOfNat 8896428 },
    { rNum := 5, rDen := 256, rHi := 5497558138880, alpha := sOfNat 1800756 },
    { rNum := 3, rDen := 128, rHi := 6597069766656, alpha := sOfNat 14144738 },
    { rNum := 1, rDen := 32, rHi := 8796093022208, alpha := sOfNat 5892696 },
    { rNum := 9, rDen := 256, rHi := 9895604649984, alpha := sOfNat 12038950 },
    { rNum := 11, rDen := 256, rHi := 12094627905536, alpha := sOfNat 14483606 },
    { rNum := 15, rDen := 256, rHi := 16492674416640, alpha := sOfNat 14483606 },
    { rNum := 1, rDen := 16, rHi := 17592186044416, alpha := sOfNat 12038950 },
    { rNum := 17, rDen := 256, rHi := 18691697672192, alpha := sOfNat 5892696 },
    { rNum := 9, rDen := 128, rHi := 19791209299968, alpha := sOfNat 14144738 },
    { rNum := 19, rDen := 256, rHi := 20890720927744, alpha := sOfNat 10697184 },
    { rNum := 5, rDen := 64, rHi := 21990232555520, alpha := sOfNat 13227046 },
    { rNum := 21, rDen := 256, rHi := 23089744183296, alpha := sOfNat 6935146 },
    { rNum := 11, rDen := 128, rHi := 24189255811072, alpha := sNegNat 13956226 },
    { rNum := 23, rDen := 256, rHi := 25288767438848, alpha := sNegNat 15102394 },
    { rNum := 3, rDen := 32, rHi := 26388279066624, alpha := sNegNat 15945494 },
    { rNum := 25, rDen := 256, rHi := 27487790694400, alpha := sNegNat 17931646 },
    { rNum := 13, rDen := 128, rHi := 28587302322176, alpha := sNegNat 14483606 },
    { rNum := 1, rDen := 1, rHi := 281474976710656, alpha := sOfNat 2628017779498 }
  ]

theorem cert15D_global_ok : checkGlobalCert15D cert15D = true := by decide +kernel


/-! ### Call-by-Value Forced Kernel Evaluator Equivalent to `checkBandChain15D` -/

def forceNat {α : Type} (x : Nat) (fk : Nat → α) : α :=
  match x with
  | 0 => fk 0
  | n + 1 => fk (Nat.add n 1)

@[simp] theorem forceNat_eq {α : Type} (x : Nat) (fk : Nat → α) : forceNat x fk = fk x := by
  cases x <;> rfl

def forceSInt {α : Type} (s : SInt) (fk : SInt → α) : α :=
  match s with
  | ⟨false, 0⟩ => fk ⟨false, 0⟩
  | ⟨false, m + 1⟩ => fk ⟨false, Nat.add m 1⟩
  | ⟨true, 0⟩ => fk ⟨true, 0⟩
  | ⟨true, m + 1⟩ => fk ⟨true, Nat.add m 1⟩

@[simp] theorem forceSInt_eq {α : Type} (s : SInt) (fk : SInt → α) : forceSInt s fk = fk s := by
  rcases s with ⟨_ | _, _ | m⟩ <;> rfl

def forceSinCos {α : Type} (sc : SinCosVal) (fk : Bool → Bool → Nat → Bool → Nat → α) : α :=
  match sc with
  | ⟨ok, sn, sm, cn, cm⟩ =>
    forceNat sm fun sm' =>
    forceNat cm fun cm' =>
    fk ok sn sm' cn cm'

@[simp] theorem forceSinCos_eq {α : Type} (sc : SinCosVal)
    (fk : Bool → Bool → Nat → Bool → Nat → α) :
    forceSinCos sc fk = fk sc.ok sc.sinNeg sc.sinMag sc.cosNeg sc.cosMag := by
  rcases sc with ⟨ok, sn, sm, cn, cm⟩
  simp only [forceSinCos, forceNat_eq]

private theorem shiftRight_60_div_eq (X d : Nat) :
    Nat.div (Nat.shiftRight X 60) d = Nat.div X (Nat.mul d B_SER) := by
  change (X >>> 60) / d = X / (d * B_SER)
  rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
  have hb : (2 ^ 60 : Nat) = B_SER := by decide +kernel
  rw [hb, Nat.mul_comm]

private theorem shiftRight_60_eq (X : Nat) :
    Nat.shiftRight X 60 = Nat.div X B_SER := by
  change X >>> 60 = X / B_SER
  rw [Nat.shiftRight_eq_div_pow]
  have hb : (2 ^ 60 : Nat) = B_SER := by decide +kernel
  rw [hb]

private theorem shiftLeft_60_eq (X : Nat) :
    Nat.shiftLeft X 60 = Nat.mul B_SER X := by
  change X <<< 60 = B_SER * X
  rw [Nat.shiftLeft_eq]
  have hb : (2 ^ 60 : Nat) = B_SER := by decide +kernel
  rw [hb, Nat.mul_comm]

private theorem shiftRight_23_eq (X : Nat) :
    Nat.shiftRight X 23 = Nat.div X SER_TO_EVAL := by
  change X >>> 23 = X / SER_TO_EVAL
  rw [Nat.shiftRight_eq_div_pow]
  have hb : (2 ^ 23 : Nat) = SER_TO_EVAL := by decide +kernel
  rw [hb]

def fastPosHorner (w : Nat) : List Nat → Nat
  | [] => 1152921504606846976
  | d :: ds =>
    Nat.add 1152921504606846976 (Nat.div (Nat.shiftRight (Nat.mul w (fastPosHorner w ds)) 60) d)

@[simp] theorem fastPosHorner_eq (w : Nat) :
    ∀ ds : List Nat, fastPosHorner w ds = evalPosHorner w ds
  | [] => rfl
  | d :: ds => by
    simp only [fastPosHorner, evalPosHorner, fastPosHorner_eq w ds, shiftRight_60_div_eq]
    rfl

def fastSeriesEval15D (d u w : Nat) : SInt :=
  forceNat (fastPosHorner w (evenDensOf d)) fun ev =>
  forceNat (Nat.div (Nat.shiftRight (Nat.mul u (fastPosHorner w (oddDensOf d))) 60) d) fun od =>
  if Nat.ble od ev then sOfNat (Nat.shiftRight (Nat.sub ev od) 23)
  else ⟨true, Nat.shiftRight (Nat.sub od ev) 23⟩

@[simp] theorem fastSeriesEval15D_eq (d u w : Nat) :
    fastSeriesEval15D d u w = evalSeriesEval15D d u w := by
  unfold fastSeriesEval15D evalSeriesEval15D
  simp only [forceNat_eq, fastPosHorner_eq, shiftRight_60_div_eq, shiftRight_23_eq]

def fastOmegaLarge15D (d n dy : Nat) (sVal cVal : SInt) : SInt :=
  if Nat.beq d 3 then
    sTdivNat (sMulNat sVal (Nat.mul dy LO_TO_EVAL)) n
  else
    forceNat (Nat.mul n n) fun n2 =>
    forceNat (Nat.mul dy dy) fun dy2 =>
    if Nat.beq d 5 then
      let inner := sSub (sMulNat sVal dy) (sMulNat cVal n)
      sTdivNat (sMulNat inner (Nat.mul 3 (Nat.mul dy2 LO_TO_EVAL))) (Nat.mul n2 n)
    else if Nat.beq d 7 then
      let pSin := sDiffNat (Nat.mul 3 dy2) n2
      let inner := sSub (sMul (sMulNat sVal dy) pSin)
                        (sMulNat cVal (Nat.mul 3 (Nat.mul n dy2)))
      sTdivNat (sMulNat inner (Nat.mul 15 (Nat.mul dy2 LO_TO_EVAL)))
               (Nat.mul (Nat.mul n2 n2) n)
    else
      forceNat (Nat.mul dy2 dy2) fun dy4 =>
      forceNat (Nat.mul n2 n2) fun n4 =>
      if Nat.beq d 9 then
        let pSin := sDiffNat (Nat.mul 15 dy2) (Nat.mul 6 n2)
        let pCos := sDiffNat (Nat.mul 15 dy2) n2
        let inner := sSub (sMul (sMulNat sVal dy) pSin)
                          (sMul (sMulNat cVal n) pCos)
        sTdivNat (sMulNat inner (Nat.mul 105 (Nat.mul dy4 LO_TO_EVAL)))
                 (Nat.mul (Nat.mul n4 n2) n)
      else if Nat.beq d 11 then
        let pSin := sDiffNat (Nat.add (Nat.mul 105 dy4) n4)
                             (Nat.mul 45 (Nat.mul n2 dy2))
        let pCos := sDiffNat (Nat.mul 105 dy2) (Nat.mul 10 n2)
        let inner := sSub (sMul sVal pSin)
                          (sMul (sMulNat cVal (Nat.mul n dy)) pCos)
        sTdivNat (sMulNat inner (Nat.mul 945 (Nat.mul (Nat.mul dy4 dy) LO_TO_EVAL)))
                 (Nat.mul (Nat.mul n4 n4) n)
      else
        forceNat (Nat.mul dy4 dy2) fun dy6 =>
        forceNat (Nat.mul n4 n2) fun n6 =>
        if Nat.beq d 13 then
          let pSin := sDiffNat (Nat.add (Nat.mul 945 dy4) (Nat.mul 15 n4))
                               (Nat.mul 420 (Nat.mul n2 dy2))
          let pCos := sDiffNat (Nat.add (Nat.mul 945 dy4) n4)
                               (Nat.mul 105 (Nat.mul n2 dy2))
          let inner := sSub (sMul (sMulNat sVal dy) pSin)
                            (sMul (sMulNat cVal n) pCos)
          sTdivNat (sMulNat inner (Nat.mul 10395 (Nat.mul dy6 LO_TO_EVAL)))
                   (Nat.mul (Nat.mul n6 n4) n)
        else
          let pSin := sDiffNat (Nat.add (Nat.mul 10395 dy6) (Nat.mul 210 (Nat.mul n4 dy2)))
                               (Nat.add (Nat.mul 4725 (Nat.mul n2 dy4)) n6)
          let pCos := sDiffNat (Nat.add (Nat.mul 10395 dy4) (Nat.mul 21 n4))
                               (Nat.mul 1260 (Nat.mul n2 dy2))
          let inner := sSub (sMul sVal pSin)
                            (sMul (sMulNat cVal (Nat.mul n dy)) pCos)
          sTdivNat (sMulNat inner (Nat.mul 135135 (Nat.mul (Nat.mul dy6 dy) LO_TO_EVAL)))
                   (Nat.mul (Nat.mul n6 n6) n)

@[simp] theorem fastOmegaLarge15D_eq (d n dy : Nat) (sVal cVal : SInt) :
    fastOmegaLarge15D d n dy sVal cVal = evalOmegaLarge15D d n dy sVal cVal := by
  unfold fastOmegaLarge15D evalOmegaLarge15D
  simp only [forceNat_eq]

def fastOmPair15D (dLo dHi rNum rDen rHi t0Num : Nat) : Bool × SInt × SInt :=
  forceNat (Nat.mul rNum t0Num) fun n =>
  forceNat (Nat.mul T_GRID rDen) fun dy =>
  if !(Nat.ble (Nat.mul 11 dy) n) then
    forceNat (Nat.div (Nat.shiftLeft (Nat.mul n n) 60) (Nat.mul 2 (Nat.mul dy dy))) fun u =>
    forceNat (Nat.shiftRight (Nat.mul u u) 60) fun w =>
    forceSInt (fastSeriesEval15D dLo u w) fun vLo =>
    forceSInt (fastSeriesEval15D dHi u w) fun vHi =>
    (true, vLo, vHi)
  else
    forceSinCos (evalSinCosNat T_GRID rHi t0Num) fun ok sn sm cn cm =>
    if !ok then (false, sZero, sZero)
    else
      forceSInt (sSigned (!sn) sm) fun sVal =>
      forceSInt (sSigned (!cn) cm) fun cVal =>
      forceSInt (fastOmegaLarge15D dLo n dy sVal cVal) fun vLo =>
      forceSInt (fastOmegaLarge15D dHi n dy sVal cVal) fun vHi =>
      (true, vLo, vHi)

theorem fastOmPair15D_eq (dLo dHi rNum rDen rHi t0Num : Nat) :
    fastOmPair15D dLo dHi rNum rDen rHi t0Num = evalOmPair15D dLo dHi rNum rDen rHi t0Num := by
  unfold fastOmPair15D evalOmPair15D
  simp only [forceNat_eq, forceSInt_eq, forceSinCos_eq, fastSeriesEval15D_eq, fastOmegaLarge15D_eq,
    shiftLeft_60_eq, shiftRight_60_eq]

def fastAccumRadii15D (t0Num : Nat) :
    List RationalRadius → SInt → SInt → Bool × SInt × SInt
  | [], gAcc, lAcc => (true, gAcc, lAcc)
  | r :: rs, gAcc, lAcc =>
    match fastOmPair15D 13 15 r.rNum r.rDen r.rHi t0Num with
    | (ok, om13, om15) =>
      if !ok then (false, sZero, sZero)
      else
        forceSInt (sAdd gAcc (sMul r.alpha om15)) fun gNext =>
        forceSInt (sAdd lAcc (sMul (sMulNat r.alpha 13) (sSub om13 om15))) fun lNext =>
        fastAccumRadii15D t0Num rs gNext lNext

theorem fastAccumRadii15D_eq (t0Num : Nat) :
    ∀ (rs : List RationalRadius) (gAcc lAcc : SInt),
      fastAccumRadii15D t0Num rs gAcc lAcc = accumRadiiMidpoint15D t0Num rs gAcc lAcc
  | [], _, _ => rfl
  | r :: rs, gAcc, lAcc => by
    unfold fastAccumRadii15D accumRadiiMidpoint15D
    rw [fastOmPair15D_eq]
    rcases evalOmPair15D 13 15 r.rNum r.rDen r.rHi t0Num with ⟨_ | _, om13, om15⟩
    · rfl
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, forceSInt_eq]
      exact fastAccumRadii15D_eq t0Num rs _ _

def fastCheckMidpointAt15D (cert : GlobalCert15D) (t0Num hNum : Nat) : Bool :=
  if !(Nat.ble 1 hNum &&
       Nat.ble (Nat.add T_GRID hNum) t0Num &&
       Nat.ble (Nat.add t0Num hNum) (Nat.mul cert.tTail T_GRID)) then false
  else
    forceNat (Nat.sub t0Num hNum) fun tLoNum =>
    forceSinCos (evalSinCosNat T_GRID B_HI t0Num) fun ok1 _ _ cn1 cm1 =>
    if !ok1 then false
    else
      forceSInt (sMulNat (sSigned (!cn1) cm1) LO_TO_EVAL) fun c1Eval =>
      match fastOmPair15D 3 5 1 1 B_HI t0Num,
            fastOmPair15D 7 9 1 1 B_HI t0Num,
            fastOmPair15D 11 13 1 1 B_HI t0Num with
      | (ok35, om3Val, om5Val), (ok79, om7Val, om9Val), (ok1113, om11Val, om13Val) =>
        if !(ok35 && ok79 && ok1113) then false
        else
          forceSInt (sMulNat cert.c13 2) fun c13Scaled =>
          forceSInt (sMulNat cert.c11 2) fun c11Scaled =>
          forceSInt (sMulNat cert.c9 2)  fun c9Scaled =>
          forceSInt (sMulNat cert.c7 2)  fun c7Scaled =>
          forceSInt (sMulNat cert.c5 2)  fun c5Scaled =>
          forceSInt (sMulNat cert.c3 2)  fun c3Scaled =>
          forceSInt
            (sAdd (sOfNat (Nat.mul cert.zZeroScaled B_EVAL))
              (sAdd (sMul c3Scaled om3Val)
                (sAdd (sMul c5Scaled om5Val)
                  (sAdd (sMul c7Scaled om7Val)
                    (sAdd (sMul c9Scaled om9Val)
                      (sAdd (sMul c11Scaled om11Val)
                            (sMul c13Scaled om13Val))))))) fun gInit =>
          forceSInt
            (sAdd (sMul c3Scaled (sSub c1Eval om3Val))
              (sAdd (sMul (sMulNat c5Scaled 3) (sSub om3Val om5Val))
                (sAdd (sMul (sMulNat c7Scaled 5) (sSub om5Val om7Val))
                  (sAdd (sMul (sMulNat c9Scaled 7) (sSub om7Val om9Val))
                    (sAdd (sMul (sMulNat c11Scaled 9) (sSub om9Val om11Val))
                          (sMul (sMulNat c13Scaled 11) (sSub om11Val om13Val))))))) fun lInit =>
          match fastAccumRadii15D t0Num cert.rads gInit lInit with
          | (radsOk, gApp, lApp) =>
            if !radsOk || gApp.neg then false
            else
              forceNat (mSecondDerivUb15D cert
                c3Scaled.mag c5Scaled.mag c7Scaled.mag
                c9Scaled.mag c11Scaled.mag c13Scaled.mag tLoNum) fun m2Ub =>
              forceNat (cdivNat
                (Nat.mul (Nat.mul (Nat.mul (Nat.mul B_EVAL t0Num) m2Ub) hNum) hNum)
                (Nat.mul 2 (Nat.mul T_GRID T_GRID))) fun quadTerm =>
              forceNat (Nat.add (Nat.mul t0Num cert.errG)
                (Nat.add (Nat.mul hNum (Nat.add lApp.mag cert.errL)) quadTerm)) fun rhs =>
              Nat.ble rhs (Nat.mul t0Num gApp.mag)

theorem fastCheckMidpointAt15D_eq (cert : GlobalCert15D) (t0Num hNum : Nat) :
    fastCheckMidpointAt15D cert t0Num hNum = checkMidpointAt15D cert t0Num hNum := by
  unfold fastCheckMidpointAt15D checkMidpointAt15D
  simp only [forceNat_eq, forceSInt_eq, forceSinCos_eq, fastOmPair15D_eq, fastAccumRadii15D_eq]

def fastCheckBandChain15D (cert : GlobalCert15D) : Nat → Nat → List Nat → Bool
  | cur, targetEnd, [] => Nat.beq cur targetEnd
  | cur, targetEnd, h :: hs =>
    Nat.ble T_GRID cur &&
    fastCheckMidpointAt15D cert (Nat.add cur h) h &&
    fastCheckBandChain15D cert (Nat.add cur (Nat.mul 2 h)) targetEnd hs

theorem fastCheckBandChain15D_eq (cert : GlobalCert15D) :
    ∀ (cur targetEnd : Nat) (hs : List Nat),
      fastCheckBandChain15D cert cur targetEnd hs = checkBandChain15D cert cur targetEnd hs
  | cur, targetEnd, [] => rfl
  | cur, targetEnd, h :: hs => by
    unfold fastCheckBandChain15D checkBandChain15D
    rw [fastCheckMidpointAt15D_eq, fastCheckBandChain15D_eq cert _ _ hs]

theorem checkBandChain15D_of_fast {cert : GlobalCert15D} {cur targetEnd : Nat} {hs : List Nat}
    (h : fastCheckBandChain15D cert cur targetEnd hs = true) :
    checkBandChain15D cert cur targetEnd hs = true := by
  rwa [← fastCheckBandChain15D_eq]

theorem checkBandChain15D_append (cert : GlobalCert15D) :
    ∀ (a b c : Nat) (xs ys : List Nat),
      checkBandChain15D cert a b xs = true →
      checkBandChain15D cert b c ys = true →
      checkBandChain15D cert a c (xs ++ ys) = true
  | a, b, c, [], ys, h1, h2 => by
    unfold checkBandChain15D at h1
    rw [Nat.beq_eq] at h1
    subst h1
    simpa using h2
  | a, b, c, h :: hs, ys, h1, h2 => by
    simp only [List.cons_append, checkBandChain15D, Bool.and_eq_true] at h1 ⊢
    exact ⟨⟨h1.1.1, h1.1.2⟩, checkBandChain15D_append cert _ b c hs ys h1.2 h2⟩

end TruthMines.Results.UnitDistanceDensity15D
