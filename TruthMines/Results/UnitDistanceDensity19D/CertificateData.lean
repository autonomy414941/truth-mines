module

public import TruthMines.Results.UnitDistanceDensity19D.IntervalChecker

/-!
# Rational Dual Certificate Data for `m₁(ℝ¹⁹) ≤ 349 / 125000000`
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.UnitDistanceDensity19D

def cert19D : GlobalCert19D where
  bBoundNum := 2792000
  c19 := sOfNat 1348294845461
  c17 := sNegNat 3541901905274
  c15 := sOfNat 5504701307516
  c13 := sNegNat 4087189182763
  c11 := sOfNat 2221037943116
  c9 := sNegNat 557632919618
  c7 := sOfNat 118664642755
  c5 := sNegNat 6414414778
  c3 := sOfNat 436891585
  zZeroScaled := 337562
  mQuadUb := 1242941672518
  smallRQuad2 := 2107
  unitA2Mag := 2696589690922
  errG := 1217039734576610
  errL := 30390839750902790
  tTail := 3400
  cuts := [
    { iNum := 1, jNum := 15, coordDen := 256, weightNum := 329610, idx1 := 0, idx2 := 11, idxSum := 12 },
    { iNum := 2, jNum := 14, coordDen := 256, weightNum := 315906, idx1 := 1, idx2 := 10, idxSum := 12 },
    { iNum := 3, jNum := 14, coordDen := 256, weightNum := 297128, idx1 := 2, idx2 := 10, idxSum := 13 },
    { iNum := 4, jNum := 13, coordDen := 256, weightNum := 416880, idx1 := 3, idx2 := 9, idxSum := 13 },
    { iNum := 5, jNum := 13, coordDen := 256, weightNum := 14175, idx1 := 4, idx2 := 9, idxSum := 14 },
    { iNum := 6, jNum := 12, coordDen := 256, weightNum := 771302, idx1 := 5, idx2 := 8, idxSum := 14 },
    { iNum := 9, jNum := 10, coordDen := 256, weightNum := 419178, idx1 := 6, idx2 := 7, idxSum := 15 },
    { iNum := 10, jNum := 10, coordDen := 256, weightNum := 59040, idx1 := 7, idx2 := 7, idxSum := 16 }
  ]
  rads := [
    { rNum := 1, rDen := 256, rHi := 1099511627776, alpha := sOfNat 659220 },
    { rNum := 1, rDen := 128, rHi := 2199023255552, alpha := sOfNat 631812 },
    { rNum := 3, rDen := 256, rHi := 3298534883328, alpha := sOfNat 594256 },
    { rNum := 1, rDen := 64, rHi := 4398046511104, alpha := sOfNat 833760 },
    { rNum := 5, rDen := 256, rHi := 5497558138880, alpha := sOfNat 28350 },
    { rNum := 3, rDen := 128, rHi := 6597069766656, alpha := sOfNat 1542604 },
    { rNum := 9, rDen := 256, rHi := 9895604649984, alpha := sOfNat 838356 },
    { rNum := 5, rDen := 128, rHi := 10995116277760, alpha := sOfNat 1074516 },
    { rNum := 3, rDen := 64, rHi := 13194139533312, alpha := sOfNat 1542604 },
    { rNum := 13, rDen := 256, rHi := 14293651161088, alpha := sOfNat 862110 },
    { rNum := 7, rDen := 128, rHi := 15393162788864, alpha := sOfNat 1226068 },
    { rNum := 15, rDen := 256, rHi := 16492674416640, alpha := sOfNat 659220 },
    { rNum := 1, rDen := 16, rHi := 17592186044416, alpha := sNegNat 1291032 },
    { rNum := 17, rDen := 256, rHi := 18691697672192, alpha := sNegNat 1428016 },
    { rNum := 9, rDen := 128, rHi := 19791209299968, alpha := sNegNat 1570954 },
    { rNum := 19, rDen := 256, rHi := 20890720927744, alpha := sNegNat 838356 },
    { rNum := 5, rDen := 64, rHi := 21990232555520, alpha := sNegNat 118080 },
    { rNum := 1, rDen := 1, rHi := 281474976710656, alpha := sOfNat 2696589690922 }
  ]

theorem cert19D_global_ok : checkGlobalCert19D cert19D = true := by decide +kernel

/-! ### Call-by-Value Forced Kernel Evaluator Equivalent to `checkBandChain19D` -/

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

def fastSeriesEval19D (d u w : Nat) : SInt :=
  forceNat (fastPosHorner w (evenDensOf d)) fun ev =>
  forceNat (Nat.div (Nat.shiftRight (Nat.mul u (fastPosHorner w (oddDensOf d))) 60) d) fun od =>
  if Nat.ble od ev then sOfNat (Nat.shiftRight (Nat.sub ev od) 23)
  else ⟨true, Nat.shiftRight (Nat.sub od ev) 23⟩

@[simp] theorem fastSeriesEval19D_eq (d u w : Nat) :
    fastSeriesEval19D d u w = evalSeriesEval19D d u w := by
  unfold fastSeriesEval19D evalSeriesEval19D
  simp only [forceNat_eq, fastPosHorner_eq, shiftRight_60_div_eq, shiftRight_23_eq]

def fastOmegaLarge19D (d n dy : Nat) (sVal cVal : SInt) : SInt :=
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
        else if Nat.beq d 15 then
          let pSin := sDiffNat (Nat.add (Nat.mul 10395 dy6) (Nat.mul 210 (Nat.mul n4 dy2)))
                               (Nat.add (Nat.mul 4725 (Nat.mul n2 dy4)) n6)
          let pCos := sDiffNat (Nat.add (Nat.mul 10395 dy4) (Nat.mul 21 n4))
                               (Nat.mul 1260 (Nat.mul n2 dy2))
          let inner := sSub (sMul sVal pSin)
                            (sMul (sMulNat cVal (Nat.mul n dy)) pCos)
          sTdivNat (sMulNat inner (Nat.mul 135135 (Nat.mul (Nat.mul dy6 dy) LO_TO_EVAL)))
                   (Nat.mul (Nat.mul n6 n6) n)
        else
          forceNat (Nat.mul dy4 dy4) fun dy8 =>
          forceNat (Nat.mul n4 n4) fun n8 =>
          if Nat.beq d 17 then
            let pSin := sDiffNat (Nat.add (Nat.mul 135135 dy6) (Nat.mul 3150 (Nat.mul n4 dy2)))
                                 (Nat.add (Nat.mul 62370 (Nat.mul n2 dy4)) (Nat.mul 28 n6))
            let pCos := sDiffNat (Nat.add (Nat.mul 135135 dy6) (Nat.mul 378 (Nat.mul n4 dy2)))
                                 (Nat.add (Nat.mul 17325 (Nat.mul n2 dy4)) n6)
            let inner := sSub (sMul (sMulNat sVal dy) pSin)
                              (sMul (sMulNat cVal n) pCos)
            sTdivNat (sMulNat inner (Nat.mul 2027025 (Nat.mul dy8 LO_TO_EVAL)))
                     (Nat.mul (Nat.mul n8 n6) n)
          else
            let pSin := sDiffNat
              (Nat.add (Nat.mul 2027025 dy8)
                (Nat.add (Nat.mul 51975 (Nat.mul n4 dy4)) n8))
              (Nat.add (Nat.mul 945945 (Nat.mul n2 dy6)) (Nat.mul 630 (Nat.mul n6 dy2)))
            let pCos := sDiffNat (Nat.add (Nat.mul 2027025 dy6) (Nat.mul 6930 (Nat.mul n4 dy2)))
                                 (Nat.add (Nat.mul 270270 (Nat.mul n2 dy4)) (Nat.mul 36 n6))
            let inner := sSub (sMul sVal pSin)
                              (sMul (sMulNat cVal (Nat.mul n dy)) pCos)
            sTdivNat (sMulNat inner (Nat.mul 34459425 (Nat.mul (Nat.mul dy8 dy) LO_TO_EVAL)))
                     (Nat.mul (Nat.mul n8 n8) n)

@[simp] theorem fastOmegaLarge19D_eq (d n dy : Nat) (sVal cVal : SInt) :
    fastOmegaLarge19D d n dy sVal cVal = evalOmegaLarge19D d n dy sVal cVal := by
  unfold fastOmegaLarge19D evalOmegaLarge19D
  simp only [forceNat_eq]

def fastOmPair19D (dLo dHi rNum rDen rHi t0Num : Nat) : Bool × SInt × SInt :=
  forceNat (Nat.mul rNum t0Num) fun n =>
  forceNat (Nat.mul T_GRID rDen) fun dy =>
  if !(Nat.ble (Nat.mul 11 dy) n) then
    forceNat (Nat.div (Nat.shiftLeft (Nat.mul n n) 60) (Nat.mul 2 (Nat.mul dy dy))) fun u =>
    forceNat (Nat.shiftRight (Nat.mul u u) 60) fun w =>
    forceSInt (fastSeriesEval19D dLo u w) fun vLo =>
    forceSInt (fastSeriesEval19D dHi u w) fun vHi =>
    (true, vLo, vHi)
  else
    forceSinCos (evalSinCosNat T_GRID rHi t0Num) fun ok sn sm cn cm =>
    if !ok then (false, sZero, sZero)
    else
      forceSInt (sSigned (!sn) sm) fun sVal =>
      forceSInt (sSigned (!cn) cm) fun cVal =>
      forceSInt (fastOmegaLarge19D dLo n dy sVal cVal) fun vLo =>
      forceSInt (fastOmegaLarge19D dHi n dy sVal cVal) fun vHi =>
      (true, vLo, vHi)

theorem fastOmPair19D_eq (dLo dHi rNum rDen rHi t0Num : Nat) :
    fastOmPair19D dLo dHi rNum rDen rHi t0Num = evalOmPair19D dLo dHi rNum rDen rHi t0Num := by
  unfold fastOmPair19D evalOmPair19D
  simp only [forceNat_eq, forceSInt_eq, forceSinCos_eq, fastSeriesEval19D_eq, fastOmegaLarge19D_eq,
    shiftLeft_60_eq, shiftRight_60_eq]

def fastAccumRadii19D (t0Num : Nat) :
    List RationalRadius → SInt → SInt → Bool × SInt × SInt
  | [], gAcc, lAcc => (true, gAcc, lAcc)
  | r :: rs, gAcc, lAcc =>
    match fastOmPair19D 17 19 r.rNum r.rDen r.rHi t0Num with
    | (ok, om17, om19) =>
      if !ok then (false, sZero, sZero)
      else
        forceSInt (sAdd gAcc (sMul r.alpha om19)) fun gNext =>
        forceSInt (sAdd lAcc (sMul (sMulNat r.alpha 17) (sSub om17 om19))) fun lNext =>
        fastAccumRadii19D t0Num rs gNext lNext

theorem fastAccumRadii19D_eq (t0Num : Nat) :
    ∀ (rs : List RationalRadius) (gAcc lAcc : SInt),
      fastAccumRadii19D t0Num rs gAcc lAcc = accumRadiiMidpoint19D t0Num rs gAcc lAcc
  | [], _, _ => rfl
  | r :: rs, gAcc, lAcc => by
    unfold fastAccumRadii19D accumRadiiMidpoint19D
    rw [fastOmPair19D_eq]
    rcases evalOmPair19D 17 19 r.rNum r.rDen r.rHi t0Num with ⟨_ | _, om17, om19⟩
    · rfl
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, forceSInt_eq]
      exact fastAccumRadii19D_eq t0Num rs _ _

def fastCheckMidpointAt19D (cert : GlobalCert19D) (t0Num hNum : Nat) : Bool :=
  if !(Nat.ble 1 hNum &&
       Nat.ble (Nat.add T_GRID hNum) t0Num &&
       Nat.ble (Nat.add t0Num hNum) (Nat.mul cert.tTail T_GRID)) then false
  else
    forceNat (Nat.sub t0Num hNum) fun tLoNum =>
    forceSinCos (evalSinCosNat T_GRID B_HI t0Num) fun ok1 _ _ cn1 cm1 =>
    if !ok1 then false
    else
      forceSInt (sMulNat (sSigned (!cn1) cm1) LO_TO_EVAL) fun c1Eval =>
      match fastOmPair19D 3 5 1 1 B_HI t0Num,
            fastOmPair19D 7 9 1 1 B_HI t0Num,
            fastOmPair19D 11 13 1 1 B_HI t0Num,
            fastOmPair19D 15 17 1 1 B_HI t0Num with
      | (ok35, om3Val, om5Val), (ok79, om7Val, om9Val),
        (ok1113, om11Val, om13Val), (ok1517, om15Val, om17Val) =>
        if !(ok35 && ok79 && ok1113 && ok1517) then false
        else
          forceSInt (sMulNat cert.c17 2) fun c17Scaled =>
          forceSInt (sMulNat cert.c15 2) fun c15Scaled =>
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
                        (sAdd (sMul c13Scaled om13Val)
                          (sAdd (sMul c15Scaled om15Val)
                                (sMul c17Scaled om17Val))))))))) fun gInit =>
          forceSInt
            (sAdd (sMul c3Scaled (sSub c1Eval om3Val))
              (sAdd (sMul (sMulNat c5Scaled 3) (sSub om3Val om5Val))
                (sAdd (sMul (sMulNat c7Scaled 5) (sSub om5Val om7Val))
                  (sAdd (sMul (sMulNat c9Scaled 7) (sSub om7Val om9Val))
                    (sAdd (sMul (sMulNat c11Scaled 9) (sSub om9Val om11Val))
                      (sAdd (sMul (sMulNat c13Scaled 11) (sSub om11Val om13Val))
                        (sAdd (sMul (sMulNat c15Scaled 13) (sSub om13Val om15Val))
                              (sMul (sMulNat c17Scaled 15) (sSub om15Val om17Val))))))))) fun lInit =>
          match fastAccumRadii19D t0Num cert.rads gInit lInit with
          | (radsOk, gApp, lApp) =>
            if !radsOk || gApp.neg then false
            else
              forceNat (mSecondDerivUb19D cert
                c3Scaled.mag c5Scaled.mag c7Scaled.mag
                c9Scaled.mag c11Scaled.mag c13Scaled.mag
                c15Scaled.mag c17Scaled.mag tLoNum) fun m2Ub =>
              forceNat (cdivNat
                (Nat.mul (Nat.mul (Nat.mul (Nat.mul B_EVAL t0Num) m2Ub) hNum) hNum)
                (Nat.mul 2 (Nat.mul T_GRID T_GRID))) fun quadTerm =>
              forceNat (Nat.add (Nat.mul t0Num cert.errG)
                (Nat.add (Nat.mul hNum (Nat.add lApp.mag cert.errL)) quadTerm)) fun rhs =>
              Nat.ble rhs (Nat.mul t0Num gApp.mag)

theorem fastCheckMidpointAt19D_eq (cert : GlobalCert19D) (t0Num hNum : Nat) :
    fastCheckMidpointAt19D cert t0Num hNum = checkMidpointAt19D cert t0Num hNum := by
  unfold fastCheckMidpointAt19D checkMidpointAt19D
  simp only [forceNat_eq, forceSInt_eq, forceSinCos_eq, fastOmPair19D_eq, fastAccumRadii19D_eq]

def fastCheckBandChain19D (cert : GlobalCert19D) : Nat → Nat → List Nat → Bool
  | cur, targetEnd, [] => Nat.beq cur targetEnd
  | cur, targetEnd, h :: hs =>
    Nat.ble T_GRID cur &&
    fastCheckMidpointAt19D cert (Nat.add cur h) h &&
    fastCheckBandChain19D cert (Nat.add cur (Nat.mul 2 h)) targetEnd hs

theorem fastCheckBandChain19D_eq (cert : GlobalCert19D) :
    ∀ (cur targetEnd : Nat) (hs : List Nat),
      fastCheckBandChain19D cert cur targetEnd hs = checkBandChain19D cert cur targetEnd hs
  | cur, targetEnd, [] => rfl
  | cur, targetEnd, h :: hs => by
    unfold fastCheckBandChain19D checkBandChain19D
    rw [fastCheckMidpointAt19D_eq, fastCheckBandChain19D_eq cert _ _ hs]

theorem checkBandChain19D_of_fast {cert : GlobalCert19D} {cur targetEnd : Nat} {hs : List Nat}
    (h : fastCheckBandChain19D cert cur targetEnd hs = true) :
    checkBandChain19D cert cur targetEnd hs = true := by
  rwa [← fastCheckBandChain19D_eq]

theorem checkBandChain19D_append (cert : GlobalCert19D) :
    ∀ (a b c : Nat) (xs ys : List Nat),
      checkBandChain19D cert a b xs = true →
      checkBandChain19D cert b c ys = true →
      checkBandChain19D cert a c (xs ++ ys) = true
  | a, b, c, [], ys, h1, h2 => by
    unfold checkBandChain19D at h1
    rw [Nat.beq_eq] at h1
    subst h1
    simpa using h2
  | a, b, c, h :: hs, ys, h1, h2 => by
    simp only [List.cons_append, checkBandChain19D, Bool.and_eq_true] at h1 ⊢
    exact ⟨⟨h1.1.1, h1.1.2⟩, checkBandChain19D_append cert _ b c hs ys h1.2 h2⟩

end TruthMines.Results.UnitDistanceDensity19D
