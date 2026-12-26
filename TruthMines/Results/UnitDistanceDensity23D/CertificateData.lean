module

public import TruthMines.Results.UnitDistanceDensity23D.IntervalChecker

/-!
# Certified Eleven-Rung Spherical and Collinear Hypermetric Dual Parameters for `ℝ²³`

Defines the rational dual certificate `cert23D` over common denominator `W_DEN = 10¹³`
(`B = 1700000 / 10¹³ = 17 / 100000000 = 0.00000017 < 1 / 5882352`), combining the 11-rung
odd-dimensional spherical ladder `(Ω₂₃, Ω₂₁, Ω₁₉, Ω₁₇, Ω₁₅, Ω₁₃, Ω₁₁, Ω₉, Ω₇, Ω₅, Ω₃)` with `6`
collinear rational hypermetric cuts across `15` reduced rational radii, and proves
`cert23D_global_ok : checkGlobalCert23D cert23D = true` purely in the Lean 4 kernel.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity23D

def cert23D : GlobalCert23D where
  bBoundNum := 1700000
  c23 := sOfNat 13722530393731
  c21 := sNegNat 48281058134444
  c19 := sOfNat 93265934126734
  c17 := sNegNat 97960778458614
  c15 := sOfNat 71594001046256
  c13 := sNegNat 30958936435191
  c11 := sOfNat 10047392812591
  c9 := sNegNat 1649605671057
  c7 := sOfNat 228538578105
  c5 := sNegNat 8408458832
  c3 := sOfNat 388500721
  zZeroScaled := 262966
  mQuadUb := 21852400348782
  smallRQuad2 := 624
  unitA2Mag := 27445060787462
  errG := 2208885366544278
  errL := 67814138684475638
  tTail := 3700
  cuts := [
    { iNum := 1, jNum := 11, coordDen := 256, weightNum := 262189, idx1 := 0, idx2 := 9, idxSum := 10 },
    { iNum := 2, jNum := 11, coordDen := 256, weightNum := 248613, idx1 := 1, idx2 := 9, idxSum := 11 },
    { iNum := 3, jNum := 10, coordDen := 256, weightNum := 272649, idx1 := 2, idx2 := 8, idxSum := 11 },
    { iNum := 4, jNum := 10, coordDen := 256, weightNum := 152223, idx1 := 3, idx2 := 8, idxSum := 12 },
    { iNum := 5, jNum := 9, coordDen := 256, weightNum := 438658, idx1 := 4, idx2 := 7, idxSum := 12 },
    { iNum := 7, jNum := 8, coordDen := 256, weightNum := 194185, idx1 := 5, idx2 := 6, idxSum := 13 }
  ]
  rads := [
    { rNum := 1, rDen := 256, rHi := 1099511627776, alpha := sOfNat 524378 },
    { rNum := 1, rDen := 128, rHi := 2199023255552, alpha := sOfNat 497226 },
    { rNum := 3, rDen := 256, rHi := 3298534883328, alpha := sOfNat 545298 },
    { rNum := 1, rDen := 64, rHi := 4398046511104, alpha := sOfNat 304446 },
    { rNum := 5, rDen := 256, rHi := 5497558138880, alpha := sOfNat 877316 },
    { rNum := 7, rDen := 256, rHi := 7696581394432, alpha := sOfNat 388370 },
    { rNum := 1, rDen := 32, rHi := 8796093022208, alpha := sOfNat 388370 },
    { rNum := 9, rDen := 256, rHi := 9895604649984, alpha := sOfNat 877316 },
    { rNum := 5, rDen := 128, rHi := 10995116277760, alpha := sOfNat 849744 },
    { rNum := 11, rDen := 256, rHi := 12094627905536, alpha := sOfNat 1021604 },
    { rNum := 3, rDen := 64, rHi := 13194139533312, alpha := sNegNat 524378 },
    { rNum := 13, rDen := 256, rHi := 14293651161088, alpha := sNegNat 1042524 },
    { rNum := 7, rDen := 128, rHi := 15393162788864, alpha := sNegNat 1181762 },
    { rNum := 15, rDen := 256, rHi := 16492674416640, alpha := sNegNat 388370 },
    { rNum := 1, rDen := 1, rHi := 281474976710656, alpha := sOfNat 27445060787462 }
  ]

theorem cert23D_global_ok : checkGlobalCert23D cert23D = true := by
  decide +kernel

/-! ### Call-by-Value Forced Kernel Evaluator Equivalent to `checkBandChain23D` -/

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

private theorem shiftRight_96_div_eq (X d : Nat) :
    Nat.div (Nat.shiftRight X 96) d = Nat.div X (Nat.mul d B_SER) := by
  change (X >>> 96) / d = X / (d * B_SER)
  rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
  have hb : (2 ^ 96 : Nat) = B_SER := by decide +kernel
  rw [hb, Nat.mul_comm]

private theorem shiftRight_96_eq (X : Nat) :
    Nat.shiftRight X 96 = Nat.div X B_SER := by
  change X >>> 96 = X / B_SER
  rw [Nat.shiftRight_eq_div_pow]
  have hb : (2 ^ 96 : Nat) = B_SER := by decide +kernel
  rw [hb]

private theorem shiftLeft_96_eq (X : Nat) :
    Nat.shiftLeft X 96 = Nat.mul B_SER X := by
  change X <<< 96 = B_SER * X
  rw [Nat.shiftLeft_eq]
  have hb : (2 ^ 96 : Nat) = B_SER := by decide +kernel
  rw [hb, Nat.mul_comm]

private theorem shiftRight_54_eq (X : Nat) :
    Nat.shiftRight X 54 = Nat.div X SER_TO_EVAL := by
  change X >>> 54 = X / SER_TO_EVAL
  rw [Nat.shiftRight_eq_div_pow]
  have hb : (2 ^ 54 : Nat) = SER_TO_EVAL := by decide +kernel
  rw [hb]

def fastPosHorner (w : Nat) : List Nat → Nat
  | [] => 79228162514264337593543950336
  | d :: ds =>
    Nat.add 79228162514264337593543950336 (Nat.div (Nat.shiftRight (Nat.mul w (fastPosHorner w ds)) 96) d)

@[simp] theorem fastPosHorner_eq (w : Nat) :
    ∀ ds : List Nat, fastPosHorner w ds = evalPosHorner w ds
  | [] => rfl
  | d :: ds => by
    simp only [fastPosHorner, evalPosHorner, fastPosHorner_eq w ds, shiftRight_96_div_eq]
    rfl

def fastSeriesEval23D (d u w : Nat) : SInt :=
  forceNat (fastPosHorner w (evenDensOf d)) fun ev =>
  forceNat (Nat.div (Nat.shiftRight (Nat.mul u (fastPosHorner w (oddDensOf d))) 96) d) fun od =>
  if Nat.ble od ev then sOfNat (Nat.shiftRight (Nat.sub ev od) 54)
  else ⟨true, Nat.shiftRight (Nat.sub od ev) 54⟩

@[simp] theorem fastSeriesEval23D_eq (d u w : Nat) :
    fastSeriesEval23D d u w = evalSeriesEval23D d u w := by
  unfold fastSeriesEval23D evalSeriesEval23D
  simp only [forceNat_eq, fastPosHorner_eq, shiftRight_96_div_eq, shiftRight_54_eq]

def fastOmegaLarge23D (d n dy : Nat) (sVal cVal : SInt) : SInt :=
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
          else if Nat.beq d 19 then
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
          else
            forceNat (Nat.mul dy8 dy2) fun dy10 =>
            forceNat (Nat.mul n8 n2) fun n10 =>
            if Nat.beq d 21 then
              let pSin := sDiffNat
                (Nat.add (Nat.mul 34459425 dy8)
                  (Nat.add (Nat.mul 945945 (Nat.mul n4 dy4)) (Nat.mul 45 n8)))
                (Nat.add (Nat.mul 16216200 (Nat.mul n2 dy6)) (Nat.mul 13860 (Nat.mul n6 dy2)))
              let pCos := sDiffNat
                (Nat.add (Nat.mul 34459425 dy8)
                  (Nat.add (Nat.mul 135135 (Nat.mul n4 dy4)) n8))
                (Nat.add (Nat.mul 4729725 (Nat.mul n2 dy6)) (Nat.mul 990 (Nat.mul n6 dy2)))
              let inner := sSub (sMul (sMulNat sVal dy) pSin)
                                (sMul (sMulNat cVal n) pCos)
              sTdivNat (sMulNat inner (Nat.mul 654729075 (Nat.mul dy10 LO_TO_EVAL)))
                       (Nat.mul (Nat.mul n10 n8) n)
            else
              let pSin := sDiffNat
                (Nat.add (Nat.mul 654729075 dy10)
                  (Nat.add (Nat.mul 18918900 (Nat.mul n4 dy6))
                           (Nat.mul 1485 (Nat.mul n8 dy2))))
                (Nat.add (Nat.mul 310134825 (Nat.mul n2 dy8))
                  (Nat.add (Nat.mul 315315 (Nat.mul n6 dy4)) n10))
              let pCos := sDiffNat
                (Nat.add (Nat.mul 654729075 dy8)
                  (Nat.add (Nat.mul 2837835 (Nat.mul n4 dy4)) (Nat.mul 55 n8)))
                (Nat.add (Nat.mul 91891800 (Nat.mul n2 dy6)) (Nat.mul 25740 (Nat.mul n6 dy2)))
              let inner := sSub (sMul sVal pSin)
                                (sMul (sMulNat cVal (Nat.mul n dy)) pCos)
              sTdivNat (sMulNat inner (Nat.mul 13749310575 (Nat.mul (Nat.mul dy10 dy) LO_TO_EVAL)))
                       (Nat.mul (Nat.mul n10 n10) n)

@[simp] theorem fastOmegaLarge23D_eq (d n dy : Nat) (sVal cVal : SInt) :
    fastOmegaLarge23D d n dy sVal cVal = evalOmegaLarge23D d n dy sVal cVal := by
  unfold fastOmegaLarge23D evalOmegaLarge23D
  simp only [forceNat_eq]

def fastOmPair23D (dLo dHi rNum rDen rHi t0Num : Nat) : Bool × SInt × SInt :=
  forceNat (Nat.mul rNum t0Num) fun n =>
  forceNat (Nat.mul T_GRID rDen) fun dy =>
  if !(Nat.ble (Nat.mul 32 dy) n) then
    forceNat (Nat.div (Nat.shiftLeft (Nat.mul n n) 96) (Nat.mul 2 (Nat.mul dy dy))) fun u =>
    forceNat (Nat.shiftRight (Nat.mul u u) 96) fun w =>
    forceSInt (fastSeriesEval23D dLo u w) fun vLo =>
    forceSInt (fastSeriesEval23D dHi u w) fun vHi =>
    (true, vLo, vHi)
  else
    forceSinCos (evalSinCosNat T_GRID rHi t0Num) fun ok sn sm cn cm =>
    if !ok then (false, sZero, sZero)
    else
      forceSInt (sSigned (!sn) sm) fun sVal =>
      forceSInt (sSigned (!cn) cm) fun cVal =>
      forceSInt (fastOmegaLarge23D dLo n dy sVal cVal) fun vLo =>
      forceSInt (fastOmegaLarge23D dHi n dy sVal cVal) fun vHi =>
      (true, vLo, vHi)

theorem fastOmPair23D_eq (dLo dHi rNum rDen rHi t0Num : Nat) :
    fastOmPair23D dLo dHi rNum rDen rHi t0Num = evalOmPair23D dLo dHi rNum rDen rHi t0Num := by
  unfold fastOmPair23D evalOmPair23D
  simp only [forceNat_eq, forceSInt_eq, forceSinCos_eq, fastSeriesEval23D_eq, fastOmegaLarge23D_eq,
    shiftLeft_96_eq, shiftRight_96_eq]

def fastAccumRadii23D (t0Num : Nat) :
    List RationalRadius → SInt → SInt → Bool × SInt × SInt
  | [], gAcc, lAcc => (true, gAcc, lAcc)
  | r :: rs, gAcc, lAcc =>
    match fastOmPair23D 21 23 r.rNum r.rDen r.rHi t0Num with
    | (ok, om21, om23) =>
      if !ok then (false, sZero, sZero)
      else
        forceSInt (sAdd gAcc (sMul r.alpha om23)) fun gNext =>
        forceSInt (sAdd lAcc (sMul (sMulNat r.alpha 21) (sSub om21 om23))) fun lNext =>
        fastAccumRadii23D t0Num rs gNext lNext

theorem fastAccumRadii23D_eq (t0Num : Nat) :
    ∀ (rs : List RationalRadius) (gAcc lAcc : SInt),
      fastAccumRadii23D t0Num rs gAcc lAcc = accumRadiiMidpoint23D t0Num rs gAcc lAcc
  | [], _, _ => rfl
  | r :: rs, gAcc, lAcc => by
    unfold fastAccumRadii23D accumRadiiMidpoint23D
    rw [fastOmPair23D_eq]
    rcases evalOmPair23D 21 23 r.rNum r.rDen r.rHi t0Num with ⟨_ | _, om21, om23⟩
    · rfl
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, forceSInt_eq]
      exact fastAccumRadii23D_eq t0Num rs _ _

def fastCheckMidpointAt23D (cert : GlobalCert23D) (t0Num hNum : Nat) : Bool :=
  if !(Nat.ble 1 hNum &&
       Nat.ble (Nat.add T_HALF hNum) t0Num &&
       Nat.ble (Nat.add t0Num hNum) (Nat.mul cert.tTail T_GRID)) then false
  else
    forceNat (Nat.sub t0Num hNum) fun tLoNum =>
    forceSinCos (evalSinCosNat T_GRID B_HI t0Num) fun ok1 _ _ cn1 cm1 =>
    if !ok1 then false
    else
      forceSInt (sMulNat (sSigned (!cn1) cm1) LO_TO_EVAL) fun c1Eval =>
      match fastOmPair23D 3 5 1 1 B_HI t0Num,
            fastOmPair23D 7 9 1 1 B_HI t0Num,
            fastOmPair23D 11 13 1 1 B_HI t0Num,
            fastOmPair23D 15 17 1 1 B_HI t0Num,
            fastOmPair23D 19 21 1 1 B_HI t0Num with
      | (ok35, om3Val, om5Val), (ok79, om7Val, om9Val),
        (ok1113, om11Val, om13Val), (ok1517, om15Val, om17Val),
        (ok1921, om19Val, om21Val) =>
        if !(ok35 && ok79 && ok1113 && ok1517 && ok1921) then false
        else
          forceSInt (sMulNat cert.c21 2) fun c21Scaled =>
          forceSInt (sMulNat cert.c19 2) fun c19Scaled =>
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
                            (sAdd (sMul c17Scaled om17Val)
                              (sAdd (sMul c19Scaled om19Val)
                                    (sMul c21Scaled om21Val))))))))))) fun gInit =>
          forceSInt
            (sAdd (sMul c3Scaled (sSub c1Eval om3Val))
              (sAdd (sMul (sMulNat c5Scaled 3) (sSub om3Val om5Val))
                (sAdd (sMul (sMulNat c7Scaled 5) (sSub om5Val om7Val))
                  (sAdd (sMul (sMulNat c9Scaled 7) (sSub om7Val om9Val))
                    (sAdd (sMul (sMulNat c11Scaled 9) (sSub om9Val om11Val))
                      (sAdd (sMul (sMulNat c13Scaled 11) (sSub om11Val om13Val))
                        (sAdd (sMul (sMulNat c15Scaled 13) (sSub om13Val om15Val))
                          (sAdd (sMul (sMulNat c17Scaled 15) (sSub om15Val om17Val))
                            (sAdd (sMul (sMulNat c19Scaled 17) (sSub om17Val om19Val))
                                  (sMul (sMulNat c21Scaled 19) (sSub om19Val om21Val))))))))))) fun lInit =>
          match fastAccumRadii23D t0Num cert.rads gInit lInit with
          | (radsOk, gApp, lApp) =>
            if !radsOk || gApp.neg then false
            else
              forceNat (mSecondDerivUb23D cert
                c3Scaled.mag c5Scaled.mag c7Scaled.mag
                c9Scaled.mag c11Scaled.mag c13Scaled.mag
                c15Scaled.mag c17Scaled.mag c19Scaled.mag
                c21Scaled.mag tLoNum) fun m2Ub =>
              forceNat (cdivNat
                (Nat.mul (Nat.mul (Nat.mul (Nat.mul B_EVAL t0Num) m2Ub) hNum) hNum)
                (Nat.mul 2 (Nat.mul T_GRID T_GRID))) fun quadTerm =>
              forceNat (Nat.add (Nat.mul t0Num cert.errG)
                (Nat.add (Nat.mul hNum (Nat.add lApp.mag cert.errL)) quadTerm)) fun rhs =>
              Nat.ble rhs (Nat.mul t0Num gApp.mag)

theorem fastCheckMidpointAt23D_eq (cert : GlobalCert23D) (t0Num hNum : Nat) :
    fastCheckMidpointAt23D cert t0Num hNum = checkMidpointAt23D cert t0Num hNum := by
  unfold fastCheckMidpointAt23D checkMidpointAt23D
  simp only [forceNat_eq, forceSInt_eq, forceSinCos_eq, fastOmPair23D_eq, fastAccumRadii23D_eq]

def fastCheckBandChain23D (cert : GlobalCert23D) : Nat → Nat → List Nat → Bool
  | cur, targetEnd, [] => Nat.beq cur targetEnd
  | cur, targetEnd, h :: hs =>
    Nat.ble T_HALF cur &&
    fastCheckMidpointAt23D cert (Nat.add cur h) h &&
    fastCheckBandChain23D cert (Nat.add cur (Nat.mul 2 h)) targetEnd hs

theorem fastCheckBandChain23D_eq (cert : GlobalCert23D) :
    ∀ (cur targetEnd : Nat) (hs : List Nat),
      fastCheckBandChain23D cert cur targetEnd hs = checkBandChain23D cert cur targetEnd hs
  | cur, targetEnd, [] => rfl
  | cur, targetEnd, h :: hs => by
    unfold fastCheckBandChain23D checkBandChain23D
    rw [fastCheckMidpointAt23D_eq, fastCheckBandChain23D_eq cert _ _ hs]

theorem checkBandChain23D_of_fast {cert : GlobalCert23D} {cur targetEnd : Nat} {hs : List Nat}
    (h : fastCheckBandChain23D cert cur targetEnd hs = true) :
    checkBandChain23D cert cur targetEnd hs = true := by
  rwa [← fastCheckBandChain23D_eq]

theorem checkBandChain23D_append (cert : GlobalCert23D) :
    ∀ (a b c : Nat) (xs ys : List Nat),
      checkBandChain23D cert a b xs = true →
      checkBandChain23D cert b c ys = true →
      checkBandChain23D cert a c (xs ++ ys) = true
  | a, b, c, [], ys, h1, h2 => by
    unfold checkBandChain23D at h1
    rw [Nat.beq_eq] at h1
    subst h1
    simpa using h2
  | a, b, c, h :: hs, ys, h1, h2 => by
    simp only [List.cons_append, checkBandChain23D, Bool.and_eq_true] at h1 ⊢
    exact ⟨⟨h1.1.1, h1.1.2⟩, checkBandChain23D_append cert _ b c hs ys h1.2 h2⟩

end TruthMines.UnitDistanceDensity23D
