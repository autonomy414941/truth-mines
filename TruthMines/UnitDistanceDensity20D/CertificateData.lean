import TruthMines.UnitDistanceDensity20D.IntervalChecker

/-!
# Rational Planar-Hypermetric Dual Certificate Data for `m₁(ℝ²⁰) ≤ 1433 / 1000000000`

Exact integer parameters at denominator `W_DEN = 10^12` (`bBoundNum = 1433000`, so
`B = 1433 / 1000000000 = 0.000001433 < 1 / 697836`) combining the nine-rung spherical Bessel
scale-derivative ladder `(Ω₂₀, Ω₁₈, Ω₁₆, Ω₁₄, Ω₁₂, Ω₁₀, Ω₈, Ω₆, Ω₄, J₂)` with four dyadic three-point
rational hypermetric cuts across `7` rational radii and asymptotic tail cutoff
`sTail = 40` (`tTail = 1600`).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity20D

/-- Certified global dual parameters for `m₁(ℝ²⁰) ≤ 1433 / 1000000000 = 0.000001433`. -/
def cert20DGlobal : GlobalCert20D where
  bBoundNum := 1433000
  cTwenty := ⟨false, 1345161807920⟩
  cEighteen := ⟨true, 3798921044006⟩
  cSixteen := ⟨false, 6213092094506⟩
  cFourteen := ⟨true, 5029728472147⟩
  cTwelve := ⟨false, 2928568468265⟩
  cTen := ⟨true, 843383244104⟩
  cEight := ⟨false, 198220387669⟩
  cSix := ⟨true, 14203988306⟩
  cFour := ⟨false, 1192558511⟩
  cBesselTwo := ⟨true, 228333⟩
  zZeroScaled := 108402
  mQuadUb := 1381722608825
  errG := 4316207233954304
  errL := 108562623898937576
  sTail := 40
  cuts := [
    { -- dyadic collinear three-point hypermetric cut (1 of 4)
      arity := 3
      coordDen := 65536
      pts := [(⟨false, 0⟩, ⟨false, 0⟩), (⟨false, 1024⟩, ⟨false, 0⟩), (⟨false, 512⟩, ⟨false, 0⟩)]
      bs := [⟨false, 1⟩, ⟨false, 1⟩, ⟨true, 1⟩]
      weightNum := 66643
      distIdxMat := [
        [0, 2, 1],
        [2, 0, 1],
        [1, 1, 0]
      ]
    },
    { -- dyadic collinear three-point hypermetric cut (2 of 4)
      arity := 3
      coordDen := 65536
      pts := [(⟨false, 0⟩, ⟨false, 0⟩), (⟨false, 2048⟩, ⟨false, 0⟩), (⟨false, 1024⟩, ⟨false, 0⟩)]
      bs := [⟨false, 1⟩, ⟨false, 1⟩, ⟨true, 1⟩]
      weightNum := 230795
      distIdxMat := [
        [0, 3, 2],
        [3, 0, 2],
        [2, 2, 0]
      ]
    },
    { -- dyadic collinear three-point hypermetric cut (3 of 4)
      arity := 3
      coordDen := 65536
      pts := [(⟨false, 0⟩, ⟨false, 0⟩), (⟨false, 6144⟩, ⟨false, 0⟩), (⟨false, 3072⟩, ⟨false, 0⟩)]
      bs := [⟨false, 1⟩, ⟨false, 1⟩, ⟨true, 1⟩]
      weightNum := 764466
      distIdxMat := [
        [0, 6, 4],
        [6, 0, 4],
        [4, 4, 0]
      ]
    },
    { -- dyadic collinear three-point hypermetric cut (4 of 4)
      arity := 3
      coordDen := 65536
      pts := [(⟨false, 0⟩, ⟨false, 0⟩), (⟨false, 5120⟩, ⟨false, 0⟩), (⟨false, 3072⟩, ⟨false, 0⟩)]
      bs := [⟨false, 1⟩, ⟨false, 1⟩, ⟨true, 1⟩]
      weightNum := 316895
      distIdxMat := [
        [0, 5, 4],
        [5, 0, 3],
        [4, 3, 0]
      ]
    }
  ]
  rads := [
    ⟨1, 128, 2199023255552, ⟨false, 266572⟩⟩,
    ⟨1, 64, 4398046511104, ⟨false, 789894⟩⟩,
    ⟨1, 32, 8796093022208, ⟨false, 172200⟩⟩,
    ⟨3, 64, 13194139533312, ⟨false, 3691654⟩⟩,
    ⟨5, 64, 21990232555520, ⟨true, 633790⟩⟩,
    ⟨3, 32, 26388279066624, ⟨true, 1528932⟩⟩,
    ⟨1, 1, 281474976710656, ⟨false, 2690323615840⟩⟩
  ]

/-- Kernel-verified global certificate check (`checkGlobalCert20D cert20DGlobal = true`). -/
theorem cert20DGlobal_valid : checkGlobalCert20D cert20DGlobal = true := by
  decide +kernel

/-! ### Call-by-Value Forced Kernel Evaluator Equivalent to `checkBandChain20D` -/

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

def fastSqrtCand : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | k + 1, n, bit, acc =>
    forceNat (Nat.add acc bit) fun cand =>
    forceNat (Nat.div bit 2) fun nextBit =>
    if Nat.ble (Nat.mul cand cand) n then
      fastSqrtCand k n nextBit cand
    else
      fastSqrtCand k n nextBit acc

def fastSqrt (n : Nat) : Nat :=
  forceNat (fastSqrtCand 39 n 274877906944 0) fun s =>
  if Nat.ble (Nat.mul s s) n && !(Nat.ble (Nat.mul (Nat.add s 1) (Nat.add s 1)) n) then
    s
  else
    Nat.sqrt n

theorem fastSqrt_eq (n : Nat) : fastSqrt n = Nat.sqrt n := by
  unfold fastSqrt
  rw [forceNat_eq]
  generalize fastSqrtCand 39 n 274877906944 0 = s
  cases hcond : (Nat.ble (Nat.mul s s) n && !(Nat.ble (Nat.mul (Nat.add s 1) (Nat.add s 1)) n))
  · rfl
  · simp only [↓reduceIte]
    rw [Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq] at hcond
    rcases hcond with ⟨hlo, hhi_b⟩
    have hhi : n < (s + 1) * (s + 1) := Nat.lt_of_not_le fun hle => by
      have hb : Nat.ble (Nat.mul (Nat.add s 1) (Nat.add s 1)) n = true := Nat.ble_eq.mpr hle
      rw [hb] at hhi_b; cases hhi_b
    change s * s ≤ n at hlo
    have hr_lo : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
    have hr_hi : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
    have h1 : Nat.sqrt n < s + 1 := Nat.lt_of_not_le fun hle => by
      have hmul : (s + 1) * (s + 1) ≤ Nat.sqrt n * Nat.sqrt n := Nat.mul_le_mul hle hle
      omega
    have h2 : s < Nat.sqrt n + 1 := Nat.lt_of_not_le fun hle => by
      have hmul : (Nat.sqrt n + 1) * (Nat.sqrt n + 1) ≤ s * s := Nat.mul_le_mul hle hle
      omega
    omega

def fastPosHorner (w : Nat) : List Nat → Nat
  | [] => B_SER
  | d :: ds =>
    forceNat (fastPosHorner w ds) fun acc =>
    Nat.add B_SER (Nat.div (Nat.mul w acc) (Nat.mul d B_SER))

theorem fastPosHorner_eq (w : Nat) : ∀ ds : List Nat, fastPosHorner w ds = evalPosHorner w ds
  | [] => rfl
  | d :: ds => by simp only [fastPosHorner, evalPosHorner, forceNat_eq, fastPosHorner_eq w ds]

def fastSeriesUW (nuPlus1 : Nat) (evenDens oddDens : List Nat) (u w : Nat) : SInt :=
  forceNat (fastPosHorner w evenDens) fun ev =>
  forceNat (Nat.div (Nat.mul u (fastPosHorner w oddDens)) (Nat.mul nuPlus1 B_SER)) fun od =>
  if Nat.ble od ev then sOfNat (Nat.div (Nat.sub ev od) SER_TO_EVAL)
  else ⟨true, Nat.div (Nat.sub od ev) SER_TO_EVAL⟩

theorem fastSeriesUW_eq (nuPlus1 : Nat) (evenDens oddDens : List Nat) (u w : Nat) :
    fastSeriesUW nuPlus1 evenDens oddDens u w = evalSeriesUW nuPlus1 evenDens oddDens u w := by
  unfold fastSeriesUW evalSeriesUW
  simp only [forceNat_eq, fastPosHorner_eq]

private def refHankelOut (h1 h2 : SInt) (invY invY2 invSqrtY : Nat) :
    Bool × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt :=
  let j1 := sTdivNat (sMulNat h1 invSqrtY) B_EVAL
  let j2 := sTdivNat (sMulNat h2 invSqrtY) B_EVAL
  let om4 := sTdivNat (sMulNat h1 (Nat.mul 2 (Nat.mul invY invSqrtY))) (Nat.mul B_EVAL B_EVAL)
  let om6 := sTdivNat (sMulNat h2 (Nat.mul 8 (Nat.mul invY2 invSqrtY))) (Nat.mul B_EVAL B_EVAL)
  let om8 := sTdivNat (sMulNat (sAdd om6 (sNeg om4)) (Nat.mul 24 invY2)) B_EVAL
  let om10 := sTdivNat (sMulNat (sAdd om8 (sNeg om6)) (Nat.mul 48 invY2)) B_EVAL
  let om12 := sTdivNat (sMulNat (sAdd om10 (sNeg om8)) (Nat.mul 80 invY2)) B_EVAL
  let om14 := sTdivNat (sMulNat (sAdd om12 (sNeg om10)) (Nat.mul 120 invY2)) B_EVAL
  let om16 := sTdivNat (sMulNat (sAdd om14 (sNeg om12)) (Nat.mul 168 invY2)) B_EVAL
  let om18 := sTdivNat (sMulNat (sAdd om16 (sNeg om14)) (Nat.mul 224 invY2)) B_EVAL
  let om20 := sTdivNat (sMulNat (sAdd om18 (sNeg om16)) (Nat.mul 288 invY2)) B_EVAL
  (true, j1, j2, om4, om6, om8, om10, om12, om14, om16, om18, om20)

def fastHankelOut (h1 h2 : SInt) (invY invY2 invSqrtY : Nat) :
    Bool × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt :=
  forceSInt (sTdivNat (sMulNat h1 invSqrtY) B_EVAL) fun j1 =>
  forceSInt (sTdivNat (sMulNat h2 invSqrtY) B_EVAL) fun j2 =>
  forceSInt (sTdivNat (sMulNat h1 (Nat.mul 2 (Nat.mul invY invSqrtY))) (Nat.mul B_EVAL B_EVAL)) fun om4 =>
  forceSInt (sTdivNat (sMulNat h2 (Nat.mul 8 (Nat.mul invY2 invSqrtY))) (Nat.mul B_EVAL B_EVAL)) fun om6 =>
  forceSInt (sTdivNat (sMulNat (sAdd om6 (sNeg om4)) (Nat.mul 24 invY2)) B_EVAL) fun om8 =>
  forceSInt (sTdivNat (sMulNat (sAdd om8 (sNeg om6)) (Nat.mul 48 invY2)) B_EVAL) fun om10 =>
  forceSInt (sTdivNat (sMulNat (sAdd om10 (sNeg om8)) (Nat.mul 80 invY2)) B_EVAL) fun om12 =>
  forceSInt (sTdivNat (sMulNat (sAdd om12 (sNeg om10)) (Nat.mul 120 invY2)) B_EVAL) fun om14 =>
  forceSInt (sTdivNat (sMulNat (sAdd om14 (sNeg om12)) (Nat.mul 168 invY2)) B_EVAL) fun om16 =>
  forceSInt (sTdivNat (sMulNat (sAdd om16 (sNeg om14)) (Nat.mul 224 invY2)) B_EVAL) fun om18 =>
  forceSInt (sTdivNat (sMulNat (sAdd om18 (sNeg om16)) (Nat.mul 288 invY2)) B_EVAL) fun om20 =>
  (true, j1, j2, om4, om6, om8, om10, om12, om14, om16, om18, om20)

private theorem fastHankelOut_eq (h1 h2 : SInt) (invY invY2 invSqrtY : Nat) :
    fastHankelOut h1 h2 invY invY2 invSqrtY = refHankelOut h1 h2 invY invY2 invSqrtY := by
  unfold fastHankelOut refHankelOut
  simp only [forceSInt_eq]

private def refHankelH (p1 q1 p2 q2 sVal cVal : SInt) (invY invY2 invSqrtY : Nat) :
    Bool × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt :=
  let h1 := sTdivNat (sMulNat (sAdd (sMul (sAdd (sNeg p1) q1) cVal) (sMul (sAdd p1 q1) sVal)) HANKEL_AMP_HI) (Nat.mul B_HI B_EVAL)
  let h2 := sTdivNat (sMulNat (sAdd (sMul (sAdd (sNeg p2) (sNeg q2)) cVal) (sMul (sAdd (sNeg p2) q2) sVal)) HANKEL_AMP_HI) (Nat.mul B_HI B_EVAL)
  refHankelOut h1 h2 invY invY2 invSqrtY

def fastHankelH (p1 q1 p2 q2 sVal cVal : SInt) (invY invY2 invSqrtY : Nat) :
    Bool × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt :=
  forceSInt (sTdivNat (sMulNat (sAdd (sMul (sAdd (sNeg p1) q1) cVal) (sMul (sAdd p1 q1) sVal)) HANKEL_AMP_HI) (Nat.mul B_HI B_EVAL)) fun h1 =>
  forceSInt (sTdivNat (sMulNat (sAdd (sMul (sAdd (sNeg p2) (sNeg q2)) cVal) (sMul (sAdd (sNeg p2) q2) sVal)) HANKEL_AMP_HI) (Nat.mul B_HI B_EVAL)) fun h2 =>
  fastHankelOut h1 h2 invY invY2 invSqrtY

private theorem fastHankelH_eq (p1 q1 p2 q2 sVal cVal : SInt) (invY invY2 invSqrtY : Nat) :
    fastHankelH p1 q1 p2 q2 sVal cVal invY invY2 invSqrtY =
      refHankelH p1 q1 p2 q2 sVal cVal invY invY2 invSqrtY := by
  unfold fastHankelH refHankelH
  simp only [forceSInt_eq, fastHankelOut_eq]

private def refHankelPQ (sVal cVal : SInt) (invY invY2 invY3 invY4 invY5 invSqrtY : Nat) :
    Bool × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt :=
  let p1 := sAdd (sOfNat (Nat.add B_EVAL (Nat.div (Nat.mul 15 invY2) 128)))
                 (sNeg (sOfNat (Nat.div (Nat.mul 4725 invY4) 32768)))
  let q1 := sAdd (sOfNat (Nat.add (Nat.div (Nat.mul 3 invY) 8)
                                  (Nat.div (Nat.mul 72765 invY5) 262144)))
                 (sNeg (sOfNat (Nat.div (Nat.mul 105 invY3) 1024)))
  let p2 := sAdd (sOfNat (Nat.add B_EVAL (Nat.div (Nat.mul 10395 invY4) 32768)))
                 (sNeg (sOfNat (Nat.div (Nat.mul 105 invY2) 128)))
  let q2 := sAdd (sOfNat (Nat.add (Nat.div (Nat.mul 15 invY) 8)
                                  (Nat.div (Nat.mul 315 invY3) 1024)))
                 (sNeg (sOfNat (Nat.div (Nat.mul 135135 invY5) 262144)))
  refHankelH p1 q1 p2 q2 sVal cVal invY invY2 invSqrtY

def fastHankelPQ (sVal cVal : SInt) (invY invY2 invY3 invY4 invY5 invSqrtY : Nat) :
    Bool × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt :=
  forceSInt (sAdd (sOfNat (Nat.add B_EVAL (Nat.div (Nat.mul 15 invY2) 128)))
                  (sNeg (sOfNat (Nat.div (Nat.mul 4725 invY4) 32768)))) fun p1 =>
  forceSInt (sAdd (sOfNat (Nat.add (Nat.div (Nat.mul 3 invY) 8)
                                   (Nat.div (Nat.mul 72765 invY5) 262144)))
                  (sNeg (sOfNat (Nat.div (Nat.mul 105 invY3) 1024)))) fun q1 =>
  forceSInt (sAdd (sOfNat (Nat.add B_EVAL (Nat.div (Nat.mul 10395 invY4) 32768)))
                  (sNeg (sOfNat (Nat.div (Nat.mul 105 invY2) 128)))) fun p2 =>
  forceSInt (sAdd (sOfNat (Nat.add (Nat.div (Nat.mul 15 invY) 8)
                                   (Nat.div (Nat.mul 315 invY3) 1024)))
                  (sNeg (sOfNat (Nat.div (Nat.mul 135135 invY5) 262144)))) fun q2 =>
  fastHankelH p1 q1 p2 q2 sVal cVal invY invY2 invSqrtY

private theorem fastHankelPQ_eq (sVal cVal : SInt) (invY invY2 invY3 invY4 invY5 invSqrtY : Nat) :
    fastHankelPQ sVal cVal invY invY2 invY3 invY4 invY5 invSqrtY =
      refHankelPQ sVal cVal invY invY2 invY3 invY4 invY5 invSqrtY := by
  unfold fastHankelPQ refHankelPQ
  simp only [forceSInt_eq, fastHankelH_eq]

private def refHankelInv (sc : SinCosVal) (n dy : Nat) :
    Bool × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt :=
  if !sc.ok then (false, sZero, sZero, sZero, sZero, sZero, sZero, sZero, sZero, sZero, sZero, sZero) else
  let sVal := sMulNat (sSigned (!sc.sinNeg) sc.sinMag) LO_TO_EVAL
  let cVal := sMulNat (sSigned (!sc.cosNeg) sc.cosMag) LO_TO_EVAL
  let invY := Nat.div (Nat.mul B_EVAL dy) n
  let invY2 := Nat.div (Nat.mul invY invY) B_EVAL
  let invY3 := Nat.div (Nat.mul invY2 invY) B_EVAL
  let invY4 := Nat.div (Nat.mul invY2 invY2) B_EVAL
  let invY5 := Nat.div (Nat.mul invY4 invY) B_EVAL
  let invSqrtY := Nat.sqrt (Nat.div (Nat.mul (Nat.mul B_EVAL B_EVAL) dy) n)
  refHankelPQ sVal cVal invY invY2 invY3 invY4 invY5 invSqrtY

def fastHankelInv (sc : SinCosVal) (n dy : Nat) :
    Bool × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt :=
  if !sc.ok then (false, sZero, sZero, sZero, sZero, sZero, sZero, sZero, sZero, sZero, sZero, sZero) else
  forceSInt (sMulNat (sSigned (!sc.sinNeg) sc.sinMag) LO_TO_EVAL) fun sVal =>
  forceSInt (sMulNat (sSigned (!sc.cosNeg) sc.cosMag) LO_TO_EVAL) fun cVal =>
  forceNat (Nat.div (Nat.mul B_EVAL dy) n) fun invY =>
  forceNat (Nat.div (Nat.mul invY invY) B_EVAL) fun invY2 =>
  forceNat (Nat.div (Nat.mul invY2 invY) B_EVAL) fun invY3 =>
  forceNat (Nat.div (Nat.mul invY2 invY2) B_EVAL) fun invY4 =>
  forceNat (Nat.div (Nat.mul invY4 invY) B_EVAL) fun invY5 =>
  forceNat (fastSqrt (Nat.div (Nat.mul (Nat.mul B_EVAL B_EVAL) dy) n)) fun invSqrtY =>
  fastHankelPQ sVal cVal invY invY2 invY3 invY4 invY5 invSqrtY

private theorem fastHankelInv_eq (sc : SinCosVal) (n dy : Nat) :
    fastHankelInv sc n dy = refHankelInv sc n dy := by
  unfold fastHankelInv refHankelInv
  split
  · rfl
  · simp only [forceSInt_eq, forceNat_eq, fastSqrt_eq, fastHankelPQ_eq]

private def refHankelFlatSC (sc : SinCosVal) (n dy : Nat) :
    Bool × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt :=
  if !sc.ok then (false, sZero, sZero, sZero, sZero, sZero, sZero, sZero, sZero, sZero, sZero, sZero) else
  let sVal := sMulNat (sSigned (!sc.sinNeg) sc.sinMag) LO_TO_EVAL
  let cVal := sMulNat (sSigned (!sc.cosNeg) sc.cosMag) LO_TO_EVAL
  let invY := Nat.div (Nat.mul B_EVAL dy) n
  let invY2 := Nat.div (Nat.mul invY invY) B_EVAL
  let invY3 := Nat.div (Nat.mul invY2 invY) B_EVAL
  let invY4 := Nat.div (Nat.mul invY2 invY2) B_EVAL
  let invY5 := Nat.div (Nat.mul invY4 invY) B_EVAL
  let invSqrtY := Nat.sqrt (Nat.div (Nat.mul (Nat.mul B_EVAL B_EVAL) dy) n)
  let p1 := sAdd (sOfNat (Nat.add B_EVAL (Nat.div (Nat.mul 15 invY2) 128)))
                 (sNeg (sOfNat (Nat.div (Nat.mul 4725 invY4) 32768)))
  let q1 := sAdd (sOfNat (Nat.add (Nat.div (Nat.mul 3 invY) 8)
                                  (Nat.div (Nat.mul 72765 invY5) 262144)))
                 (sNeg (sOfNat (Nat.div (Nat.mul 105 invY3) 1024)))
  let p2 := sAdd (sOfNat (Nat.add B_EVAL (Nat.div (Nat.mul 10395 invY4) 32768)))
                 (sNeg (sOfNat (Nat.div (Nat.mul 105 invY2) 128)))
  let q2 := sAdd (sOfNat (Nat.add (Nat.div (Nat.mul 15 invY) 8)
                                  (Nat.div (Nat.mul 315 invY3) 1024)))
                 (sNeg (sOfNat (Nat.div (Nat.mul 135135 invY5) 262144)))
  let h1Inner := sAdd (sMul (sAdd (sNeg p1) q1) cVal) (sMul (sAdd p1 q1) sVal)
  let h2Inner := sAdd (sMul (sAdd (sNeg p2) (sNeg q2)) cVal) (sMul (sAdd (sNeg p2) q2) sVal)
  let h1 := sTdivNat (sMulNat h1Inner HANKEL_AMP_HI) (Nat.mul B_HI B_EVAL)
  let h2 := sTdivNat (sMulNat h2Inner HANKEL_AMP_HI) (Nat.mul B_HI B_EVAL)
  let j1 := sTdivNat (sMulNat h1 invSqrtY) B_EVAL
  let j2 := sTdivNat (sMulNat h2 invSqrtY) B_EVAL
  let om4 := sTdivNat (sMulNat h1 (Nat.mul 2 (Nat.mul invY invSqrtY))) (Nat.mul B_EVAL B_EVAL)
  let om6 := sTdivNat (sMulNat h2 (Nat.mul 8 (Nat.mul invY2 invSqrtY))) (Nat.mul B_EVAL B_EVAL)
  let om8 := sTdivNat (sMulNat (sAdd om6 (sNeg om4)) (Nat.mul 24 invY2)) B_EVAL
  let om10 := sTdivNat (sMulNat (sAdd om8 (sNeg om6)) (Nat.mul 48 invY2)) B_EVAL
  let om12 := sTdivNat (sMulNat (sAdd om10 (sNeg om8)) (Nat.mul 80 invY2)) B_EVAL
  let om14 := sTdivNat (sMulNat (sAdd om12 (sNeg om10)) (Nat.mul 120 invY2)) B_EVAL
  let om16 := sTdivNat (sMulNat (sAdd om14 (sNeg om12)) (Nat.mul 168 invY2)) B_EVAL
  let om18 := sTdivNat (sMulNat (sAdd om16 (sNeg om14)) (Nat.mul 224 invY2)) B_EVAL
  let om20 := sTdivNat (sMulNat (sAdd om18 (sNeg om16)) (Nat.mul 288 invY2)) B_EVAL
  (true, j1, j2, om4, om6, om8, om10, om12, om14, om16, om18, om20)

private theorem refHankelInv_eq_flat (sc : SinCosVal) (n dy : Nat) :
    refHankelInv sc n dy = refHankelFlatSC sc n dy := by
  rcases sc with ⟨_ | _, sn, sm, cn, cm⟩ <;> rfl

private theorem evalHankelLarge20D_eq_flatSC (rHi t0Num n dy : Nat) :
    evalHankelLarge20D rHi t0Num n dy =
      refHankelFlatSC (evalSinCosNat T_GRID rHi t0Num) n dy := rfl

def fastHankel20D (rHi t0Num n dy : Nat) :
    Bool × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt :=
  fastHankelInv (evalSinCosNat T_GRID rHi t0Num) n dy

theorem fastHankel20D_eq (rHi t0Num n dy : Nat) :
    fastHankel20D rHi t0Num n dy = evalHankelLarge20D rHi t0Num n dy := by
  rw [fastHankel20D, fastHankelInv_eq, refHankelInv_eq_flat, evalHankelLarge20D_eq_flatSC]

def fastOm18Om20FromND (rHi t0Num n dy : Nat) : Bool × SInt × SInt :=
  if !(Nat.ble (Nat.mul 16 dy) n) then
    forceNat (Nat.div (Nat.mul B_SER (Nat.mul n n)) (Nat.mul 4 (Nat.mul dy dy))) fun u =>
    forceNat (Nat.div (Nat.mul u u) B_SER) fun w =>
    (true, fastSeriesUW 9 om18EvenDens om18OddDens u w, fastSeriesUW 10 om20EvenDens om20OddDens u w)
  else
    match fastHankel20D rHi t0Num n dy with
    | (ok, _, _, _, _, _, _, _, _, _, om18, om20) => (ok, om18, om20)

private def refOm18Om20FromND (rHi t0Num n dy : Nat) : Bool × SInt × SInt :=
  if !(Nat.ble (Nat.mul 16 dy) n) then
    let u := Nat.div (Nat.mul B_SER (Nat.mul n n)) (Nat.mul 4 (Nat.mul dy dy))
    let w := Nat.div (Nat.mul u u) B_SER
    let om18 := evalSeriesUW 9 om18EvenDens om18OddDens u w
    let om20 := evalSeriesUW 10 om20EvenDens om20OddDens u w
    (true, om18, om20)
  else
    let (ok, _, _, _, _, _, _, _, _, _, om18, om20) := evalHankelLarge20D rHi t0Num n dy
    (ok, om18, om20)

private theorem fastOm18Om20FromND_eq (rHi t0Num n dy : Nat) :
    fastOm18Om20FromND rHi t0Num n dy = refOm18Om20FromND rHi t0Num n dy := by
  unfold fastOm18Om20FromND refOm18Om20FromND
  split
  · simp only [forceNat_eq, fastSeriesUW_eq]
  · rw [fastHankel20D_eq]

def fastOm18Om20 (rNum rDen rHi t0Num : Nat) : Bool × SInt × SInt :=
  forceNat (Nat.mul rNum t0Num) fun n =>
  forceNat (Nat.mul T_GRID rDen) fun dy =>
  fastOm18Om20FromND rHi t0Num n dy

theorem fastOm18Om20_eq (rNum rDen rHi t0Num : Nat) :
    fastOm18Om20 rNum rDen rHi t0Num = evalOm18Om20Nat rNum rDen rHi t0Num := by
  have href : evalOm18Om20Nat rNum rDen rHi t0Num =
      refOm18Om20FromND rHi t0Num (Nat.mul rNum t0Num) (Nat.mul T_GRID rDen) := rfl
  rw [href]
  unfold fastOm18Om20
  simp only [forceNat_eq, fastOm18Om20FromND_eq]

def fastUnitSmallFromUW (t0Num u w : Nat) :
    Bool × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt :=
  forceSInt (fastSeriesUW 1 j0EvenDens j0OddDens u w) fun j0 =>
  forceSInt (fastSeriesUW 2 om4EvenDens om4OddDens u w) fun om4 =>
  forceSInt (fastSeriesUW 3 om6EvenDens om6OddDens u w) fun om6 =>
  forceSInt (fastSeriesUW 4 om8EvenDens om8OddDens u w) fun om8 =>
  forceSInt (fastSeriesUW 5 om10EvenDens om10OddDens u w) fun om10 =>
  forceSInt (fastSeriesUW 6 om12EvenDens om12OddDens u w) fun om12 =>
  forceSInt (fastSeriesUW 7 om14EvenDens om14OddDens u w) fun om14 =>
  forceSInt (fastSeriesUW 8 om16EvenDens om16OddDens u w) fun om16 =>
  forceSInt (fastSeriesUW 9 om18EvenDens om18OddDens u w) fun om18 =>
  (true, sTdivNat (sMulNat om4 t0Num) (Nat.mul 2 T_GRID), sAdd om4 (sNeg j0), om4, om6, om8, om10, om12, om14, om16, om18)

private def refUnitSmallFromUW (t0Num u w : Nat) :
    Bool × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt :=
  let j0 := evalSeriesUW 1 j0EvenDens j0OddDens u w
  let om4 := evalSeriesUW 2 om4EvenDens om4OddDens u w
  let om6 := evalSeriesUW 3 om6EvenDens om6OddDens u w
  let om8 := evalSeriesUW 4 om8EvenDens om8OddDens u w
  let om10 := evalSeriesUW 5 om10EvenDens om10OddDens u w
  let om12 := evalSeriesUW 6 om12EvenDens om12OddDens u w
  let om14 := evalSeriesUW 7 om14EvenDens om14OddDens u w
  let om16 := evalSeriesUW 8 om16EvenDens om16OddDens u w
  let om18 := evalSeriesUW 9 om18EvenDens om18OddDens u w
  let j1 := sTdivNat (sMulNat om4 t0Num) (Nat.mul 2 T_GRID)
  (true, j1, sAdd om4 (sNeg j0), om4, om6, om8, om10, om12, om14, om16, om18)

private theorem fastUnitSmallFromUW_eq (t0Num u w : Nat) :
    fastUnitSmallFromUW t0Num u w = refUnitSmallFromUW t0Num u w := by
  unfold fastUnitSmallFromUW refUnitSmallFromUW
  simp only [forceSInt_eq, fastSeriesUW_eq]

private def refUnit20D (t0Num : Nat) :
    Bool × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt :=
  if !(Nat.ble (Nat.mul 16 T_GRID) t0Num) then
    let u := Nat.div (Nat.mul B_SER (Nat.mul t0Num t0Num)) (Nat.mul 4 (Nat.mul T_GRID T_GRID))
    let w := Nat.div (Nat.mul u u) B_SER
    refUnitSmallFromUW t0Num u w
  else
    let (ok, j1, j2, om4, om6, om8, om10, om12, om14, om16, om18, _) := evalHankelLarge20D B_HI t0Num t0Num T_GRID
    (ok, j1, j2, om4, om6, om8, om10, om12, om14, om16, om18)

def fastUnit20D (t0Num : Nat) :
    Bool × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt :=
  if !(Nat.ble (Nat.mul 16 T_GRID) t0Num) then
    forceNat (Nat.div (Nat.mul B_SER (Nat.mul t0Num t0Num)) (Nat.mul 4 (Nat.mul T_GRID T_GRID))) fun u =>
    forceNat (Nat.div (Nat.mul u u) B_SER) fun w =>
    fastUnitSmallFromUW t0Num u w
  else
    match fastHankel20D B_HI t0Num t0Num T_GRID with
    | (ok, j1, j2, om4, om6, om8, om10, om12, om14, om16, om18, _) =>
      (ok, j1, j2, om4, om6, om8, om10, om12, om14, om16, om18)

theorem fastUnit20D_eq (t0Num : Nat) :
    fastUnit20D t0Num = evalUnitBessel20D t0Num := by
  have href : evalUnitBessel20D t0Num = refUnit20D t0Num := rfl
  rw [href]
  unfold fastUnit20D refUnit20D
  split
  · simp only [forceNat_eq, fastUnitSmallFromUW_eq]
  · rw [fastHankel20D_eq]

def fastAccum (t0Num tLoNum : Nat) :
    List RationalRadius → SInt → SInt → Nat → Nat → Bool × SInt × SInt × Nat × Nat
  | [], gAcc, lAcc, constAcc, decayAcc => (true, gAcc, lAcc, constAcc, decayAcc)
  | r :: rs, gAcc, lAcc, constAcc, decayAcc =>
    match fastOm18Om20 r.rNum r.rDen r.rHi t0Num with
    | (false, _, _) => (false, sZero, sZero, 0, 0)
    | (true, om18, om20) =>
      forceSInt om18 fun om18v =>
      forceSInt om20 fun om20v =>
      forceSInt (sAdd gAcc (sMul r.alpha om20v)) fun gNext =>
      forceSInt (sAdd lAcc (sMul (sMulNat r.alpha 18) (sAdd om18v (sNeg om20v)))) fun lNext =>
      if Nat.ble (Nat.mul (Nat.mul 16 T_GRID) r.rDen) (Nat.mul r.rNum tLoNum) then
        fastAccum t0Num tLoNum rs gNext lNext constAcc
          (Nat.add decayAcc (Nat.mul 2 r.alpha.mag))
      else
        forceNat (cdivNat (Nat.mul r.alpha.mag (Nat.mul r.rNum r.rNum))
                          (Nat.mul 4 (Nat.mul r.rDen r.rDen))) fun rCurv =>
        fastAccum t0Num tLoNum rs gNext lNext (Nat.add constAcc rCurv) decayAcc

theorem fastAccum_eq (t0Num tLoNum : Nat) :
    ∀ (rs : List RationalRadius) (gAcc lAcc : SInt) (cAcc dAcc : Nat),
      fastAccum t0Num tLoNum rs gAcc lAcc cAcc dAcc =
        accumRadiiMidpoint20D t0Num tLoNum rs gAcc lAcc cAcc dAcc
  | [], _, _, _, _ => rfl
  | r :: rs, gAcc, lAcc, cAcc, dAcc => by
    unfold fastAccum accumRadiiMidpoint20D
    rw [fastOm18Om20_eq]
    rcases evalOm18Om20Nat r.rNum r.rDen r.rHi t0Num with ⟨_ | _, om18, om20⟩
    · rfl
    · dsimp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      simp only [forceSInt_eq, forceNat_eq]
      split <;> exact fastAccum_eq t0Num tLoNum rs _ _ _ _

def fastMidpointPostAccum (cert : GlobalCert20D) (t0Num hNum tLoNum om4Curv : Nat)
    (accRes : Bool × SInt × SInt × Nat × Nat) : Bool :=
  match accRes with
  | (false, _, _, _, _) => false
  | (true, gApp, lApp, constCurv, decayCurv) =>
    if gApp.neg then false else
    let mEff := Nat.add om4Curv (Nat.add constCurv (cdivNat (Nat.mul (Nat.mul T_GRID T_GRID) decayCurv) (Nat.mul tLoNum tLoNum)))
    let quadTerm := cdivNat (Nat.mul (Nat.mul (Nat.mul (Nat.mul B_EVAL t0Num) mEff) hNum) hNum) (Nat.mul T_GRID T_GRID)
    let rhs := Nat.add (Nat.mul t0Num cert.errG) (Nat.add (Nat.mul hNum (Nat.add lApp.mag cert.errL)) quadTerm)
    Nat.ble rhs (Nat.mul t0Num gApp.mag)

private def refMidpointPostAccum (cert : GlobalCert20D) (t0Num hNum tLoNum om4Curv : Nat)
    (accRes : Bool × SInt × SInt × Nat × Nat) : Bool :=
  let (radsOk, gApp, lApp, constCurv, decayCurv) := accRes
  if !radsOk || gApp.neg then false else
  let mEff := Nat.add om4Curv
    (Nat.add constCurv
      (cdivNat (Nat.mul (Nat.mul T_GRID T_GRID) decayCurv) (Nat.mul tLoNum tLoNum)))
  let quadTerm := cdivNat
    (Nat.mul (Nat.mul (Nat.mul (Nat.mul B_EVAL t0Num) mEff) hNum) hNum)
    (Nat.mul T_GRID T_GRID)
  let rhs := Nat.add (Nat.mul t0Num cert.errG)
               (Nat.add (Nat.mul hNum (Nat.add lApp.mag cert.errL)) quadTerm)
  Nat.ble rhs (Nat.mul t0Num gApp.mag)

private theorem fastMidpointPostAccum_eq (cert : GlobalCert20D) (t0Num hNum tLoNum om4Curv : Nat)
    (accRes : Bool × SInt × SInt × Nat × Nat) :
    fastMidpointPostAccum cert t0Num hNum tLoNum om4Curv accRes =
      refMidpointPostAccum cert t0Num hNum tLoNum om4Curv accRes := by
  rcases accRes with ⟨_ | _, ⟨_ | _, gMag⟩, lApp, constCurv, decayCurv⟩ <;> rfl

def fastMidpointFromUnit (cert : GlobalCert20D) (t0Num hNum tLoNum sLo : Nat)
    (uRes : Bool × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt) : Bool :=
  match uRes with
  | (false, _, _, _, _, _, _, _, _, _, _) => false
  | (true, j1Val, j2Val, om4Val, om6Val, om8Val, om10Val, om12Val, om14Val, om16Val, om18Val) =>
    forceSInt j1Val fun j1v => forceSInt j2Val fun j2v =>
    forceSInt om4Val fun om4v => forceSInt om6Val fun om6v =>
    forceSInt om8Val fun om8v => forceSInt om10Val fun om10v =>
    forceSInt om12Val fun om12v => forceSInt om14Val fun om14v =>
    forceSInt om16Val fun om16v => forceSInt om18Val fun om18v =>
    let cJ2Scaled := sMulNat cert.cBesselTwo 2
    let cFourScaled := sMulNat cert.cFour 2
    let cSixScaled := sMulNat cert.cSix 2
    let cEightScaled := sMulNat cert.cEight 2
    let cTenScaled := sMulNat cert.cTen 2
    let cTwelveScaled := sMulNat cert.cTwelve 2
    let cFourteenScaled := sMulNat cert.cFourteen 2
    let cSixteenScaled := sMulNat cert.cSixteen 2
    let cEighteenScaled := sMulNat cert.cEighteen 2
    forceSInt (sAdd (sOfNat (Nat.mul cert.zZeroScaled B_EVAL))
                (sAdd (sMul cJ2Scaled j2v)
                  (sAdd (sMul cFourScaled om4v)
                    (sAdd (sMul cSixScaled om6v)
                      (sAdd (sMul cEightScaled om8v)
                        (sAdd (sMul cTenScaled om10v)
                          (sAdd (sMul cTwelveScaled om12v)
                            (sAdd (sMul cFourteenScaled om14v)
                              (sAdd (sMul cSixteenScaled om16v)
                                    (sMul cEighteenScaled om18v)))))))))) fun gInit =>
    let tj1 := sTdivNat (sMulNat j1v t0Num) T_GRID
    let lJ2 := sAdd tj1 (sNeg (sMulNat j2v 2))
    forceSInt (sAdd (sMul cJ2Scaled lJ2)
                (sAdd (sMul (sNeg (sMulNat cFourScaled 2)) j2v)
                  (sAdd (sMul (sMulNat cSixScaled 4) (sAdd om4v (sNeg om6v)))
                    (sAdd (sMul (sMulNat cEightScaled 6) (sAdd om6v (sNeg om8v)))
                      (sAdd (sMul (sMulNat cTenScaled 8) (sAdd om8v (sNeg om10v)))
                        (sAdd (sMul (sMulNat cTwelveScaled 10) (sAdd om10v (sNeg om12v)))
                          (sAdd (sMul (sMulNat cFourteenScaled 12) (sAdd om12v (sNeg om14v)))
                            (sAdd (sMul (sMulNat cSixteenScaled 14) (sAdd om14v (sNeg om16v)))
                                  (sMul (sMulNat cEighteenScaled 16) (sAdd om16v (sNeg om18v))))))))))) fun lInit =>
    let j2Curv := if Nat.ble (Nat.mul 4 T_GRID) tLoNum then cdivNat (Nat.mul 5 cJ2Scaled.mag) (Nat.mul 8 sLo) else cdivNat cJ2Scaled.mag 2
    let om4Curv := if Nat.ble (Nat.mul 4 T_GRID) tLoNum then cdivNat (Nat.mul (Nat.mul T_GRID cFourScaled.mag) (Nat.add tLoNum (Nat.mul 3 T_GRID))) (Nat.mul sLo (Nat.mul tLoNum tLoNum)) else cdivNat cFourScaled.mag 8
    forceNat (Nat.add j2Curv (if Nat.ble (Nat.mul 16 T_GRID) tLoNum then 0 else Nat.add (cdivNat cSixScaled.mag 4) (Nat.add (cdivNat cEightScaled.mag 4) (Nat.add (cdivNat cTenScaled.mag 4) (Nat.add (cdivNat cTwelveScaled.mag 4) (Nat.add (cdivNat cFourteenScaled.mag 4) (Nat.add (cdivNat cSixteenScaled.mag 4) (cdivNat cEighteenScaled.mag 4)))))))) fun initConst =>
    forceNat (if Nat.ble (Nat.mul 16 T_GRID) tLoNum then Nat.add (Nat.mul 2 cSixScaled.mag) (Nat.add cEightScaled.mag (Nat.add cTenScaled.mag (Nat.add cTwelveScaled.mag (Nat.add (Nat.mul 2 cFourteenScaled.mag) (Nat.add (Nat.mul 2 cSixteenScaled.mag) (Nat.mul 2 cEighteenScaled.mag)))))) else 0) fun initDecay =>
    fastMidpointPostAccum cert t0Num hNum tLoNum om4Curv
      (fastAccum t0Num tLoNum cert.rads gInit lInit initConst initDecay)

private def refMidpointFromUnit (cert : GlobalCert20D) (t0Num hNum tLoNum sLo : Nat)
    (uRes : Bool × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt) : Bool :=
  let (uOk, j1Val, j2Val, om4Val, om6Val, om8Val, om10Val, om12Val, om14Val, om16Val, om18Val) := uRes
  if !uOk then false else
  let cJ2Scaled := sMulNat cert.cBesselTwo 2
  let cFourScaled := sMulNat cert.cFour 2
  let cSixScaled := sMulNat cert.cSix 2
  let cEightScaled := sMulNat cert.cEight 2
  let cTenScaled := sMulNat cert.cTen 2
  let cTwelveScaled := sMulNat cert.cTwelve 2
  let cFourteenScaled := sMulNat cert.cFourteen 2
  let cSixteenScaled := sMulNat cert.cSixteen 2
  let cEighteenScaled := sMulNat cert.cEighteen 2
  let gInit := sAdd (sOfNat (Nat.mul cert.zZeroScaled B_EVAL))
                 (sAdd (sMul cJ2Scaled j2Val)
                   (sAdd (sMul cFourScaled om4Val)
                     (sAdd (sMul cSixScaled om6Val)
                       (sAdd (sMul cEightScaled om8Val)
                         (sAdd (sMul cTenScaled om10Val)
                           (sAdd (sMul cTwelveScaled om12Val)
                             (sAdd (sMul cFourteenScaled om14Val)
                               (sAdd (sMul cSixteenScaled om16Val)
                                     (sMul cEighteenScaled om18Val)))))))))
  let tj1 := sTdivNat (sMulNat j1Val t0Num) T_GRID
  let lJ2 := sAdd tj1 (sNeg (sMulNat j2Val 2))
  let lInit := sAdd (sMul cJ2Scaled lJ2)
                 (sAdd (sMul (sNeg (sMulNat cFourScaled 2)) j2Val)
                   (sAdd (sMul (sMulNat cSixScaled 4) (sAdd om4Val (sNeg om6Val)))
                     (sAdd (sMul (sMulNat cEightScaled 6) (sAdd om6Val (sNeg om8Val)))
                       (sAdd (sMul (sMulNat cTenScaled 8) (sAdd om8Val (sNeg om10Val)))
                         (sAdd (sMul (sMulNat cTwelveScaled 10) (sAdd om10Val (sNeg om12Val)))
                           (sAdd (sMul (sMulNat cFourteenScaled 12) (sAdd om12Val (sNeg om14Val)))
                             (sAdd (sMul (sMulNat cSixteenScaled 14) (sAdd om14Val (sNeg om16Val)))
                                   (sMul (sMulNat cEighteenScaled 16) (sAdd om16Val (sNeg om18Val))))))))))
  let j2Curv :=
    if Nat.ble (Nat.mul 4 T_GRID) tLoNum then
      cdivNat (Nat.mul 5 cJ2Scaled.mag) (Nat.mul 8 sLo)
    else cdivNat cJ2Scaled.mag 2
  let om4Curv :=
    if Nat.ble (Nat.mul 4 T_GRID) tLoNum then
      cdivNat (Nat.mul (Nat.mul T_GRID cFourScaled.mag) (Nat.add tLoNum (Nat.mul 3 T_GRID)))
              (Nat.mul sLo (Nat.mul tLoNum tLoNum))
    else cdivNat cFourScaled.mag 8
  let initConst :=
    Nat.add j2Curv
      (if Nat.ble (Nat.mul 16 T_GRID) tLoNum then 0
       else Nat.add (cdivNat cSixScaled.mag 4)
              (Nat.add (cdivNat cEightScaled.mag 4)
                (Nat.add (cdivNat cTenScaled.mag 4)
                  (Nat.add (cdivNat cTwelveScaled.mag 4)
                    (Nat.add (cdivNat cFourteenScaled.mag 4)
                      (Nat.add (cdivNat cSixteenScaled.mag 4)
                               (cdivNat cEighteenScaled.mag 4)))))))
  let initDecay :=
    if Nat.ble (Nat.mul 16 T_GRID) tLoNum then
      Nat.add (Nat.mul 2 cSixScaled.mag)
        (Nat.add cEightScaled.mag
          (Nat.add cTenScaled.mag
            (Nat.add cTwelveScaled.mag
              (Nat.add (Nat.mul 2 cFourteenScaled.mag)
                (Nat.add (Nat.mul 2 cSixteenScaled.mag)
                         (Nat.mul 2 cEighteenScaled.mag))))))
    else 0
  refMidpointPostAccum cert t0Num hNum tLoNum om4Curv
    (accumRadiiMidpoint20D t0Num tLoNum cert.rads gInit lInit initConst initDecay)

private theorem fastMidpointFromUnit_eq (cert : GlobalCert20D) (t0Num hNum tLoNum sLo : Nat)
    (uRes : Bool × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt) :
    fastMidpointFromUnit cert t0Num hNum tLoNum sLo uRes =
      refMidpointFromUnit cert t0Num hNum tLoNum sLo uRes := by
  rcases uRes with ⟨_ | _, j1, j2, o4, o6, o8, o10, o12, o14, o16, o18⟩
  · rfl
  · unfold fastMidpointFromUnit refMidpointFromUnit
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, forceSInt_eq, forceNat_eq,
      fastAccum_eq, fastMidpointPostAccum_eq]

private def refMidpoint20D (cert : GlobalCert20D) (t0Num hNum : Nat) : Bool :=
  let tTail := Nat.mul cert.sTail cert.sTail
  if !(Nat.ble 1 hNum && Nat.ble (Nat.add T_GRID hNum) t0Num &&
       Nat.ble (Nat.add t0Num hNum) (Nat.mul tTail T_GRID)) then false
  else
    let tLoNum := Nat.sub t0Num hNum
    let sLo := Nat.sqrt (Nat.div tLoNum T_GRID)
    refMidpointFromUnit cert t0Num hNum tLoNum sLo (evalUnitBessel20D t0Num)

def fastMidpoint20D (cert : GlobalCert20D) (t0Num hNum : Nat) : Bool :=
  let tTail := Nat.mul cert.sTail cert.sTail
  if !(Nat.ble 1 hNum && Nat.ble (Nat.add T_GRID hNum) t0Num &&
       Nat.ble (Nat.add t0Num hNum) (Nat.mul tTail T_GRID)) then false
  else
    forceNat (Nat.sub t0Num hNum) fun tLoNum =>
    forceNat (fastSqrt (Nat.div tLoNum T_GRID)) fun sLo =>
    fastMidpointFromUnit cert t0Num hNum tLoNum sLo (fastUnit20D t0Num)

theorem fastMidpoint20D_eq (cert : GlobalCert20D) (t0Num hNum : Nat) :
    fastMidpoint20D cert t0Num hNum = checkMidpointAt20D cert t0Num hNum := by
  have href : checkMidpointAt20D cert t0Num hNum = refMidpoint20D cert t0Num hNum := rfl
  rw [href]
  unfold fastMidpoint20D refMidpoint20D
  dsimp only
  split
  · rfl
  · simp only [forceNat_eq, fastSqrt_eq, fastUnit20D_eq, fastMidpointFromUnit_eq]

def fastBandChain20D (cert : GlobalCert20D) : Nat → Nat → List Nat → Bool
  | cur, targetEnd, [] => Nat.beq cur targetEnd
  | cur, targetEnd, h :: hs =>
    Nat.ble T_GRID cur &&
    forceNat (Nat.add cur h) (fun mid => fastMidpoint20D cert mid h) &&
    forceNat (Nat.add cur (Nat.mul 2 h)) (fun nxt => fastBandChain20D cert nxt targetEnd hs)

theorem fastBandChain20D_eq (cert : GlobalCert20D) :
    ∀ (cur targetEnd : Nat) (hs : List Nat),
      fastBandChain20D cert cur targetEnd hs = checkBandChain20D cert cur targetEnd hs
  | cur, targetEnd, [] => rfl
  | cur, targetEnd, h :: hs => by
    simp only [fastBandChain20D, checkBandChain20D, forceNat_eq, fastMidpoint20D_eq,
      fastBandChain20D_eq cert (Nat.add cur (Nat.mul 2 h)) targetEnd hs]

theorem checkBandChain20D_of_fast {cert : GlobalCert20D} {cur targetEnd : Nat} {hs : List Nat}
    (h : fastBandChain20D cert cur targetEnd hs = true) :
    checkBandChain20D cert cur targetEnd hs = true := by
  rwa [← fastBandChain20D_eq]

theorem checkBandChain20D_append (cert : GlobalCert20D) (cur mid targetEnd : Nat)
    (hsFirst hsSecond : List Nat)
    (hFirst : checkBandChain20D cert cur mid hsFirst = true)
    (hSecond : checkBandChain20D cert mid targetEnd hsSecond = true) :
    checkBandChain20D cert cur targetEnd (hsFirst ++ hsSecond) = true := by
  induction hsFirst generalizing cur with
  | nil =>
    have hcm : cur = mid := Nat.beq_eq.mp hFirst
    subst hcm
    exact hSecond
  | cons h hs ih =>
    simp only [List.cons_append, checkBandChain20D, Bool.and_eq_true] at hFirst ⊢
    exact ⟨hFirst.1, ih (Nat.add cur (Nat.mul 2 h)) hFirst.2⟩

end TruthMines.UnitDistanceDensity20D
