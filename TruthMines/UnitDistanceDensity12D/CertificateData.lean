import TruthMines.UnitDistanceDensity12D.IntervalChecker

/-!
# Rational Planar-Hypermetric Dual Certificate Data for `m₁(ℝ¹²) ≤ 1413 / 4000000`

Exact integer parameters at denominator `W_DEN = 10^12` (`bBoundNum = 353250000`, so
`B = 1413 / 4000000 = 0.00035325 < 1 / 2830`) combining the five-rung spherical Bessel
scale-derivative ladder `(Ω₁₂, Ω₁₀, Ω₈, Ω₆, Ω₄, J₂)` with seven dyadic three-point rational
hypermetric cuts across `21` rational radii and asymptotic tail cutoff
`sTail = 64` (`tTail = 4096`).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity12D

/-- Certified global dual parameters for `m₁(ℝ¹²) ≤ 1413 / 4000000 = 0.00035325`. -/
def cert12DGlobal : GlobalCert12D where
  bBoundNum := 353250000
  cTwelve := ⟨false, 1266995311062⟩
  cTen := ⟨true, 1446069136785⟩
  cEight := ⟨false, 1387636692391⟩
  cSix := ⟨true, 278114144253⟩
  cFour := ⟨false, 69198104854⟩
  cBesselTwo := ⟨false, 16750445⟩
  zZeroScaled := 6527302
  mQuadUb := 487301705355
  errG := 102582517093312
  errL := 1754416450886112
  sTail := 64
  cuts := [
    { -- tri(22/256,22/256)
      arity := 3
      coordDen := 128
      pts := [(⟨false, 0⟩, ⟨false, 0⟩), (⟨false, 11⟩, ⟨false, 0⟩), (⟨false, 22⟩, ⟨false, 0⟩)]
      bs := [⟨false, 1⟩, ⟨true, 1⟩, ⟨false, 1⟩]
      weightNum := 178134513
      distIdxMat := [
        [0, 7, 20],
        [7, 0, 7],
        [20, 7, 0]
      ]
    },
    { -- tri(12/256,28/256)
      arity := 3
      coordDen := 64
      pts := [(⟨false, 0⟩, ⟨false, 0⟩), (⟨false, 3⟩, ⟨false, 0⟩), (⟨false, 10⟩, ⟨false, 0⟩)]
      bs := [⟨false, 1⟩, ⟨true, 1⟩, ⟨false, 1⟩]
      weightNum := 63323109
      distIdxMat := [
        [0, 6, 19],
        [6, 0, 8],
        [19, 8, 0]
      ]
    },
    { -- tri(10/256,29/256)
      arity := 3
      coordDen := 256
      pts := [(⟨false, 0⟩, ⟨false, 0⟩), (⟨false, 10⟩, ⟨false, 0⟩), (⟨false, 39⟩, ⟨false, 0⟩)]
      bs := [⟨false, 1⟩, ⟨true, 1⟩, ⟨false, 1⟩]
      weightNum := 28050282
      distIdxMat := [
        [0, 5, 18],
        [5, 0, 9],
        [18, 9, 0]
      ]
    },
    { -- tri(8/256,30/256)
      arity := 3
      coordDen := 128
      pts := [(⟨false, 0⟩, ⟨false, 0⟩), (⟨false, 4⟩, ⟨false, 0⟩), (⟨false, 19⟩, ⟨false, 0⟩)]
      bs := [⟨false, 1⟩, ⟨true, 1⟩, ⟨false, 1⟩]
      weightNum := 28315255
      distIdxMat := [
        [0, 4, 17],
        [4, 0, 10],
        [17, 10, 0]
      ]
    },
    { -- tri(6/256,31/256)
      arity := 3
      coordDen := 256
      pts := [(⟨false, 0⟩, ⟨false, 0⟩), (⟨false, 6⟩, ⟨false, 0⟩), (⟨false, 37⟩, ⟨false, 0⟩)]
      bs := [⟨false, 1⟩, ⟨true, 1⟩, ⟨false, 1⟩]
      weightNum := 21142707
      distIdxMat := [
        [0, 3, 16],
        [3, 0, 11],
        [16, 11, 0]
      ]
    },
    { -- tri(4/256,32/256)
      arity := 3
      coordDen := 64
      pts := [(⟨false, 0⟩, ⟨false, 0⟩), (⟨false, 1⟩, ⟨false, 0⟩), (⟨false, 9⟩, ⟨false, 0⟩)]
      bs := [⟨false, 1⟩, ⟨true, 1⟩, ⟨false, 1⟩]
      weightNum := 18977335
      distIdxMat := [
        [0, 2, 15],
        [2, 0, 12],
        [15, 12, 0]
      ]
    },
    { -- tri(2/256,33/256)
      arity := 3
      coordDen := 256
      pts := [(⟨false, 0⟩, ⟨false, 0⟩), (⟨false, 2⟩, ⟨false, 0⟩), (⟨false, 35⟩, ⟨false, 0⟩)]
      bs := [⟨false, 1⟩, ⟨true, 1⟩, ⟨false, 1⟩]
      weightNum := 12043148
      distIdxMat := [
        [0, 1, 14],
        [1, 0, 13],
        [14, 13, 0]
      ]
    }
  ]
  rads := [
    ⟨1, 128, 2199023255552, ⟨false, 24086296⟩⟩,
    ⟨1, 64, 4398046511104, ⟨false, 37954670⟩⟩,
    ⟨3, 128, 6597069766656, ⟨false, 42285414⟩⟩,
    ⟨1, 32, 8796093022208, ⟨false, 56630510⟩⟩,
    ⟨5, 128, 10995116277760, ⟨false, 56100564⟩⟩,
    ⟨3, 64, 13194139533312, ⟨false, 126646218⟩⟩,
    ⟨11, 128, 24189255811072, ⟨false, 712538052⟩⟩,
    ⟨7, 64, 30786325577728, ⟨false, 126646218⟩⟩,
    ⟨29, 256, 31885837205504, ⟨false, 56100564⟩⟩,
    ⟨15, 128, 32985348833280, ⟨false, 56630510⟩⟩,
    ⟨31, 256, 34084860461056, ⟨false, 42285414⟩⟩,
    ⟨1, 8, 35184372088832, ⟨false, 37954670⟩⟩,
    ⟨33, 256, 36283883716608, ⟨false, 24086296⟩⟩,
    ⟨35, 256, 38482906972160, ⟨true, 24086296⟩⟩,
    ⟨9, 64, 39582418599936, ⟨true, 37954670⟩⟩,
    ⟨37, 256, 40681930227712, ⟨true, 42285414⟩⟩,
    ⟨19, 128, 41781441855488, ⟨true, 56630510⟩⟩,
    ⟨39, 256, 42880953483264, ⟨true, 56100564⟩⟩,
    ⟨5, 32, 43980465111040, ⟨true, 126646218⟩⟩,
    ⟨11, 64, 48378511622144, ⟨true, 356269026⟩⟩,
    ⟨1, 1, 281474976710656, ⟨false, 2533990622124⟩⟩
  ]

/-- Kernel-verified global certificate check (`checkGlobalCert12D cert12DGlobal = true`). -/
theorem cert12DGlobal_valid : checkGlobalCert12D cert12DGlobal = true := by
  decide +kernel

/-! ### Call-by-Value Forced Kernel Evaluator Equivalent to `checkBandChain12D` -/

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
  forceNat (fastSqrtCand 33 n 4294967296 0) fun s =>
  if Nat.ble (Nat.mul s s) n && !(Nat.ble (Nat.mul (Nat.add s 1) (Nat.add s 1)) n) then
    s
  else
    Nat.sqrt n

theorem fastSqrt_eq (n : Nat) : fastSqrt n = Nat.sqrt n := by
  unfold fastSqrt
  rw [forceNat_eq]
  generalize fastSqrtCand 33 n 4294967296 0 = s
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
  if Nat.ble od ev then sOfNat (Nat.div (Nat.sub ev od) SER_TO_LO)
  else ⟨true, Nat.div (Nat.sub od ev) SER_TO_LO⟩

theorem fastSeriesUW_eq (nuPlus1 : Nat) (evenDens oddDens : List Nat) (u w : Nat) :
    fastSeriesUW nuPlus1 evenDens oddDens u w = evalSeriesUW nuPlus1 evenDens oddDens u w := by
  unfold fastSeriesUW evalSeriesUW
  simp only [forceNat_eq, fastPosHorner_eq]

private def refHankelOut (h1 h2 : SInt) (invY invY2 invSqrtY : Nat) :
    Bool × SInt × SInt × SInt × SInt × SInt × SInt × SInt :=
  let j1 := sTdivNat (sMulNat h1 invSqrtY) B_LO
  let j2 := sTdivNat (sMulNat h2 invSqrtY) B_LO
  let om4 := sTdivNat (sMulNat h1 (Nat.mul 2 (Nat.mul invY invSqrtY))) (Nat.mul B_LO B_LO)
  let om6 := sTdivNat (sMulNat h2 (Nat.mul 8 (Nat.mul invY2 invSqrtY))) (Nat.mul B_LO B_LO)
  let om8 := sTdivNat (sMulNat (sAdd om6 (sNeg om4)) (Nat.mul 24 invY2)) B_LO
  let om10 := sTdivNat (sMulNat (sAdd om8 (sNeg om6)) (Nat.mul 48 invY2)) B_LO
  let om12 := sTdivNat (sMulNat (sAdd om10 (sNeg om8)) (Nat.mul 80 invY2)) B_LO
  (true, j1, j2, om4, om6, om8, om10, om12)

def fastHankelOut (h1 h2 : SInt) (invY invY2 invSqrtY : Nat) :
    Bool × SInt × SInt × SInt × SInt × SInt × SInt × SInt :=
  forceSInt (sTdivNat (sMulNat h1 invSqrtY) B_LO) fun j1 =>
  forceSInt (sTdivNat (sMulNat h2 invSqrtY) B_LO) fun j2 =>
  forceSInt (sTdivNat (sMulNat h1 (Nat.mul 2 (Nat.mul invY invSqrtY))) (Nat.mul B_LO B_LO)) fun om4 =>
  forceSInt (sTdivNat (sMulNat h2 (Nat.mul 8 (Nat.mul invY2 invSqrtY))) (Nat.mul B_LO B_LO)) fun om6 =>
  forceSInt (sTdivNat (sMulNat (sAdd om6 (sNeg om4)) (Nat.mul 24 invY2)) B_LO) fun om8 =>
  forceSInt (sTdivNat (sMulNat (sAdd om8 (sNeg om6)) (Nat.mul 48 invY2)) B_LO) fun om10 =>
  forceSInt (sTdivNat (sMulNat (sAdd om10 (sNeg om8)) (Nat.mul 80 invY2)) B_LO) fun om12 =>
  (true, j1, j2, om4, om6, om8, om10, om12)

private theorem fastHankelOut_eq (h1 h2 : SInt) (invY invY2 invSqrtY : Nat) :
    fastHankelOut h1 h2 invY invY2 invSqrtY = refHankelOut h1 h2 invY invY2 invSqrtY := by
  unfold fastHankelOut refHankelOut
  simp only [forceSInt_eq]

private def refHankelH (p1 q1 p2 q2 sVal cVal : SInt) (invY invY2 invSqrtY : Nat) :
    Bool × SInt × SInt × SInt × SInt × SInt × SInt × SInt :=
  let h1 := sTdivNat (sMulNat (sAdd (sMul (sAdd (sNeg p1) q1) cVal) (sMul (sAdd p1 q1) sVal)) HANKEL_AMP_HI) (Nat.mul B_HI B_LO)
  let h2 := sTdivNat (sMulNat (sAdd (sMul (sAdd (sNeg p2) (sNeg q2)) cVal) (sMul (sAdd (sNeg p2) q2) sVal)) HANKEL_AMP_HI) (Nat.mul B_HI B_LO)
  refHankelOut h1 h2 invY invY2 invSqrtY

def fastHankelH (p1 q1 p2 q2 sVal cVal : SInt) (invY invY2 invSqrtY : Nat) :
    Bool × SInt × SInt × SInt × SInt × SInt × SInt × SInt :=
  forceSInt (sTdivNat (sMulNat (sAdd (sMul (sAdd (sNeg p1) q1) cVal) (sMul (sAdd p1 q1) sVal)) HANKEL_AMP_HI) (Nat.mul B_HI B_LO)) fun h1 =>
  forceSInt (sTdivNat (sMulNat (sAdd (sMul (sAdd (sNeg p2) (sNeg q2)) cVal) (sMul (sAdd (sNeg p2) q2) sVal)) HANKEL_AMP_HI) (Nat.mul B_HI B_LO)) fun h2 =>
  fastHankelOut h1 h2 invY invY2 invSqrtY

private theorem fastHankelH_eq (p1 q1 p2 q2 sVal cVal : SInt) (invY invY2 invSqrtY : Nat) :
    fastHankelH p1 q1 p2 q2 sVal cVal invY invY2 invSqrtY =
      refHankelH p1 q1 p2 q2 sVal cVal invY invY2 invSqrtY := by
  unfold fastHankelH refHankelH
  simp only [forceSInt_eq, fastHankelOut_eq]

private def refHankelPQ (sVal cVal : SInt) (invY invY2 invY3 invY4 invY5 invSqrtY : Nat) :
    Bool × SInt × SInt × SInt × SInt × SInt × SInt × SInt :=
  let p1 := sAdd (sOfNat (Nat.add B_LO (Nat.div (Nat.mul 15 invY2) 128)))
                 (sNeg (sOfNat (Nat.div (Nat.mul 4725 invY4) 32768)))
  let q1 := sAdd (sOfNat (Nat.add (Nat.div (Nat.mul 3 invY) 8)
                                  (Nat.div (Nat.mul 72765 invY5) 262144)))
                 (sNeg (sOfNat (Nat.div (Nat.mul 105 invY3) 1024)))
  let p2 := sAdd (sOfNat (Nat.add B_LO (Nat.div (Nat.mul 10395 invY4) 32768)))
                 (sNeg (sOfNat (Nat.div (Nat.mul 105 invY2) 128)))
  let q2 := sAdd (sOfNat (Nat.add (Nat.div (Nat.mul 15 invY) 8)
                                  (Nat.div (Nat.mul 315 invY3) 1024)))
                 (sNeg (sOfNat (Nat.div (Nat.mul 135135 invY5) 262144)))
  refHankelH p1 q1 p2 q2 sVal cVal invY invY2 invSqrtY

def fastHankelPQ (sVal cVal : SInt) (invY invY2 invY3 invY4 invY5 invSqrtY : Nat) :
    Bool × SInt × SInt × SInt × SInt × SInt × SInt × SInt :=
  forceSInt (sAdd (sOfNat (Nat.add B_LO (Nat.div (Nat.mul 15 invY2) 128)))
                  (sNeg (sOfNat (Nat.div (Nat.mul 4725 invY4) 32768)))) fun p1 =>
  forceSInt (sAdd (sOfNat (Nat.add (Nat.div (Nat.mul 3 invY) 8)
                                   (Nat.div (Nat.mul 72765 invY5) 262144)))
                  (sNeg (sOfNat (Nat.div (Nat.mul 105 invY3) 1024)))) fun q1 =>
  forceSInt (sAdd (sOfNat (Nat.add B_LO (Nat.div (Nat.mul 10395 invY4) 32768)))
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
    Bool × SInt × SInt × SInt × SInt × SInt × SInt × SInt :=
  if !sc.ok then (false, sZero, sZero, sZero, sZero, sZero, sZero, sZero) else
  let sVal := sSigned (!sc.sinNeg) sc.sinMag
  let cVal := sSigned (!sc.cosNeg) sc.cosMag
  let invY := Nat.div (Nat.mul B_LO dy) n
  let invY2 := Nat.div (Nat.mul invY invY) B_LO
  let invY3 := Nat.div (Nat.mul invY2 invY) B_LO
  let invY4 := Nat.div (Nat.mul invY2 invY2) B_LO
  let invY5 := Nat.div (Nat.mul invY4 invY) B_LO
  let invSqrtY := Nat.sqrt (Nat.div (Nat.mul (Nat.mul B_LO B_LO) dy) n)
  refHankelPQ sVal cVal invY invY2 invY3 invY4 invY5 invSqrtY

def fastHankelInv (sc : SinCosVal) (n dy : Nat) :
    Bool × SInt × SInt × SInt × SInt × SInt × SInt × SInt :=
  if !sc.ok then (false, sZero, sZero, sZero, sZero, sZero, sZero, sZero) else
  forceSInt (sSigned (!sc.sinNeg) sc.sinMag) fun sVal =>
  forceSInt (sSigned (!sc.cosNeg) sc.cosMag) fun cVal =>
  forceNat (Nat.div (Nat.mul B_LO dy) n) fun invY =>
  forceNat (Nat.div (Nat.mul invY invY) B_LO) fun invY2 =>
  forceNat (Nat.div (Nat.mul invY2 invY) B_LO) fun invY3 =>
  forceNat (Nat.div (Nat.mul invY2 invY2) B_LO) fun invY4 =>
  forceNat (Nat.div (Nat.mul invY4 invY) B_LO) fun invY5 =>
  forceNat (fastSqrt (Nat.div (Nat.mul (Nat.mul B_LO B_LO) dy) n)) fun invSqrtY =>
  fastHankelPQ sVal cVal invY invY2 invY3 invY4 invY5 invSqrtY

private theorem fastHankelInv_eq (sc : SinCosVal) (n dy : Nat) :
    fastHankelInv sc n dy = refHankelInv sc n dy := by
  unfold fastHankelInv refHankelInv
  split
  · rfl
  · simp only [forceSInt_eq, forceNat_eq, fastSqrt_eq, fastHankelPQ_eq]

private def refHankelFlatSC (sc : SinCosVal) (n dy : Nat) :
    Bool × SInt × SInt × SInt × SInt × SInt × SInt × SInt :=
  if !sc.ok then (false, sZero, sZero, sZero, sZero, sZero, sZero, sZero) else
  let sVal := sSigned (!sc.sinNeg) sc.sinMag
  let cVal := sSigned (!sc.cosNeg) sc.cosMag
  let invY := Nat.div (Nat.mul B_LO dy) n
  let invY2 := Nat.div (Nat.mul invY invY) B_LO
  let invY3 := Nat.div (Nat.mul invY2 invY) B_LO
  let invY4 := Nat.div (Nat.mul invY2 invY2) B_LO
  let invY5 := Nat.div (Nat.mul invY4 invY) B_LO
  let invSqrtY := Nat.sqrt (Nat.div (Nat.mul (Nat.mul B_LO B_LO) dy) n)
  let p1 := sAdd (sOfNat (Nat.add B_LO (Nat.div (Nat.mul 15 invY2) 128)))
                 (sNeg (sOfNat (Nat.div (Nat.mul 4725 invY4) 32768)))
  let q1 := sAdd (sOfNat (Nat.add (Nat.div (Nat.mul 3 invY) 8)
                                  (Nat.div (Nat.mul 72765 invY5) 262144)))
                 (sNeg (sOfNat (Nat.div (Nat.mul 105 invY3) 1024)))
  let p2 := sAdd (sOfNat (Nat.add B_LO (Nat.div (Nat.mul 10395 invY4) 32768)))
                 (sNeg (sOfNat (Nat.div (Nat.mul 105 invY2) 128)))
  let q2 := sAdd (sOfNat (Nat.add (Nat.div (Nat.mul 15 invY) 8)
                                  (Nat.div (Nat.mul 315 invY3) 1024)))
                 (sNeg (sOfNat (Nat.div (Nat.mul 135135 invY5) 262144)))
  let h1Inner := sAdd (sMul (sAdd (sNeg p1) q1) cVal) (sMul (sAdd p1 q1) sVal)
  let h2Inner := sAdd (sMul (sAdd (sNeg p2) (sNeg q2)) cVal) (sMul (sAdd (sNeg p2) q2) sVal)
  let h1 := sTdivNat (sMulNat h1Inner HANKEL_AMP_HI) (Nat.mul B_HI B_LO)
  let h2 := sTdivNat (sMulNat h2Inner HANKEL_AMP_HI) (Nat.mul B_HI B_LO)
  let j1 := sTdivNat (sMulNat h1 invSqrtY) B_LO
  let j2 := sTdivNat (sMulNat h2 invSqrtY) B_LO
  let om4 := sTdivNat (sMulNat h1 (Nat.mul 2 (Nat.mul invY invSqrtY))) (Nat.mul B_LO B_LO)
  let om6 := sTdivNat (sMulNat h2 (Nat.mul 8 (Nat.mul invY2 invSqrtY))) (Nat.mul B_LO B_LO)
  let om8 := sTdivNat (sMulNat (sAdd om6 (sNeg om4)) (Nat.mul 24 invY2)) B_LO
  let om10 := sTdivNat (sMulNat (sAdd om8 (sNeg om6)) (Nat.mul 48 invY2)) B_LO
  let om12 := sTdivNat (sMulNat (sAdd om10 (sNeg om8)) (Nat.mul 80 invY2)) B_LO
  (true, j1, j2, om4, om6, om8, om10, om12)

private theorem refHankelInv_eq_flat (sc : SinCosVal) (n dy : Nat) :
    refHankelInv sc n dy = refHankelFlatSC sc n dy := by
  rcases sc with ⟨_ | _, sn, sm, cn, cm⟩ <;> rfl

private theorem evalHankelLarge12D_eq_flatSC (rHi t0Num n dy : Nat) :
    evalHankelLarge12D rHi t0Num n dy =
      refHankelFlatSC (evalSinCosNat T_GRID rHi t0Num) n dy := rfl

def fastHankel12D (rHi t0Num n dy : Nat) :
    Bool × SInt × SInt × SInt × SInt × SInt × SInt × SInt :=
  fastHankelInv (evalSinCosNat T_GRID rHi t0Num) n dy

theorem fastHankel12D_eq (rHi t0Num n dy : Nat) :
    fastHankel12D rHi t0Num n dy = evalHankelLarge12D rHi t0Num n dy := by
  rw [fastHankel12D, fastHankelInv_eq, refHankelInv_eq_flat, evalHankelLarge12D_eq_flatSC]

def fastOm10Om12FromND (rHi t0Num n dy : Nat) : Bool × SInt × SInt :=
  if !(Nat.ble (Nat.mul 16 dy) n) then
    forceNat (Nat.div (Nat.mul B_SER (Nat.mul n n)) (Nat.mul 4 (Nat.mul dy dy))) fun u =>
    forceNat (Nat.div (Nat.mul u u) B_SER) fun w =>
    (true, fastSeriesUW 5 om10EvenDens om10OddDens u w, fastSeriesUW 6 om12EvenDens om12OddDens u w)
  else
    match fastHankel12D rHi t0Num n dy with
    | (ok, _, _, _, _, _, om10, om12) => (ok, om10, om12)

private def refOm10Om12FromND (rHi t0Num n dy : Nat) : Bool × SInt × SInt :=
  if !(Nat.ble (Nat.mul 16 dy) n) then
    let u := Nat.div (Nat.mul B_SER (Nat.mul n n)) (Nat.mul 4 (Nat.mul dy dy))
    let w := Nat.div (Nat.mul u u) B_SER
    let om10 := evalSeriesUW 5 om10EvenDens om10OddDens u w
    let om12 := evalSeriesUW 6 om12EvenDens om12OddDens u w
    (true, om10, om12)
  else
    let (ok, _, _, _, _, _, om10, om12) := evalHankelLarge12D rHi t0Num n dy
    (ok, om10, om12)

private theorem fastOm10Om12FromND_eq (rHi t0Num n dy : Nat) :
    fastOm10Om12FromND rHi t0Num n dy = refOm10Om12FromND rHi t0Num n dy := by
  unfold fastOm10Om12FromND refOm10Om12FromND
  split
  · simp only [forceNat_eq, fastSeriesUW_eq]
  · rw [fastHankel12D_eq]

def fastOm10Om12 (rNum rDen rHi t0Num : Nat) : Bool × SInt × SInt :=
  forceNat (Nat.mul rNum t0Num) fun n =>
  forceNat (Nat.mul T_GRID rDen) fun dy =>
  fastOm10Om12FromND rHi t0Num n dy

theorem fastOm10Om12_eq (rNum rDen rHi t0Num : Nat) :
    fastOm10Om12 rNum rDen rHi t0Num = evalOm10Om12Nat rNum rDen rHi t0Num := by
  have href : evalOm10Om12Nat rNum rDen rHi t0Num =
      refOm10Om12FromND rHi t0Num (Nat.mul rNum t0Num) (Nat.mul T_GRID rDen) := rfl
  rw [href]
  unfold fastOm10Om12
  simp only [forceNat_eq, fastOm10Om12FromND_eq]

def fastUnitSmallFromUW (t0Num u w : Nat) :
    Bool × SInt × SInt × SInt × SInt × SInt × SInt :=
  forceSInt (fastSeriesUW 1 j0EvenDens j0OddDens u w) fun j0 =>
  forceSInt (fastSeriesUW 2 om4EvenDens om4OddDens u w) fun om4 =>
  forceSInt (fastSeriesUW 3 om6EvenDens om6OddDens u w) fun om6 =>
  forceSInt (fastSeriesUW 4 om8EvenDens om8OddDens u w) fun om8 =>
  forceSInt (fastSeriesUW 5 om10EvenDens om10OddDens u w) fun om10 =>
  (true, sTdivNat (sMulNat om4 t0Num) (Nat.mul 2 T_GRID), sAdd om4 (sNeg j0), om4, om6, om8, om10)

private def refUnitSmallFromUW (t0Num u w : Nat) :
    Bool × SInt × SInt × SInt × SInt × SInt × SInt :=
  let j0 := evalSeriesUW 1 j0EvenDens j0OddDens u w
  let om4 := evalSeriesUW 2 om4EvenDens om4OddDens u w
  let om6 := evalSeriesUW 3 om6EvenDens om6OddDens u w
  let om8 := evalSeriesUW 4 om8EvenDens om8OddDens u w
  let om10 := evalSeriesUW 5 om10EvenDens om10OddDens u w
  let j1 := sTdivNat (sMulNat om4 t0Num) (Nat.mul 2 T_GRID)
  (true, j1, sAdd om4 (sNeg j0), om4, om6, om8, om10)

private theorem fastUnitSmallFromUW_eq (t0Num u w : Nat) :
    fastUnitSmallFromUW t0Num u w = refUnitSmallFromUW t0Num u w := by
  unfold fastUnitSmallFromUW refUnitSmallFromUW
  simp only [forceSInt_eq, fastSeriesUW_eq]

private def refUnit12D (t0Num : Nat) :
    Bool × SInt × SInt × SInt × SInt × SInt × SInt :=
  if !(Nat.ble (Nat.mul 16 T_GRID) t0Num) then
    let u := Nat.div (Nat.mul B_SER (Nat.mul t0Num t0Num)) (Nat.mul 4 (Nat.mul T_GRID T_GRID))
    let w := Nat.div (Nat.mul u u) B_SER
    refUnitSmallFromUW t0Num u w
  else
    let (ok, j1, j2, om4, om6, om8, om10, _) := evalHankelLarge12D B_HI t0Num t0Num T_GRID
    (ok, j1, j2, om4, om6, om8, om10)

def fastUnit12D (t0Num : Nat) :
    Bool × SInt × SInt × SInt × SInt × SInt × SInt :=
  if !(Nat.ble (Nat.mul 16 T_GRID) t0Num) then
    forceNat (Nat.div (Nat.mul B_SER (Nat.mul t0Num t0Num)) (Nat.mul 4 (Nat.mul T_GRID T_GRID))) fun u =>
    forceNat (Nat.div (Nat.mul u u) B_SER) fun w =>
    fastUnitSmallFromUW t0Num u w
  else
    match fastHankel12D B_HI t0Num t0Num T_GRID with
    | (ok, j1, j2, om4, om6, om8, om10, _) => (ok, j1, j2, om4, om6, om8, om10)

theorem fastUnit12D_eq (t0Num : Nat) :
    fastUnit12D t0Num = evalUnitBessel12D t0Num := by
  have href : evalUnitBessel12D t0Num = refUnit12D t0Num := rfl
  rw [href]
  unfold fastUnit12D refUnit12D
  split
  · simp only [forceNat_eq, fastUnitSmallFromUW_eq]
  · rw [fastHankel12D_eq]

def fastAccum (t0Num tLoNum : Nat) :
    List RationalRadius → SInt → SInt → Nat → Nat → Bool × SInt × SInt × Nat × Nat
  | [], gAcc, lAcc, constAcc, decayAcc => (true, gAcc, lAcc, constAcc, decayAcc)
  | r :: rs, gAcc, lAcc, constAcc, decayAcc =>
    match fastOm10Om12 r.rNum r.rDen r.rHi t0Num with
    | (false, _, _) => (false, sZero, sZero, 0, 0)
    | (true, om10, om12) =>
      forceSInt om10 fun om10v =>
      forceSInt om12 fun om12v =>
      forceSInt (sAdd gAcc (sMul r.alpha om12v)) fun gNext =>
      forceSInt (sAdd lAcc (sMul (sMulNat r.alpha 10) (sAdd om10v (sNeg om12v)))) fun lNext =>
      if Nat.ble (Nat.mul (Nat.mul 16 T_GRID) r.rDen) (Nat.mul r.rNum tLoNum) then
        fastAccum t0Num tLoNum rs gNext lNext constAcc (Nat.add decayAcc r.alpha.mag)
      else
        forceNat (cdivNat (Nat.mul r.alpha.mag (Nat.mul r.rNum r.rNum))
                          (Nat.mul 4 (Nat.mul r.rDen r.rDen))) fun rCurv =>
        fastAccum t0Num tLoNum rs gNext lNext (Nat.add constAcc rCurv) decayAcc

theorem fastAccum_eq (t0Num tLoNum : Nat) :
    ∀ (rs : List RationalRadius) (gAcc lAcc : SInt) (cAcc dAcc : Nat),
      fastAccum t0Num tLoNum rs gAcc lAcc cAcc dAcc =
        accumRadiiMidpoint12D t0Num tLoNum rs gAcc lAcc cAcc dAcc
  | [], _, _, _, _ => rfl
  | r :: rs, gAcc, lAcc, cAcc, dAcc => by
    unfold fastAccum accumRadiiMidpoint12D
    rw [fastOm10Om12_eq]
    rcases evalOm10Om12Nat r.rNum r.rDen r.rHi t0Num with ⟨_ | _, om10, om12⟩
    · rfl
    · dsimp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      simp only [forceSInt_eq, forceNat_eq]
      split <;> exact fastAccum_eq t0Num tLoNum rs _ _ _ _

def fastMidpointPostAccum (cert : GlobalCert12D) (t0Num hNum tLoNum om4Curv : Nat)
    (accRes : Bool × SInt × SInt × Nat × Nat) : Bool :=
  match accRes with
  | (false, _, _, _, _) => false
  | (true, gApp, lApp, constCurv, decayCurv) =>
    if gApp.neg then false else
    let mEff := Nat.add om4Curv (Nat.add constCurv (cdivNat (Nat.mul (Nat.mul T_GRID T_GRID) decayCurv) (Nat.mul tLoNum tLoNum)))
    let quadTerm := cdivNat (Nat.mul (Nat.mul (Nat.mul (Nat.mul B_LO t0Num) mEff) hNum) hNum) (Nat.mul T_GRID T_GRID)
    let rhs := Nat.add (Nat.mul t0Num cert.errG) (Nat.add (Nat.mul hNum (Nat.add lApp.mag cert.errL)) quadTerm)
    Nat.ble rhs (Nat.mul t0Num gApp.mag)

private def refMidpointPostAccum (cert : GlobalCert12D) (t0Num hNum tLoNum om4Curv : Nat)
    (accRes : Bool × SInt × SInt × Nat × Nat) : Bool :=
  let (radsOk, gApp, lApp, constCurv, decayCurv) := accRes
  if !radsOk || gApp.neg then false else
  let mEff := Nat.add om4Curv
    (Nat.add constCurv
      (cdivNat (Nat.mul (Nat.mul T_GRID T_GRID) decayCurv) (Nat.mul tLoNum tLoNum)))
  let quadTerm := cdivNat
    (Nat.mul (Nat.mul (Nat.mul (Nat.mul B_LO t0Num) mEff) hNum) hNum)
    (Nat.mul T_GRID T_GRID)
  let rhs := Nat.add (Nat.mul t0Num cert.errG)
               (Nat.add (Nat.mul hNum (Nat.add lApp.mag cert.errL)) quadTerm)
  Nat.ble rhs (Nat.mul t0Num gApp.mag)

private theorem fastMidpointPostAccum_eq (cert : GlobalCert12D) (t0Num hNum tLoNum om4Curv : Nat)
    (accRes : Bool × SInt × SInt × Nat × Nat) :
    fastMidpointPostAccum cert t0Num hNum tLoNum om4Curv accRes =
      refMidpointPostAccum cert t0Num hNum tLoNum om4Curv accRes := by
  rcases accRes with ⟨_ | _, ⟨_ | _, gMag⟩, lApp, constCurv, decayCurv⟩ <;> rfl

def fastMidpointFromUnit (cert : GlobalCert12D) (t0Num hNum tLoNum sLo : Nat)
    (uRes : Bool × SInt × SInt × SInt × SInt × SInt × SInt) : Bool :=
  match uRes with
  | (false, _, _, _, _, _, _) => false
  | (true, j1Val, j2Val, om4Val, om6Val, om8Val, om10Val) =>
    forceSInt j1Val fun j1v => forceSInt j2Val fun j2v =>
    forceSInt om4Val fun om4v => forceSInt om6Val fun om6v =>
    forceSInt om8Val fun om8v => forceSInt om10Val fun om10v =>
    let cJ2Scaled := sMulNat cert.cBesselTwo 2
    let cFourScaled := sMulNat cert.cFour 2
    let cSixScaled := sMulNat cert.cSix 2
    let cEightScaled := sMulNat cert.cEight 2
    let cTenScaled := sMulNat cert.cTen 2
    forceSInt (sAdd (sOfNat (Nat.mul cert.zZeroScaled B_LO))
                (sAdd (sMul cJ2Scaled j2v)
                  (sAdd (sMul cFourScaled om4v)
                    (sAdd (sMul cSixScaled om6v)
                      (sAdd (sMul cEightScaled om8v) (sMul cTenScaled om10v)))))) fun gInit =>
    let tj1 := sTdivNat (sMulNat j1v t0Num) T_GRID
    let lJ2 := sAdd tj1 (sNeg (sMulNat j2v 2))
    forceSInt (sAdd (sMul cJ2Scaled lJ2)
                (sAdd (sMul (sNeg (sMulNat cFourScaled 2)) j2v)
                  (sAdd (sMul (sMulNat cSixScaled 4) (sAdd om4v (sNeg om6v)))
                    (sAdd (sMul (sMulNat cEightScaled 6) (sAdd om6v (sNeg om8v)))
                          (sMul (sMulNat cTenScaled 8) (sAdd om8v (sNeg om10v))))))) fun lInit =>
    let j2Curv := if Nat.ble (Nat.mul 4 T_GRID) tLoNum then cdivNat (Nat.mul 5 cJ2Scaled.mag) (Nat.mul 8 sLo) else cdivNat cJ2Scaled.mag 2
    let om4Curv := if Nat.ble (Nat.mul 4 T_GRID) tLoNum then cdivNat (Nat.mul (Nat.mul T_GRID cFourScaled.mag) (Nat.add tLoNum (Nat.mul 3 T_GRID))) (Nat.mul sLo (Nat.mul tLoNum tLoNum)) else cdivNat cFourScaled.mag 8
    forceNat (Nat.add j2Curv (if Nat.ble (Nat.mul 16 T_GRID) tLoNum then 0 else Nat.add (cdivNat cSixScaled.mag 4) (Nat.add (cdivNat cEightScaled.mag 4) (cdivNat cTenScaled.mag 4)))) fun initConst =>
    forceNat (if Nat.ble (Nat.mul 16 T_GRID) tLoNum then Nat.add (Nat.mul 2 cSixScaled.mag) (Nat.add cEightScaled.mag cTenScaled.mag) else 0) fun initDecay =>
    fastMidpointPostAccum cert t0Num hNum tLoNum om4Curv
      (fastAccum t0Num tLoNum cert.rads gInit lInit initConst initDecay)

private def refMidpointFromUnit (cert : GlobalCert12D) (t0Num hNum tLoNum sLo : Nat)
    (uRes : Bool × SInt × SInt × SInt × SInt × SInt × SInt) : Bool :=
  let (uOk, j1Val, j2Val, om4Val, om6Val, om8Val, om10Val) := uRes
  if !uOk then false else
  let cJ2Scaled := sMulNat cert.cBesselTwo 2
  let cFourScaled := sMulNat cert.cFour 2
  let cSixScaled := sMulNat cert.cSix 2
  let cEightScaled := sMulNat cert.cEight 2
  let cTenScaled := sMulNat cert.cTen 2
  let gInit := sAdd (sOfNat (Nat.mul cert.zZeroScaled B_LO))
                 (sAdd (sMul cJ2Scaled j2Val)
                   (sAdd (sMul cFourScaled om4Val)
                     (sAdd (sMul cSixScaled om6Val)
                       (sAdd (sMul cEightScaled om8Val) (sMul cTenScaled om10Val)))))
  let tj1 := sTdivNat (sMulNat j1Val t0Num) T_GRID
  let lJ2 := sAdd tj1 (sNeg (sMulNat j2Val 2))
  let lInit := sAdd (sMul cJ2Scaled lJ2)
                 (sAdd (sMul (sNeg (sMulNat cFourScaled 2)) j2Val)
                   (sAdd (sMul (sMulNat cSixScaled 4) (sAdd om4Val (sNeg om6Val)))
                     (sAdd (sMul (sMulNat cEightScaled 6) (sAdd om6Val (sNeg om8Val)))
                           (sMul (sMulNat cTenScaled 8) (sAdd om8Val (sNeg om10Val))))))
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
              (Nat.add (cdivNat cEightScaled.mag 4) (cdivNat cTenScaled.mag 4)))
  let initDecay :=
    if Nat.ble (Nat.mul 16 T_GRID) tLoNum then
      Nat.add (Nat.mul 2 cSixScaled.mag) (Nat.add cEightScaled.mag cTenScaled.mag)
    else 0
  refMidpointPostAccum cert t0Num hNum tLoNum om4Curv
    (accumRadiiMidpoint12D t0Num tLoNum cert.rads gInit lInit initConst initDecay)

private theorem fastMidpointFromUnit_eq (cert : GlobalCert12D) (t0Num hNum tLoNum sLo : Nat)
    (uRes : Bool × SInt × SInt × SInt × SInt × SInt × SInt) :
    fastMidpointFromUnit cert t0Num hNum tLoNum sLo uRes =
      refMidpointFromUnit cert t0Num hNum tLoNum sLo uRes := by
  rcases uRes with ⟨_ | _, j1, j2, o4, o6, o8, o10⟩
  · rfl
  · unfold fastMidpointFromUnit refMidpointFromUnit
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, forceSInt_eq, forceNat_eq,
      fastAccum_eq, fastMidpointPostAccum_eq]

private def refMidpoint12D (cert : GlobalCert12D) (t0Num hNum : Nat) : Bool :=
  let tTail := Nat.mul cert.sTail cert.sTail
  if !(Nat.ble 1 hNum && Nat.ble (Nat.add T_GRID hNum) t0Num &&
       Nat.ble (Nat.add t0Num hNum) (Nat.mul tTail T_GRID)) then false
  else
    let tLoNum := Nat.sub t0Num hNum
    let sLo := Nat.sqrt (Nat.div tLoNum T_GRID)
    refMidpointFromUnit cert t0Num hNum tLoNum sLo (evalUnitBessel12D t0Num)

def fastMidpoint12D (cert : GlobalCert12D) (t0Num hNum : Nat) : Bool :=
  let tTail := Nat.mul cert.sTail cert.sTail
  if !(Nat.ble 1 hNum && Nat.ble (Nat.add T_GRID hNum) t0Num &&
       Nat.ble (Nat.add t0Num hNum) (Nat.mul tTail T_GRID)) then false
  else
    forceNat (Nat.sub t0Num hNum) fun tLoNum =>
    forceNat (fastSqrt (Nat.div tLoNum T_GRID)) fun sLo =>
    fastMidpointFromUnit cert t0Num hNum tLoNum sLo (fastUnit12D t0Num)

theorem fastMidpoint12D_eq (cert : GlobalCert12D) (t0Num hNum : Nat) :
    fastMidpoint12D cert t0Num hNum = checkMidpointAt12D cert t0Num hNum := by
  have href : checkMidpointAt12D cert t0Num hNum = refMidpoint12D cert t0Num hNum := rfl
  rw [href]
  unfold fastMidpoint12D refMidpoint12D
  dsimp only
  split
  · rfl
  · simp only [forceNat_eq, fastSqrt_eq, fastUnit12D_eq, fastMidpointFromUnit_eq]

def fastBandChain12D (cert : GlobalCert12D) : Nat → Nat → List Nat → Bool
  | cur, targetEnd, [] => Nat.beq cur targetEnd
  | cur, targetEnd, h :: hs =>
    Nat.ble T_GRID cur &&
    forceNat (Nat.add cur h) (fun mid => fastMidpoint12D cert mid h) &&
    forceNat (Nat.add cur (Nat.mul 2 h)) (fun nxt => fastBandChain12D cert nxt targetEnd hs)

theorem fastBandChain12D_eq (cert : GlobalCert12D) :
    ∀ (cur targetEnd : Nat) (hs : List Nat),
      fastBandChain12D cert cur targetEnd hs = checkBandChain12D cert cur targetEnd hs
  | cur, targetEnd, [] => rfl
  | cur, targetEnd, h :: hs => by
    simp only [fastBandChain12D, checkBandChain12D, forceNat_eq, fastMidpoint12D_eq,
      fastBandChain12D_eq cert (Nat.add cur (Nat.mul 2 h)) targetEnd hs]

theorem checkBandChain12D_of_fast {cert : GlobalCert12D} {cur targetEnd : Nat} {hs : List Nat}
    (h : fastBandChain12D cert cur targetEnd hs = true) :
    checkBandChain12D cert cur targetEnd hs = true := by
  rwa [← fastBandChain12D_eq]

theorem checkBandChain12D_append (cert : GlobalCert12D) (cur mid targetEnd : Nat)
    (hsFirst hsSecond : List Nat)
    (hFirst : checkBandChain12D cert cur mid hsFirst = true)
    (hSecond : checkBandChain12D cert mid targetEnd hsSecond = true) :
    checkBandChain12D cert cur targetEnd (hsFirst ++ hsSecond) = true := by
  induction hsFirst generalizing cur with
  | nil =>
    have hcm : cur = mid := Nat.beq_eq.mp hFirst
    subst hcm
    exact hSecond
  | cons h hs ih =>
    simp only [List.cons_append, checkBandChain12D, Bool.and_eq_true] at hFirst ⊢
    exact ⟨hFirst.1, ih (Nat.add cur (Nat.mul 2 h)) hFirst.2⟩

end TruthMines.UnitDistanceDensity12D
