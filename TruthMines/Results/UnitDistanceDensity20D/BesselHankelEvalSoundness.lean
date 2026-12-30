module

public import TruthMines.Results.UnitDistanceDensity20D.BesselHankelSoundness

/-!
# Soundness of `evalHankelLarge20D` on `[16, ∞)`

Combines the modular `M = 3` Hankel WKB step bounds at scale `B_EVAL = 2^37` from
`BesselHankelSoundness` across stage helpers matching the flat `let`-bound `evalHankelLarge20D`
evaluator without unfolding `evalSinCosNat`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.UnitDistanceDensity20D

open TruthMines.UnitDistanceDensity10D (omega6 omega8 omega10)
open TruthMines.UnitDistanceDensity12D (omega12)
open TruthMines.UnitDistanceDensity14D (omega14)
open TruthMines.UnitDistanceDensity16D (omega16)
open TruthMines.UnitDistanceDensity18D (omega18)
open TruthMines.UnitDistanceDensity18D
  (inv_powers_sound hankelPQ_sInt_sound hankelH1_sInt_sound hankelH2_sInt_sound
   hankelOut_j1_sound hankelOut_j2_sound hankelOut_om4_sound hankelOut_om6_sound
   hankelOut_om8_sound hankelOut_om10_sound hankelOut_om12_sound hankelOut_om14_sound
   hankelOut_om16_sound hankelOut_om18_sound)

open TruthMines.UnitDistanceDensity4D
open TruthMines.Core.Verification.KernelFixedPoint

noncomputable section

private def evalHankelPQ20D (invY invY2 invY3 invY4 invY5 : Nat) : SInt × SInt × SInt × SInt :=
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
  (p1, q1, p2, q2)

private def evalHankelHPair20D (p1 q1 p2 q2 sVal cVal : SInt) : SInt × SInt :=
  let h1Inner := sAdd (sMul (sAdd (sNeg p1) q1) cVal) (sMul (sAdd p1 q1) sVal)
  let h2Inner := sAdd (sMul (sAdd (sNeg p2) (sNeg q2)) cVal) (sMul (sAdd (sNeg p2) q2) sVal)
  (sTdivNat (sMulNat h1Inner HANKEL_AMP_HI) (Nat.mul B_HI B_EVAL),
   sTdivNat (sMulNat h2Inner HANKEL_AMP_HI) (Nat.mul B_HI B_EVAL))

private def evalHankelOut20D (h1 h2 : SInt) (invY invY2 invSqrtY : Nat) :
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

private def evalHankelLargeFromSinCos20D (sc : SinCosVal) (n dy : Nat) :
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
  let pq := evalHankelPQ20D invY invY2 invY3 invY4 invY5
  let h12 := evalHankelHPair20D pq.1 pq.2.1 pq.2.2.1 pq.2.2.2 sVal cVal
  evalHankelOut20D h12.1 h12.2 invY invY2 invSqrtY

private def evalHankelFlatFromSinCos20D (sc : SinCosVal) (n dy : Nat) :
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

private theorem evalHankelLarge20D_eq_flat (rHi t0Num n dy : Nat) :
    evalHankelLarge20D rHi t0Num n dy =
      evalHankelFlatFromSinCos20D (evalSinCosNat T_GRID rHi t0Num) n dy := rfl

private theorem evalHankelFlatFromSinCos20D_eq (sc : SinCosVal) (n dy : Nat) :
    evalHankelFlatFromSinCos20D sc n dy = evalHankelLargeFromSinCos20D sc n dy := by
  unfold evalHankelFlatFromSinCos20D evalHankelLargeFromSinCos20D
  by_cases hsc_ok : sc.ok = true
  · have hc : ((!sc.ok) = true) = False := eq_false (by rw [hsc_ok]; decide)
    simp (config := { zeta := false }) only [hc, ite_false]
    rfl
  · have hfalse : sc.ok = false := Bool.eq_false_iff.mpr hsc_ok
    have hc : ((!sc.ok) = true) = True := eq_true (by rw [hfalse]; rfl)
    simp (config := { zeta := false }) only [hc, ite_true]

private theorem evalHankelPQ20D_sound {invY invY2 invY3 invY4 invY5 : Nat} {y : ℝ}
    (hy16 : 16 ≤ y)
    (hiy_hi : (invY : ℝ) ≤ (B_EVAL : ℝ) / y) (hiy_lo : (B_EVAL : ℝ) / y - (invY : ℝ) ≤ 1)
    (hiy2_hi : (invY2 : ℝ) ≤ (B_EVAL : ℝ) / y ^ 2) (hiy2_lo : (B_EVAL : ℝ) / y ^ 2 - (invY2 : ℝ) ≤ 2)
    (hiy3_hi : (invY3 : ℝ) ≤ (B_EVAL : ℝ) / y ^ 3) (hiy3_lo : (B_EVAL : ℝ) / y ^ 3 - (invY3 : ℝ) ≤ 2)
    (hiy4_hi : (invY4 : ℝ) ≤ (B_EVAL : ℝ) / y ^ 4) (hiy4_lo : (B_EVAL : ℝ) / y ^ 4 - (invY4 : ℝ) ≤ 2)
    (hiy5_hi : (invY5 : ℝ) ≤ (B_EVAL : ℝ) / y ^ 5) (hiy5_lo : (B_EVAL : ℝ) / y ^ 5 - (invY5 : ℝ) ≤ 2) :
    let pq := evalHankelPQ20D invY invY2 invY3 invY4 invY5
    |pq.1.toReal - (B_EVAL : ℝ) * hankelP1 y| ≤ 2 ∧
    |pq.2.1.toReal - (B_EVAL : ℝ) * hankelQ1 y| ≤ 3 ∧
    |pq.2.2.1.toReal - (B_EVAL : ℝ) * hankelP2 y| ≤ 3 ∧
    |pq.2.2.2.toReal - (B_EVAL : ℝ) * hankelQ2 y| ≤ 5 ∧
    |hankelP1 y| ≤ 17 / 16 ∧ |hankelQ1 y| ≤ 1 / 32 ∧
    |hankelP2 y| ≤ 17 / 16 ∧ |hankelQ2 y| ≤ 1 / 8 := by
  dsimp only [evalHankelPQ20D]
  simp only [nat_add_def, nat_mul_def, nat_div_def]
  exact hankelPQ_sInt_sound hy16 hiy_hi hiy_lo hiy2_hi hiy2_lo hiy3_hi hiy3_lo
    hiy4_hi hiy4_lo hiy5_hi hiy5_lo

private theorem evalHankelHPair20D_sound {p1 q1 p2 q2 sVal cVal : SInt} {y : ℝ}
    (hp1_err : |p1.toReal - (B_EVAL : ℝ) * hankelP1 y| ≤ 2)
    (hq1_err : |q1.toReal - (B_EVAL : ℝ) * hankelQ1 y| ≤ 3)
    (hp2_err : |p2.toReal - (B_EVAL : ℝ) * hankelP2 y| ≤ 3)
    (hq2_err : |q2.toReal - (B_EVAL : ℝ) * hankelQ2 y| ≤ 5)
    (hp1_abs : |hankelP1 y| ≤ 17 / 16)
    (hq1_abs : |hankelQ1 y| ≤ 1 / 32)
    (hp2_abs : |hankelP2 y| ≤ 17 / 16)
    (hq2_abs : |hankelQ2 y| ≤ 1 / 8)
    (hsVal_abs : |sVal.toReal| ≤ (B_EVAL : ℝ))
    (hcVal_abs : |cVal.toReal| ≤ (B_EVAL : ℝ))
    (hsin_err : |sVal.toReal - (B_EVAL : ℝ) * Real.sin y| ≤ 320)
    (hcos_err : |cVal.toReal - (B_EVAL : ℝ) * Real.cos y| ≤ 320) :
    let h12 := evalHankelHPair20D p1 q1 p2 q2 sVal cVal
    (|h12.1.toReal - (B_EVAL : ℝ) * hankelH1 y| ≤ 428 ∧ |hankelH1 y| ≤ 2) ∧
    (|h12.2.toReal - (B_EVAL : ℝ) * hankelH2 y| ≤ 468 ∧ |hankelH2 y| ≤ 2) := by
  dsimp only [evalHankelHPair20D]
  simp only [nat_mul_def]
  exact ⟨hankelH1_sInt_sound hp1_err hq1_err hp1_abs hq1_abs hsVal_abs hcVal_abs hsin_err hcos_err,
         hankelH2_sInt_sound hp2_err hq2_err hp2_abs hq2_abs hsVal_abs hcVal_abs hsin_err hcos_err⟩

private theorem evalHankelOut20D_sound {h1 h2 : SInt} {invY invY2 invSqrtY : Nat} {y : ℝ}
    {ok : Bool} {j1_o j2_o om4_o om6_o om8_o om10_o om12_o om14_o om16_o om18_o om20_o : SInt}
    (hy16 : 16 ≤ y) (hsq4 : 4 ≤ Real.sqrt y)
    (hh1_err : |h1.toReal - (B_EVAL : ℝ) * hankelH1 y| ≤ 428)
    (hH1_abs : |hankelH1 y| ≤ 2)
    (hh2_err : |h2.toReal - (B_EVAL : ℝ) * hankelH2 y| ≤ 468)
    (hH2_abs : |hankelH2 y| ≤ 2)
    (hiy_hi : (invY : ℝ) ≤ (B_EVAL : ℝ) / y) (hiy_lo : (B_EVAL : ℝ) / y - (invY : ℝ) ≤ 1)
    (hiy_16 : (invY : ℝ) ≤ (B_EVAL : ℝ) / 16)
    (hiy2_hi : (invY2 : ℝ) ≤ (B_EVAL : ℝ) / y ^ 2) (hiy2_lo : (B_EVAL : ℝ) / y ^ 2 - (invY2 : ℝ) ≤ 2)
    (hiy2_256 : (invY2 : ℝ) ≤ (B_EVAL : ℝ) / 256)
    (hisq_hi : (invSqrtY : ℝ) ≤ (B_EVAL : ℝ) / Real.sqrt y)
    (hisq_lo : (B_EVAL : ℝ) / Real.sqrt y - (invSqrtY : ℝ) ≤ 1)
    (hisq_4 : (invSqrtY : ℝ) ≤ (B_EVAL : ℝ) / 4)
    (hout : evalHankelOut20D h1 h2 invY invY2 invSqrtY =
      (ok, j1_o, j2_o, om4_o, om6_o, om8_o, om10_o, om12_o, om14_o, om16_o, om18_o, om20_o)) :
    |j1_o.toReal - (B_EVAL : ℝ) * besselJ 1 y| ≤ 10500 ∧
    |j2_o.toReal - (B_EVAL : ℝ) * besselJ 2 y| ≤ 56000 ∧
    |om4_o.toReal - (B_EVAL : ℝ) * omega4 y| ≤ 680 ∧
    |om6_o.toReal - (B_EVAL : ℝ) * omega6 y| ≤ 250 ∧
    |om8_o.toReal - (B_EVAL : ℝ) * omega8 y| ≤ 100 ∧
    |om10_o.toReal - (B_EVAL : ℝ) * omega10 y| ≤ 80 ∧
    |om12_o.toReal - (B_EVAL : ℝ) * omega12 y| ≤ 70 ∧
    |om14_o.toReal - (B_EVAL : ℝ) * omega14 y| ≤ 80 ∧
    |om16_o.toReal - (B_EVAL : ℝ) * omega16 y| ≤ 100 ∧
    |om18_o.toReal - (B_EVAL : ℝ) * omega18 y| ≤ 132 ∧
    |om20_o.toReal - (B_EVAL : ℝ) * omega20 y| ≤ 250 := by
  unfold evalHankelOut20D at hout
  simp only [nat_mul_def, Prod.mk.injEq] at hout
  rcases hout with ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hj1 := hankelOut_j1_sound hy16 hsq4 hh1_err hH1_abs hisq_hi hisq_lo hisq_4
  have hj2 := hankelOut_j2_sound hy16 hsq4 hh2_err hH2_abs hisq_hi hisq_lo hisq_4
  have hom4 := hankelOut_om4_sound hy16 hsq4 hh1_err hH1_abs hiy_hi hiy_lo hiy_16
    hisq_hi hisq_lo hisq_4
  have hom6 := hankelOut_om6_sound hy16 hsq4 hh2_err hH2_abs hiy2_hi hiy2_lo hiy2_256
    hisq_hi hisq_lo hisq_4
  have hom8 := hankelOut_om8_sound hy16 hsq4 hom6 hom4 hiy2_hi hiy2_lo hiy2_256
  have hom10 := hankelOut_om10_sound hy16 hsq4 hom8 hom6 hiy2_hi hiy2_lo hiy2_256
  have hom12 := hankelOut_om12_sound hy16 hom10 hom8 hiy2_hi hiy2_lo hiy2_256
  have hom14 := hankelOut_om14_sound hy16 hom12 hom10 hiy2_hi hiy2_lo hiy2_256
  have hom16 := hankelOut_om16_sound hy16 hom14 hom12 hiy2_hi hiy2_lo hiy2_256
  have hom18 := hankelOut_om18_sound hy16 hom16 hom14 hiy2_hi hiy2_lo hiy2_256
  have hom20 := hankelOut_om20_sound hy16 hom18 hom16 hiy2_hi hiy2_lo hiy2_256
  exact ⟨hj1, hj2, hom4.trans (by norm_num), hom6.trans (by norm_num), hom8.trans (by norm_num),
         hom10.trans (by norm_num), hom12.trans (by norm_num), hom14.trans (by norm_num),
         hom16.trans (by norm_num), hom18.trans (by norm_num), hom20.trans (by norm_num)⟩

private theorem evalHankelLargeFromSinCos20D_sound (sc : SinCosVal)
    {rHi t0Num n dy : Nat} {r : ℝ} {ok : Bool}
    {j1_o j2_o om4_o om6_o om8_o om10_o om12_o om14_o om16_o om18_o om20_o : SInt}
    (hsc_def : evalSinCosNat T_GRID rHi t0Num = sc)
    (hdy : 1 ≤ dy) (h16 : 16 * dy ≤ n)
    (hr_lo : (rHi : ℝ) ≤ (B_HI : ℝ) * r) (hr_hi : (B_HI : ℝ) * r ≤ (rHi : ℝ) + 1)
    (ht0 : t0Num ≤ T_TAIL_MAX_NUM)
    (hy_eq : (n : ℝ) / (dy : ℝ) = r * ((t0Num : ℝ) / 65536))
    (h : evalHankelLargeFromSinCos20D sc n dy =
      (ok, j1_o, j2_o, om4_o, om6_o, om8_o, om10_o, om12_o, om14_o, om16_o, om18_o, om20_o))
    (hok : ok = true) :
    let y : ℝ := (n : ℝ) / (dy : ℝ)
    |j1_o.toReal - (B_EVAL : ℝ) * besselJ 1 y| ≤ 10500 ∧
    |j2_o.toReal - (B_EVAL : ℝ) * besselJ 2 y| ≤ 56000 ∧
    |om4_o.toReal - (B_EVAL : ℝ) * omega4 y| ≤ 680 ∧
    |om6_o.toReal - (B_EVAL : ℝ) * omega6 y| ≤ 250 ∧
    |om8_o.toReal - (B_EVAL : ℝ) * omega8 y| ≤ 100 ∧
    |om10_o.toReal - (B_EVAL : ℝ) * omega10 y| ≤ 80 ∧
    |om12_o.toReal - (B_EVAL : ℝ) * omega12 y| ≤ 70 ∧
    |om14_o.toReal - (B_EVAL : ℝ) * omega14 y| ≤ 80 ∧
    |om16_o.toReal - (B_EVAL : ℝ) * omega16 y| ≤ 100 ∧
    |om18_o.toReal - (B_EVAL : ℝ) * omega18 y| ≤ 132 ∧
    |om20_o.toReal - (B_EVAL : ℝ) * omega20 y| ≤ 250 := by
  dsimp only
  unfold evalHankelLargeFromSinCos20D at h
  by_cases hsc_ok : sc.ok = true
  · have hc : ((!sc.ok) = true) = False := eq_false (by rw [hsc_ok]; decide)
    simp (config := { zeta := false }) only [hc, ite_false] at h
    simp only [nat_mul_def, nat_div_def] at h
    let sLo := sSigned (!sc.sinNeg) sc.sinMag
    let cLo := sSigned (!sc.cosNeg) sc.cosMag
    let sVal := sMulNat sLo LO_TO_EVAL
    let cVal := sMulNat cLo LO_TO_EVAL
    have hgrid : 1 ≤ T_GRID := by unfold T_GRID; omega
    have ht0_trig : t0Num ≤ 26213 * T_GRID := by
      unfold T_TAIL_MAX_NUM at ht0
      unfold T_GRID
      omega
    have htrig := evalSinCosNat_sound hgrid hr_lo hr_hi ht0_trig (by rwa [hsc_def])
    dsimp only at htrig
    rw [hsc_def, show (T_GRID : ℝ) = 65536 by unfold T_GRID; norm_num, ← hy_eq] at htrig
    rcases htrig with ⟨hsinMag, hcosMag, hsin_err_lo, hcos_err_lo⟩
    have hsLo_abs : |sLo.toReal| ≤ (B_LO : ℝ) := by
      dsimp only [sLo]; rw [abs_sInt_toReal]; exact_mod_cast hsinMag
    have hcLo_abs : |cLo.toReal| ≤ (B_LO : ℝ) := by
      dsimp only [cLo]; rw [abs_sInt_toReal]; exact_mod_cast hcosMag
    have hsVal_abs : |sVal.toReal| ≤ (B_EVAL : ℝ) := by
      dsimp only [sVal]; rw [sMulNat_toReal, abs_mul]
      have h64 : |(LO_TO_EVAL : ℝ)| = 64 := by unfold LO_TO_EVAL; norm_num
      have hBE : (B_EVAL : ℝ) = (B_LO : ℝ) * 64 := by unfold B_EVAL B_LO; norm_num
      rw [h64, hBE]; linarith
    have hcVal_abs : |cVal.toReal| ≤ (B_EVAL : ℝ) := by
      dsimp only [cVal]; rw [sMulNat_toReal, abs_mul]
      have h64 : |(LO_TO_EVAL : ℝ)| = 64 := by unfold LO_TO_EVAL; norm_num
      have hBE : (B_EVAL : ℝ) = (B_LO : ℝ) * 64 := by unfold B_EVAL B_LO; norm_num
      rw [h64, hBE]; linarith
    have hsin_err : |sVal.toReal - (B_EVAL : ℝ) * Real.sin ((n : ℝ) / (dy : ℝ))| ≤ 320 := by
      dsimp only [sVal]; rw [sMulNat_toReal]
      have hrew : sLo.toReal * (LO_TO_EVAL : ℝ) - (B_EVAL : ℝ) * Real.sin ((n : ℝ) / (dy : ℝ)) =
          64 * (sLo.toReal - (B_LO : ℝ) * Real.sin ((n : ℝ) / (dy : ℝ))) := by
        unfold LO_TO_EVAL B_EVAL B_LO; push_cast; ring
      rw [hrew, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 64)]
      linarith
    have hcos_err : |cVal.toReal - (B_EVAL : ℝ) * Real.cos ((n : ℝ) / (dy : ℝ))| ≤ 320 := by
      dsimp only [cVal]; rw [sMulNat_toReal]
      have hrew : cLo.toReal * (LO_TO_EVAL : ℝ) - (B_EVAL : ℝ) * Real.cos ((n : ℝ) / (dy : ℝ)) =
          64 * (cLo.toReal - (B_LO : ℝ) * Real.cos ((n : ℝ) / (dy : ℝ))) := by
        unfold LO_TO_EVAL B_EVAL B_LO; push_cast; ring
      rw [hrew, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 64)]
      linarith
    rcases inv_powers_sound hdy h16 with
      ⟨hy16, hsq4, hiy_hi, hiy_lo, hiy_16, hiy2_hi, hiy2_lo, hiy2_256,
       hiy3_hi, hiy3_lo, hiy4_hi, hiy4_lo, hiy5_hi, hiy5_lo, hisq_hi, hisq_lo, hisq_4⟩
    rcases evalHankelPQ20D_sound hy16 hiy_hi hiy_lo hiy2_hi hiy2_lo hiy3_hi hiy3_lo
      hiy4_hi hiy4_lo hiy5_hi hiy5_lo with
      ⟨hp1_err, hq1_err, hp2_err, hq2_err, hp1_abs, hq1_abs, hp2_abs, hq2_abs⟩
    rcases evalHankelHPair20D_sound hp1_err hq1_err hp2_err hq2_err
      hp1_abs hq1_abs hp2_abs hq2_abs hsVal_abs hcVal_abs hsin_err hcos_err with
      ⟨⟨hh1_err, hH1_abs⟩, ⟨hh2_err, hH2_abs⟩⟩
    exact evalHankelOut20D_sound hy16 hsq4 hh1_err hH1_abs hh2_err hH2_abs
      hiy_hi hiy_lo hiy_16 hiy2_hi hiy2_lo hiy2_256 hisq_hi hisq_lo hisq_4 h
  · have hfalse : sc.ok = false := Bool.eq_false_iff.mpr hsc_ok
    have hc : ((!sc.ok) = true) = True := eq_true (by rw [hfalse]; rfl)
    simp (config := { zeta := false }) only [hc, ite_true, Prod.mk.injEq] at h
    exact False.elim (Bool.false_ne_true (h.1.trans hok))

theorem evalHankelLarge20D_sound {rHi t0Num n dy : Nat} {r : ℝ}
    {ok : Bool} {j1_o j2_o om4_o om6_o om8_o om10_o om12_o om14_o om16_o om18_o om20_o : SInt}
    (hdy : 1 ≤ dy) (h16 : 16 * dy ≤ n)
    (hr_lo : (rHi : ℝ) ≤ (B_HI : ℝ) * r) (hr_hi : (B_HI : ℝ) * r ≤ (rHi : ℝ) + 1)
    (ht0 : t0Num ≤ T_TAIL_MAX_NUM)
    (hy_eq : (n : ℝ) / (dy : ℝ) = r * ((t0Num : ℝ) / 65536))
    (h : evalHankelLarge20D rHi t0Num n dy =
      (ok, j1_o, j2_o, om4_o, om6_o, om8_o, om10_o, om12_o, om14_o, om16_o, om18_o, om20_o))
    (hok : ok = true) :
    let y : ℝ := (n : ℝ) / (dy : ℝ)
    |j1_o.toReal - (B_EVAL : ℝ) * besselJ 1 y| ≤ 10500 ∧
    |j2_o.toReal - (B_EVAL : ℝ) * besselJ 2 y| ≤ 56000 ∧
    |om4_o.toReal - (B_EVAL : ℝ) * omega4 y| ≤ 680 ∧
    |om6_o.toReal - (B_EVAL : ℝ) * omega6 y| ≤ 250 ∧
    |om8_o.toReal - (B_EVAL : ℝ) * omega8 y| ≤ 100 ∧
    |om10_o.toReal - (B_EVAL : ℝ) * omega10 y| ≤ 80 ∧
    |om12_o.toReal - (B_EVAL : ℝ) * omega12 y| ≤ 70 ∧
    |om14_o.toReal - (B_EVAL : ℝ) * omega14 y| ≤ 80 ∧
    |om16_o.toReal - (B_EVAL : ℝ) * omega16 y| ≤ 100 ∧
    |om18_o.toReal - (B_EVAL : ℝ) * omega18 y| ≤ 132 ∧
    |om20_o.toReal - (B_EVAL : ℝ) * omega20 y| ≤ 250 := by
  rw [evalHankelLarge20D_eq_flat, evalHankelFlatFromSinCos20D_eq] at h
  exact evalHankelLargeFromSinCos20D_sound (evalSinCosNat T_GRID rHi t0Num) rfl hdy h16 hr_lo hr_hi ht0
    hy_eq h hok

end

end TruthMines.UnitDistanceDensity20D
