import TruthMines.UnitDistanceDensity16D.BesselHankelSoundness

/-!
# Soundness of `evalHankelLarge16D` on `[16, ∞)`

Combines the modular `M = 3` Hankel WKB step bounds from `BesselHankelSoundness` across stage
helpers matching the flat `let`-bound `evalHankelLarge16D` evaluator without unfolding
`evalSinCosNat`.
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity16D

open TruthMines.UnitDistanceDensity4D
open TruthMines.KernelFixedPoint

noncomputable section

private def evalHankelPQ16D (invY invY2 invY3 invY4 invY5 : Nat) : SInt × SInt × SInt × SInt :=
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
  (p1, q1, p2, q2)

private def evalHankelHPair16D (p1 q1 p2 q2 sVal cVal : SInt) : SInt × SInt :=
  let h1Inner := sAdd (sMul (sAdd (sNeg p1) q1) cVal) (sMul (sAdd p1 q1) sVal)
  let h2Inner := sAdd (sMul (sAdd (sNeg p2) (sNeg q2)) cVal) (sMul (sAdd (sNeg p2) q2) sVal)
  (sTdivNat (sMulNat h1Inner HANKEL_AMP_HI) (Nat.mul B_HI B_LO),
   sTdivNat (sMulNat h2Inner HANKEL_AMP_HI) (Nat.mul B_HI B_LO))

private def evalHankelOut16D (h1 h2 : SInt) (invY invY2 invSqrtY : Nat) :
    Bool × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt :=
  let j1 := sTdivNat (sMulNat h1 invSqrtY) B_LO
  let j2 := sTdivNat (sMulNat h2 invSqrtY) B_LO
  let om4 := sTdivNat (sMulNat h1 (Nat.mul 2 (Nat.mul invY invSqrtY))) (Nat.mul B_LO B_LO)
  let om6 := sTdivNat (sMulNat h2 (Nat.mul 8 (Nat.mul invY2 invSqrtY))) (Nat.mul B_LO B_LO)
  let om8 := sTdivNat (sMulNat (sAdd om6 (sNeg om4)) (Nat.mul 24 invY2)) B_LO
  let om10 := sTdivNat (sMulNat (sAdd om8 (sNeg om6)) (Nat.mul 48 invY2)) B_LO
  let om12 := sTdivNat (sMulNat (sAdd om10 (sNeg om8)) (Nat.mul 80 invY2)) B_LO
  let om14 := sTdivNat (sMulNat (sAdd om12 (sNeg om10)) (Nat.mul 120 invY2)) B_LO
  let om16 := sTdivNat (sMulNat (sAdd om14 (sNeg om12)) (Nat.mul 168 invY2)) B_LO
  (true, j1, j2, om4, om6, om8, om10, om12, om14, om16)

private def evalHankelLargeFromSinCos16D (sc : SinCosVal) (n dy : Nat) :
    Bool × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt :=
  if !sc.ok then (false, sZero, sZero, sZero, sZero, sZero, sZero, sZero, sZero, sZero) else
  let sVal := sSigned (!sc.sinNeg) sc.sinMag
  let cVal := sSigned (!sc.cosNeg) sc.cosMag
  let invY := Nat.div (Nat.mul B_LO dy) n
  let invY2 := Nat.div (Nat.mul invY invY) B_LO
  let invY3 := Nat.div (Nat.mul invY2 invY) B_LO
  let invY4 := Nat.div (Nat.mul invY2 invY2) B_LO
  let invY5 := Nat.div (Nat.mul invY4 invY) B_LO
  let invSqrtY := Nat.sqrt (Nat.div (Nat.mul (Nat.mul B_LO B_LO) dy) n)
  let pq := evalHankelPQ16D invY invY2 invY3 invY4 invY5
  let h12 := evalHankelHPair16D pq.1 pq.2.1 pq.2.2.1 pq.2.2.2 sVal cVal
  evalHankelOut16D h12.1 h12.2 invY invY2 invSqrtY

private def evalHankelFlatFromSinCos16D (sc : SinCosVal) (n dy : Nat) :
    Bool × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt × SInt :=
  if !sc.ok then (false, sZero, sZero, sZero, sZero, sZero, sZero, sZero, sZero, sZero) else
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
  let om14 := sTdivNat (sMulNat (sAdd om12 (sNeg om10)) (Nat.mul 120 invY2)) B_LO
  let om16 := sTdivNat (sMulNat (sAdd om14 (sNeg om12)) (Nat.mul 168 invY2)) B_LO
  (true, j1, j2, om4, om6, om8, om10, om12, om14, om16)

private theorem evalHankelLarge16D_eq_flat (rHi t0Num n dy : Nat) :
    evalHankelLarge16D rHi t0Num n dy =
      evalHankelFlatFromSinCos16D (evalSinCosNat T_GRID rHi t0Num) n dy := rfl

private theorem evalHankelFlatFromSinCos16D_eq (sc : SinCosVal) (n dy : Nat) :
    evalHankelFlatFromSinCos16D sc n dy = evalHankelLargeFromSinCos16D sc n dy := by
  unfold evalHankelFlatFromSinCos16D evalHankelLargeFromSinCos16D
  by_cases hsc_ok : sc.ok = true
  · have hc : ((!sc.ok) = true) = False := eq_false (by rw [hsc_ok]; decide)
    simp (config := { zeta := false }) only [hc, ite_false]
    rfl
  · have hfalse : sc.ok = false := Bool.eq_false_iff.mpr hsc_ok
    have hc : ((!sc.ok) = true) = True := eq_true (by rw [hfalse]; rfl)
    simp (config := { zeta := false }) only [hc, ite_true]

private theorem evalHankelPQ16D_sound {invY invY2 invY3 invY4 invY5 : Nat} {y : ℝ}
    (hy16 : 16 ≤ y)
    (hiy_hi : (invY : ℝ) ≤ (B_LO : ℝ) / y) (hiy_lo : (B_LO : ℝ) / y - (invY : ℝ) ≤ 1)
    (hiy2_hi : (invY2 : ℝ) ≤ (B_LO : ℝ) / y ^ 2) (hiy2_lo : (B_LO : ℝ) / y ^ 2 - (invY2 : ℝ) ≤ 2)
    (hiy3_hi : (invY3 : ℝ) ≤ (B_LO : ℝ) / y ^ 3) (hiy3_lo : (B_LO : ℝ) / y ^ 3 - (invY3 : ℝ) ≤ 2)
    (hiy4_hi : (invY4 : ℝ) ≤ (B_LO : ℝ) / y ^ 4) (hiy4_lo : (B_LO : ℝ) / y ^ 4 - (invY4 : ℝ) ≤ 2)
    (hiy5_hi : (invY5 : ℝ) ≤ (B_LO : ℝ) / y ^ 5) (hiy5_lo : (B_LO : ℝ) / y ^ 5 - (invY5 : ℝ) ≤ 2) :
    let pq := evalHankelPQ16D invY invY2 invY3 invY4 invY5
    |pq.1.toReal - (B_LO : ℝ) * hankelP1 y| ≤ 2 ∧
    |pq.2.1.toReal - (B_LO : ℝ) * hankelQ1 y| ≤ 3 ∧
    |pq.2.2.1.toReal - (B_LO : ℝ) * hankelP2 y| ≤ 3 ∧
    |pq.2.2.2.toReal - (B_LO : ℝ) * hankelQ2 y| ≤ 5 ∧
    |hankelP1 y| ≤ 17 / 16 ∧ |hankelQ1 y| ≤ 1 / 32 ∧
    |hankelP2 y| ≤ 17 / 16 ∧ |hankelQ2 y| ≤ 1 / 8 := by
  dsimp only [evalHankelPQ16D]
  simp only [nat_add_def, nat_mul_def, nat_div_def]
  exact hankelPQ_sInt_sound hy16 hiy_hi hiy_lo hiy2_hi hiy2_lo hiy3_hi hiy3_lo
    hiy4_hi hiy4_lo hiy5_hi hiy5_lo

private theorem evalHankelHPair16D_sound {p1 q1 p2 q2 sVal cVal : SInt} {y : ℝ}
    (hp1_err : |p1.toReal - (B_LO : ℝ) * hankelP1 y| ≤ 2)
    (hq1_err : |q1.toReal - (B_LO : ℝ) * hankelQ1 y| ≤ 3)
    (hp2_err : |p2.toReal - (B_LO : ℝ) * hankelP2 y| ≤ 3)
    (hq2_err : |q2.toReal - (B_LO : ℝ) * hankelQ2 y| ≤ 5)
    (hp1_abs : |hankelP1 y| ≤ 17 / 16)
    (hq1_abs : |hankelQ1 y| ≤ 1 / 32)
    (hp2_abs : |hankelP2 y| ≤ 17 / 16)
    (hq2_abs : |hankelQ2 y| ≤ 1 / 8)
    (hsVal_abs : |sVal.toReal| ≤ (B_LO : ℝ))
    (hcVal_abs : |cVal.toReal| ≤ (B_LO : ℝ))
    (hsin_err : |sVal.toReal - (B_LO : ℝ) * Real.sin y| ≤ 5)
    (hcos_err : |cVal.toReal - (B_LO : ℝ) * Real.cos y| ≤ 5) :
    let h12 := evalHankelHPair16D p1 q1 p2 q2 sVal cVal
    (|h12.1.toReal - (B_LO : ℝ) * hankelH1 y| ≤ 15 ∧ |hankelH1 y| ≤ 2) ∧
    (|h12.2.toReal - (B_LO : ℝ) * hankelH2 y| ≤ 18 ∧ |hankelH2 y| ≤ 2) := by
  dsimp only [evalHankelHPair16D]
  simp only [nat_mul_def]
  exact ⟨hankelH1_sInt_sound hp1_err hq1_err hp1_abs hq1_abs hsVal_abs hcVal_abs hsin_err hcos_err,
         hankelH2_sInt_sound hp2_err hq2_err hp2_abs hq2_abs hsVal_abs hcVal_abs hsin_err hcos_err⟩

private theorem evalHankelOut16D_sound {h1 h2 : SInt} {invY invY2 invSqrtY : Nat} {y : ℝ}
    {ok : Bool} {j1_o j2_o om4_o om6_o om8_o om10_o om12_o om14_o om16_o : SInt}
    (hy16 : 16 ≤ y) (hsq4 : 4 ≤ Real.sqrt y)
    (hh1_err : |h1.toReal - (B_LO : ℝ) * hankelH1 y| ≤ 15)
    (hH1_abs : |hankelH1 y| ≤ 2)
    (hh2_err : |h2.toReal - (B_LO : ℝ) * hankelH2 y| ≤ 18)
    (hH2_abs : |hankelH2 y| ≤ 2)
    (hiy_hi : (invY : ℝ) ≤ (B_LO : ℝ) / y) (hiy_lo : (B_LO : ℝ) / y - (invY : ℝ) ≤ 1)
    (hiy_16 : (invY : ℝ) ≤ (B_LO : ℝ) / 16)
    (hiy2_hi : (invY2 : ℝ) ≤ (B_LO : ℝ) / y ^ 2) (hiy2_lo : (B_LO : ℝ) / y ^ 2 - (invY2 : ℝ) ≤ 2)
    (hiy2_256 : (invY2 : ℝ) ≤ (B_LO : ℝ) / 256)
    (hisq_hi : (invSqrtY : ℝ) ≤ (B_LO : ℝ) / Real.sqrt y)
    (hisq_lo : (B_LO : ℝ) / Real.sqrt y - (invSqrtY : ℝ) ≤ 1)
    (hisq_4 : (invSqrtY : ℝ) ≤ (B_LO : ℝ) / 4)
    (hout : evalHankelOut16D h1 h2 invY invY2 invSqrtY =
      (ok, j1_o, j2_o, om4_o, om6_o, om8_o, om10_o, om12_o, om14_o, om16_o)) :
    |j1_o.toReal - (B_LO : ℝ) * besselJ 1 y| ≤ 100 ∧
    |j2_o.toReal - (B_LO : ℝ) * besselJ 2 y| ≤ 200 ∧
    |om4_o.toReal - (B_LO : ℝ) * omega4 y| ≤ 60 ∧
    |om6_o.toReal - (B_LO : ℝ) * omega6 y| ≤ 22 ∧
    |om8_o.toReal - (B_LO : ℝ) * omega8 y| ≤ 10 ∧
    |om10_o.toReal - (B_LO : ℝ) * omega10 y| ≤ 10 ∧
    |om12_o.toReal - (B_LO : ℝ) * omega12 y| ≤ 10 ∧
    |om14_o.toReal - (B_LO : ℝ) * omega14 y| ≤ 14 ∧
    |om16_o.toReal - (B_LO : ℝ) * omega16 y| ≤ 20 := by
  unfold evalHankelOut16D at hout
  simp only [nat_mul_def, Prod.mk.injEq] at hout
  rcases hout with ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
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
  exact ⟨hj1, hj2, hom4.trans (by norm_num), hom6, hom8, hom10, hom12, hom14, hom16⟩

private theorem evalHankelLargeFromSinCos16D_sound (sc : SinCosVal)
    {rHi t0Num n dy : Nat} {r : ℝ} {ok : Bool}
    {j1_o j2_o om4_o om6_o om8_o om10_o om12_o om14_o om16_o : SInt}
    (hsc_def : evalSinCosNat T_GRID rHi t0Num = sc)
    (hdy : 1 ≤ dy) (h16 : 16 * dy ≤ n)
    (hr_lo : (rHi : ℝ) ≤ (B_HI : ℝ) * r) (hr_hi : (B_HI : ℝ) * r ≤ (rHi : ℝ) + 1)
    (ht0 : t0Num ≤ T_TAIL_MAX_NUM)
    (hy_eq : (n : ℝ) / (dy : ℝ) = r * ((t0Num : ℝ) / 16384))
    (h : evalHankelLargeFromSinCos16D sc n dy =
      (ok, j1_o, j2_o, om4_o, om6_o, om8_o, om10_o, om12_o, om14_o, om16_o))
    (hok : ok = true) :
    let y : ℝ := (n : ℝ) / (dy : ℝ)
    |j1_o.toReal - (B_LO : ℝ) * besselJ 1 y| ≤ 100 ∧
    |j2_o.toReal - (B_LO : ℝ) * besselJ 2 y| ≤ 200 ∧
    |om4_o.toReal - (B_LO : ℝ) * omega4 y| ≤ 60 ∧
    |om6_o.toReal - (B_LO : ℝ) * omega6 y| ≤ 22 ∧
    |om8_o.toReal - (B_LO : ℝ) * omega8 y| ≤ 10 ∧
    |om10_o.toReal - (B_LO : ℝ) * omega10 y| ≤ 10 ∧
    |om12_o.toReal - (B_LO : ℝ) * omega12 y| ≤ 10 ∧
    |om14_o.toReal - (B_LO : ℝ) * omega14 y| ≤ 14 ∧
    |om16_o.toReal - (B_LO : ℝ) * omega16 y| ≤ 20 := by
  dsimp only
  unfold evalHankelLargeFromSinCos16D at h
  by_cases hsc_ok : sc.ok = true
  · have hc : ((!sc.ok) = true) = False := eq_false (by rw [hsc_ok]; decide)
    simp (config := { zeta := false }) only [hc, ite_false] at h
    simp only [nat_mul_def, nat_div_def] at h
    let sVal := sSigned (!sc.sinNeg) sc.sinMag
    let cVal := sSigned (!sc.cosNeg) sc.cosMag
    have hgrid : 1 ≤ T_GRID := by unfold T_GRID; omega
    have ht0_trig : t0Num ≤ 26213 * T_GRID := by
      unfold T_TAIL_MAX_NUM at ht0
      unfold T_GRID
      omega
    have htrig := evalSinCosNat_sound hgrid hr_lo hr_hi ht0_trig (by rwa [hsc_def])
    dsimp only at htrig
    rw [hsc_def, show (T_GRID : ℝ) = 16384 by unfold T_GRID; norm_num, ← hy_eq] at htrig
    rcases htrig with ⟨hsinMag, hcosMag, hsin_err, hcos_err⟩
    have hsVal_abs : |sVal.toReal| ≤ (B_LO : ℝ) := by
      dsimp only [sVal]; rw [abs_sInt_toReal]; exact_mod_cast hsinMag
    have hcVal_abs : |cVal.toReal| ≤ (B_LO : ℝ) := by
      dsimp only [cVal]; rw [abs_sInt_toReal]; exact_mod_cast hcosMag
    rcases inv_powers_sound hdy h16 with
      ⟨hy16, hsq4, hiy_hi, hiy_lo, hiy_16, hiy2_hi, hiy2_lo, hiy2_256,
       hiy3_hi, hiy3_lo, hiy4_hi, hiy4_lo, hiy5_hi, hiy5_lo, hisq_hi, hisq_lo, hisq_4⟩
    rcases evalHankelPQ16D_sound hy16 hiy_hi hiy_lo hiy2_hi hiy2_lo hiy3_hi hiy3_lo
      hiy4_hi hiy4_lo hiy5_hi hiy5_lo with
      ⟨hp1_err, hq1_err, hp2_err, hq2_err, hp1_abs, hq1_abs, hp2_abs, hq2_abs⟩
    rcases evalHankelHPair16D_sound hp1_err hq1_err hp2_err hq2_err
      hp1_abs hq1_abs hp2_abs hq2_abs hsVal_abs hcVal_abs hsin_err hcos_err with
      ⟨⟨hh1_err, hH1_abs⟩, ⟨hh2_err, hH2_abs⟩⟩
    exact evalHankelOut16D_sound hy16 hsq4 hh1_err hH1_abs hh2_err hH2_abs
      hiy_hi hiy_lo hiy_16 hiy2_hi hiy2_lo hiy2_256 hisq_hi hisq_lo hisq_4 h
  · have hfalse : sc.ok = false := Bool.eq_false_iff.mpr hsc_ok
    have hc : ((!sc.ok) = true) = True := eq_true (by rw [hfalse]; rfl)
    simp (config := { zeta := false }) only [hc, ite_true, Prod.mk.injEq] at h
    exact False.elim (Bool.false_ne_true (h.1.trans hok))

theorem evalHankelLarge16D_sound {rHi t0Num n dy : Nat} {r : ℝ}
    {ok : Bool} {j1_o j2_o om4_o om6_o om8_o om10_o om12_o om14_o om16_o : SInt}
    (hdy : 1 ≤ dy) (h16 : 16 * dy ≤ n)
    (hr_lo : (rHi : ℝ) ≤ (B_HI : ℝ) * r) (hr_hi : (B_HI : ℝ) * r ≤ (rHi : ℝ) + 1)
    (ht0 : t0Num ≤ T_TAIL_MAX_NUM)
    (hy_eq : (n : ℝ) / (dy : ℝ) = r * ((t0Num : ℝ) / 16384))
    (h : evalHankelLarge16D rHi t0Num n dy =
      (ok, j1_o, j2_o, om4_o, om6_o, om8_o, om10_o, om12_o, om14_o, om16_o))
    (hok : ok = true) :
    let y : ℝ := (n : ℝ) / (dy : ℝ)
    |j1_o.toReal - (B_LO : ℝ) * besselJ 1 y| ≤ 100 ∧
    |j2_o.toReal - (B_LO : ℝ) * besselJ 2 y| ≤ 200 ∧
    |om4_o.toReal - (B_LO : ℝ) * omega4 y| ≤ 60 ∧
    |om6_o.toReal - (B_LO : ℝ) * omega6 y| ≤ 22 ∧
    |om8_o.toReal - (B_LO : ℝ) * omega8 y| ≤ 10 ∧
    |om10_o.toReal - (B_LO : ℝ) * omega10 y| ≤ 10 ∧
    |om12_o.toReal - (B_LO : ℝ) * omega12 y| ≤ 10 ∧
    |om14_o.toReal - (B_LO : ℝ) * omega14 y| ≤ 14 ∧
    |om16_o.toReal - (B_LO : ℝ) * omega16 y| ≤ 20 := by
  rw [evalHankelLarge16D_eq_flat, evalHankelFlatFromSinCos16D_eq] at h
  exact evalHankelLargeFromSinCos16D_sound (evalSinCosNat T_GRID rHi t0Num) rfl hdy h16 hr_lo hr_hi ht0
    hy_eq h hok

end

end TruthMines.UnitDistanceDensity16D
