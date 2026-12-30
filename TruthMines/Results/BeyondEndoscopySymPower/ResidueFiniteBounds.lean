/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.BeyondEndoscopySymPower.ArchimedeanResidue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.RiemannZetaVerticalBounds

/-! # Explicit finite-interval estimates for the symmetric-square residue

All approximations below use rational Taylor polynomials together with
the proven Euler–Maclaurin remainder. The final finite interval
inequalities are checked by the Lean kernel; they bound the whole compact
interval, and are combined with the analytic estimates near zero and at
infinity.
-/

@[expose] public section
set_option autoImplicit false

namespace TruthMines.Results.BeyondEndoscopySymPower
open TruthMines.Core.NumberTheory.Analytic (norm_trapezoid_tail_le riemannZeta_eq_trapezoid_cutoff
  trapezoidTerm)

open Complex Filter MeasureTheory Set
open scoped BigOperators Topology ComplexConjugate
noncomputable section

private def qLog (n : ℕ) : ℚ :=
  match n with
  | 1 => 0
  | 2 => 693147/1000000
  | 3 => 1098612/1000000
  | 4 => 1386294/1000000
  | 5 => 1609438/1000000
  | 6 => 1791759/1000000
  | 7 => 1945910/1000000
  | 8 => 2079442/1000000
  | 9 => 2197225/1000000
  | 10 => 2302585/1000000
  | 11 => 2397895/1000000
  | 12 => 2484907/1000000
  | _ => 0

private def realExpPoly (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range 24, x^j/(j.factorial : ℝ)

private theorem realExpPoly_error {x : ℝ} (hx : |x| ≤ 4) :
    |Real.exp x - realExpPoly x| ≤ 2*|x|^24/((24:ℕ).factorial : ℝ) := by
  have h := Complex.exp_bound' (x := (x : ℂ)) (n := 24)
    (by rw [Complex.norm_real]; norm_num; linarith)
  have he : (∑ j ∈ Finset.range 24, (x : ℂ)^j/(j.factorial : ℂ)) =
      ((realExpPoly x : ℝ) : ℂ) := by
    unfold realExpPoly
    push_cast
    rfl
  rw [he, ← Complex.ofReal_exp, ← Complex.ofReal_sub, Complex.norm_real,
    Complex.norm_real] at h
  convert h using 1 <;> simp [Real.norm_eq_abs] <;> ring

private theorem qLog_error {n : ℕ} (hn : 1 ≤ n) (hn' : n ≤ 12) :
    |Real.log (n : ℝ) - (qLog n : ℝ)| ≤ 1/1000000 := by
  have h₁ : |(qLog n : ℝ) - 1/1000000| ≤ 4 := by
    interval_cases n <;> norm_num [qLog]
  have h₂ : |(qLog n : ℝ) + 1/1000000| ≤ 4 := by
    interval_cases n <;> norm_num [qLog]
  have e₁ := realExpPoly_error h₁
  have e₂ := realExpPoly_error h₂
  have hlo : Real.exp ((qLog n : ℝ)-1/1000000) ≤ (n : ℝ) := by
    have h := (abs_le.mp e₁).2
    suffices realExpPoly ((qLog n : ℝ)-1/1000000) +
        2*|(qLog n : ℝ)-1/1000000|^24/((24:ℕ).factorial:ℝ) ≤ (n : ℝ) by linarith
    interval_cases n <;> norm_num [qLog,realExpPoly,Finset.sum_range_succ]
  have hhi : (n : ℝ) ≤ Real.exp ((qLog n : ℝ)+1/1000000) := by
    have h := (abs_le.mp e₂).1
    suffices (n : ℝ) ≤ realExpPoly ((qLog n : ℝ)+1/1000000) -
        2*|(qLog n : ℝ)+1/1000000|^24/((24:ℕ).factorial:ℝ) by linarith
    interval_cases n <;> norm_num [qLog,realExpPoly,Finset.sum_range_succ]
  have hp : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hloglo := (Real.le_log_iff_exp_le hp).mpr hlo
  have hloghi := (Real.log_le_iff_le_exp hp).mpr hhi
  exact abs_le.mpr ⟨by linarith,by linarith⟩

private def qPi : ℚ := 314159265/100000000

private theorem qPi_error : |Real.pi-(qPi:ℝ)| ≤ 1/100000000 := by
  apply abs_le.mpr
  norm_num [qPi]
  constructor <;> linarith [Real.pi_gt_d20,Real.pi_lt_d20]

private def phaseIndex (y : ℚ) (n : ℕ) : ℤ :=
  ⌊((-y*qLog n)+qPi)/(2*qPi)⌋

private def phaseQ (y : ℚ) (n : ℕ) : ℚ :=
  -y*qLog n - (phaseIndex y n : ℚ)*(2*qPi)

private theorem phaseIndex_le {y : ℚ} (hy : 0≤y) (hy' : y≤32)
    {n : ℕ} (hn : 1≤n) (hn' : n≤12) :
    |phaseIndex y n| ≤ 20 := by
  have h₀ : 0 ≤ qLog n := by interval_cases n <;> norm_num [qLog]
  have h₁ : qLog n ≤ 5/2 := by interval_cases n <;> norm_num [qLog]
  have hlo := Int.floor_le ((-y*qLog n+qPi)/(2*qPi))
  have hhi := Int.lt_floor_add_one ((-y*qLog n+qPi)/(2*qPi))
  unfold phaseIndex
  apply abs_le.mpr
  constructor
  · have hprod := mul_le_mul hy' h₁ h₀ (by norm_num : (0:ℚ)≤32)
    have hlow : (-20:ℚ) ≤ (((⌊(-y*qLog n+qPi)/(2*qPi)⌋:ℤ):ℚ)) := by
      have h := (lt_div_iff₀ (by norm_num [qPi] : (0:ℚ)<2*qPi)).mpr
        (show (-19:ℚ)*(2*qPi) < -y*qLog n+qPi by norm_num [qPi]; linarith)
      linarith
    exact_mod_cast hlow
  · have hhigh : (((⌊(-y*qLog n+qPi)/(2*qPi)⌋:ℤ):ℚ)) ≤ 20 := by
      have h := (div_le_iff₀ (by norm_num [qPi] : (0:ℚ)<2*qPi)).mpr
        (show -y*qLog n+qPi≤(20:ℚ)*(2*qPi) by norm_num [qPi]; nlinarith)
      exact hlo.trans h
    exact_mod_cast hhigh

private theorem phaseQ_abs_le (y : ℚ) (n : ℕ) : |phaseQ y n| ≤ 4 := by
  have hlo := Int.floor_le ((-y*qLog n+qPi)/(2*qPi))
  have hhi := Int.lt_floor_add_one ((-y*qLog n+qPi)/(2*qPi))
  apply abs_le.mpr
  unfold phaseQ phaseIndex
  have h₀ := (le_div_iff₀ (by norm_num [qPi] : (0:ℚ)<2*qPi)).mp hlo
  have h₁ := (div_lt_iff₀ (by norm_num [qPi] : (0:ℚ)<2*qPi)).mp hhi
  norm_num [qPi] at *
  constructor <;> linarith

private abbrev QPlane := ℚ × ℚ
private def qval (z : QPlane) : ℂ := ((z.1 : ℚ) : ℂ) + I*((z.2:ℚ):ℂ)
private def qscale (a : ℚ) (z : QPlane) : QPlane := (a*z.1,a*z.2)
private def qmul (z w : QPlane) : QPlane :=
  (z.1*w.1-z.2*w.2,z.1*w.2+z.2*w.1)
private def qNormSq (z : QPlane) : ℚ := z.1^2+z.2^2

private lemma qval_add (z w : QPlane) : qval (z+w) = qval z+qval w := by
  cases z; cases w; simp [qval]; push_cast; ring

private lemma qval_scale (a : ℚ) (z : QPlane) : qval (qscale a z) = (a:ℂ)*qval z := by
  simp [qval,qscale]; push_cast; ring

private lemma qval_mul (z w : QPlane) : qval (qmul z w) = qval z*qval w := by
  simp [qval,qmul]; push_cast; linear_combination -(z.2:ℂ)*(w.2:ℂ)*I_sq

private lemma qval_sum {ι : Type*} (S : Finset ι) (f : ι→QPlane) :
    qval (∑ i∈S, f i) = ∑ i∈S, qval (f i) := by
  induction S using Finset.cons_induction with
  | empty => simp [qval]
  | cons i S hi ih => rw [Finset.sum_cons,Finset.sum_cons,qval_add,ih]

private lemma qval_normSq (z : QPlane) : ‖qval z‖^2 = (qNormSq z : ℝ) := by
  rw [← Complex.normSq_eq_norm_sq]
  simp [qNormSq,qval,Complex.normSq_apply,pow_two]

private def qCos (x : ℚ) : ℚ :=
  ∑ j∈Finset.range 12, (-1:ℚ)^j*x^(2*j)/((2*j).factorial : ℚ)

private def qSin (x : ℚ) : ℚ :=
  ∑ j∈Finset.range 12, (-1:ℚ)^j*x^(2*j+1)/((2*j+1).factorial : ℚ)

private def qExpPhase (y : ℚ) (n : ℕ) : QPlane :=
  (qCos (phaseQ y n),qSin (phaseQ y n))

private theorem qval_cos_sin_poly (x : ℚ) :
    qval (qCos x,qSin x) = ∑ j∈Finset.range 24, (I*(x:ℂ))^j/(j.factorial : ℂ) := by
  unfold qval qCos qSin
  push_cast
  have h (n : ℕ) :
      (∑ j∈Finset.range n, (-1:ℂ)^j*(x:ℂ)^(2*j)/((2*j).factorial:ℂ)) +
      I*(∑ j∈Finset.range n, (-1:ℂ)^j*(x:ℂ)^(2*j+1)/((2*j+1).factorial:ℂ)) =
        ∑ j∈Finset.range (2*n), (I*(x:ℂ))^j/(j.factorial:ℂ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,Finset.sum_range_succ,show 2*(n+1)=2*n+1+1 by omega,
        Finset.sum_range_succ,Finset.sum_range_succ]
      rw [show (I*(x:ℂ))^(2*n) = (-1:ℂ)^n*(x:ℂ)^(2*n) by rw [mul_pow,pow_mul I 2 n,I_sq],
        show (I*(x:ℂ))^(2*n+1) = I*((-1:ℂ)^n*(x:ℂ)^(2*n+1)) by
          rw [pow_succ,mul_pow,pow_mul I 2 n,I_sq,pow_succ (x:ℂ)]; ring]
      linear_combination ih
  simpa using h 12

private theorem exp_I_lipschitz (x y : ℝ) :
    ‖Complex.exp (I*(x:ℂ))-Complex.exp (I*(y:ℂ))‖ ≤ |x-y| := by
  have h : Complex.exp (I*(x:ℂ))-Complex.exp (I*(y:ℂ)) =
      Complex.exp (I*(y:ℂ))*(Complex.exp (I*((x-y:ℝ):ℂ))-1) := by
    rw [mul_sub,← Complex.exp_add]
    congr 1
    · congr 1; push_cast; ring
    · ring
  rw [h,norm_mul,Complex.norm_exp_I_mul_ofReal,one_mul]
  simpa [Real.norm_eq_abs] using (Real.norm_exp_I_mul_ofReal_sub_one_le (x:=x-y))

private theorem qExpPhase_error {y : ℚ} (hy : 0≤y) (hy' : y≤32)
    {n : ℕ} (hn : 1≤n) (hn' : n≤12) :
    ‖Complex.exp (I*(-(y:ℝ)*Real.log (n:ℝ):ℝ)) - qval (qExpPhase y n)‖ ≤
      1/10000 := by
  let k := phaseIndex y n
  let p := phaseQ y n
  have hk := phaseIndex_le hy hy' hn hn'
  have hp := phaseQ_abs_le y n
  have hphase : |(-(y:ℝ)*Real.log (n:ℝ) - (k:ℝ)*(2*Real.pi))-(p:ℝ)| ≤ 1/20000 := by
    have hl := qLog_error hn hn'
    have hπ := qPi_error
    have hyR : |(y:ℝ)| ≤ 32 := by rw [abs_of_nonneg (by exact_mod_cast hy)]; exact_mod_cast hy'
    have hkR : |(k:ℝ)| ≤ 20 := by exact_mod_cast hk
    have he : -(y:ℝ)*Real.log (n:ℝ)-(k:ℝ)*(2*Real.pi)-(p:ℝ) =
      -(y:ℝ)*(Real.log (n:ℝ)-(qLog n:ℝ)) - 2*(k:ℝ)*(Real.pi-(qPi:ℝ)) := by
      dsimp [p,phaseQ,k]; push_cast; ring
    rw [he]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul,abs_mul,abs_neg,abs_of_nonneg (by norm_num:(0:ℝ)≤2)]
    have h1 := mul_le_mul hyR hl (abs_nonneg _) (by norm_num)
    have h2 := mul_le_mul hkR hπ (abs_nonneg _) (by norm_num)
    nlinarith
  have hperiod : Complex.exp (I*(-(y:ℝ)*Real.log (n:ℝ):ℝ)) =
      Complex.exp (I*((-(y:ℝ)*Real.log (n:ℝ)-(k:ℝ)*(2*Real.pi):ℝ):ℂ)) := by
    have h := Complex.exp_int_mul_two_pi_mul_I k
    rw [show I*(-(y:ℝ)*Real.log (n:ℝ):ℝ) =
      I*((-(y:ℝ)*Real.log (n:ℝ)-(k:ℝ)*(2*Real.pi):ℝ):ℂ) +
        (k:ℂ)*(2*(Real.pi:ℂ)*I) by push_cast; ring,
      Complex.exp_add,h,mul_one]
  rw [hperiod]
  have happrox := Complex.exp_bound' (x := I*(p:ℂ)) (n := 24) (by
    rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_ratCast]
    have hpr : (|p| : ℝ) ≤ 4 := by exact_mod_cast hp
    norm_num
    linarith)
  rw [show qval (qExpPhase y n) = ∑ j∈Finset.range 24, (I*(p:ℂ))^j/(j.factorial:ℂ) by
    exact qval_cos_sin_poly p]
  have hpr : ‖I*(p:ℂ)‖≤4 := by
    rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_ratCast]
    exact_mod_cast hp
  have happrox' : ‖Complex.exp (I*(p:ℂ)) -
      ∑ j∈Finset.range 24, (I*(p:ℂ))^j/(j.factorial:ℂ)‖ ≤ 1/1000000 := by
    refine happrox.trans ?_
    have hpow := pow_le_pow_left₀ (norm_nonneg _) hpr 24
    norm_num at *
    linarith
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add ((exp_I_lipschitz _ _).trans hphase) happrox').trans
    (by norm_num))

private def eNative (y : ℝ) (n : ℕ) : ℂ :=
  Complex.exp (I*((-y*Real.log (n:ℝ):ℝ):ℂ))

private def finiteZeta (y : ℝ) : ℂ :=
  (∑ j ∈ Finset.range 11, (1/((j+1:ℕ):ℂ))*eNative y (j+1)) +
    eNative y 12 * (-I/(y:ℂ)+1/24)

private def finiteZetaSlope (y : ℝ) : ℂ :=
  (∑ j ∈ Finset.range 11, (-I*((Real.log (j+1:ℕ):ℝ):ℂ)/((j+1:ℕ):ℂ))*
      eNative y (j+1)) +
    eNative y 12 * ((-(Real.log (12:ℝ):ℂ)/(y:ℂ)) +
      I*(1/(y:ℂ)^2-(Real.log (12:ℝ):ℂ)/24))

private def qZeta (y : ℚ) : QPlane :=
  (∑ j∈Finset.range 11, qscale (1/(j+1:ℕ)) (qExpPhase y (j+1))) +
    qmul (qExpPhase y 12) (1/24,-1/y)

private def qSlope (y : ℚ) : QPlane :=
  (∑ j∈Finset.range 11, qmul (0,-qLog (j+1)/(j+1:ℕ)) (qExpPhase y (j+1))) +
    qmul (qExpPhase y 12) (-qLog 12/y,1/y^2-qLog 12/24)

private theorem qval_Zeta (y : ℚ) :
    qval (qZeta y) =
      (∑ j∈Finset.range 11, (1/((j+1:ℕ):ℂ))*qval (qExpPhase y (j+1))) +
        qval (qExpPhase y 12)*(-I/(y:ℂ)+1/24) := by
  rw [qZeta,qval_add,qval_sum,qval_mul]
  simp_rw [qval_scale]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    push_cast
    rfl
  · congr 1
    unfold qval
    push_cast
    ring

private theorem qval_Slope (y : ℚ) :
    qval (qSlope y) =
      (∑ j∈Finset.range 11, (-I*(qLog (j+1):ℂ)/((j+1:ℕ):ℂ))*
        qval (qExpPhase y (j+1))) +
      qval (qExpPhase y 12)*((-(qLog 12:ℂ)/(y:ℂ))+
        I*(1/(y:ℂ)^2-(qLog 12:ℂ)/24)) := by
  rw [qSlope,qval_add,qval_sum,qval_mul]
  simp_rw [qval_mul]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    congr 1
    unfold qval
    push_cast
    ring
  · congr 1
    unfold qval
    push_cast
    ring

private theorem eNative_norm (y : ℝ) (n : ℕ) : ‖eNative y n‖=1 := by
  exact Complex.norm_exp_I_mul_ofReal _

private theorem qExp_norm_le {y : ℚ} (hy : 0≤y) (hy' : y≤32)
    {n : ℕ} (hn : 1≤n) (hn' : n≤12) : ‖qval (qExpPhase y n)‖ ≤ 1+1/10000 := by
  have h := qExpPhase_error hy hy' hn hn'
  change ‖eNative (y:ℝ) n - qval (qExpPhase y n)‖ ≤ _ at h
  calc
    ‖qval (qExpPhase y n)‖ ≤ ‖qval (qExpPhase y n)-eNative (y:ℝ) n‖+‖eNative (y:ℝ) n‖ := by
      have h := norm_add_le (qval (qExpPhase y n)-eNative (y:ℝ) n) (eNative (y:ℝ) n)
      rwa [sub_add_cancel] at h
    _ ≤ 1+1/10000 := by rw [norm_sub_rev,eNative_norm]; linarith

private theorem log_nat_le_two_half {n : ℕ} (hn : 1≤n) (hn' : n≤12) :
    0≤Real.log (n:ℝ) ∧ Real.log (n:ℝ)≤5/2 := by
  have h := qLog_error hn hn'
  have hu : (qLog n:ℝ)+1/1000000 ≤ 5/2 := by interval_cases n <;> norm_num [qLog]
  refine ⟨Real.log_nonneg (by exact_mod_cast hn),?_⟩
  linarith [(abs_le.mp h).2]

private theorem finiteHarmonic_le :
    (∑ j∈Finset.range 11, 1/((j+1:ℕ):ℝ)) ≤ 4 := by
  norm_num [Finset.sum_range_succ]

private theorem finiteLogSquare_le :
    ∑ j∈Finset.range 11, (Real.log ((j+1:ℕ):ℝ))^2/((j+1:ℕ):ℝ) ≤ 6 := by
  calc
    ∑ j∈Finset.range 11, (Real.log ((j+1:ℕ):ℝ))^2/((j+1:ℕ):ℝ) ≤
        ∑ j∈Finset.range 11, ((qLog (j+1):ℝ)+1/1000000)^2/((j+1:ℕ):ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' : j+1 ≤ 12 := by have := Finset.mem_range.mp hj; omega
      have hb := qLog_error (by omega : 1≤j+1) hj'
      have hl := (log_nat_le_two_half (by omega : 1≤j+1) hj').1
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact pow_le_pow_left₀ hl (by linarith [(abs_le.mp hb).2]) 2
    _ ≤ 6 := by norm_num [Finset.sum_range_succ,qLog]

private theorem finiteZeta_error {y : ℝ} (hy : 0<y) :
    ‖riemannZeta (1+I*(y:ℂ)) - finiteZeta y‖ ≤
      (y^2+5/2)/(12*12*11) := by
  let s : ℂ := 1+I*(y:ℂ)
  have hs : s.re=1 := by simp [s]
  have hsne : s≠1 := by intro h; have := congrArg Complex.im h; simp [s] at this; linarith
  have hpow (n : ℕ) (hn : 0<n) :
      (((n:ℝ):ℂ)^(-s)) = (1/(n:ℂ))*eNative y n := by
    have hn' : (0:ℝ)<n := by exact_mod_cast hn
    rw [show -s = (-1:ℂ)+I*((-y:ℝ):ℂ) by dsimp [s]; push_cast; ring,
      cpow_add _ _ (ofReal_ne_zero.mpr hn'.ne'),Complex.cpow_neg_one,
      cpow_def_of_ne_zero (ofReal_ne_zero.mpr hn'.ne'),← Complex.ofReal_log hn'.le]
    unfold eNative
    rw [show (Real.log (n:ℝ):ℂ)*(I*((-y:ℝ):ℂ)) = I*((-y*Real.log (n:ℝ):ℝ):ℂ) by
      push_cast; ring]
    push_cast
    ring
  have hpow12 : (((12:ℝ):ℂ)^(1-s)) = eNative y 12 := by
    rw [show 1-s = I*((-y:ℝ):ℂ) by dsimp [s]; push_cast; ring,
      cpow_def_of_ne_zero (by norm_num),← Complex.ofReal_log (by norm_num : (0:ℝ)≤12)]
    unfold eNative
    norm_num
    congr 1
    ring
  have h := riemannZeta_eq_trapezoid_cutoff 12 (by omega) (s := s)
    (by rw [hs]; norm_num) hsne
  have he : riemannZeta s - finiteZeta y =
      (s*(s+1)/2)*∑' m : ℕ, trapezoidTerm (m+11) s := by
    rw [h]
    simp only [show (12:ℕ)-1=11 by rfl]
    have hp₁ : (((12:ℕ):ℝ):ℂ)^(1-s) = eNative y 12 := by exact_mod_cast hpow12
    have hp₂ : (((12:ℕ):ℝ):ℂ)^(-s) = (1/(12:ℂ))*eNative y 12 := by exact_mod_cast hpow 12 (by omega)
    rw [show s-1 = I*(y:ℂ) by dsimp [s]; ring,hp₁,hp₂]
    unfold finiteZeta
    have hh : (∑ j∈Finset.range 11, (((j+1:ℝ):ℂ)^(-s))) =
        ∑ j∈Finset.range 11,(1/((j+1:ℕ):ℂ))*eNative y (j+1) := by
      apply Finset.sum_congr rfl
      intro j _
      exact_mod_cast hpow (j+1) (by omega)
    rw [hh]
    have hi : I ≠ 0 := I_ne_zero
    have hyc : (y:ℂ)≠0 := ofReal_ne_zero.mpr hy.ne'
    field_simp [hi,hyc]
    ring_nf
    simp [Complex.I_sq]
  change ‖riemannZeta s - finiteZeta y‖ ≤ _
  rw [he,norm_mul,norm_div,norm_mul]
  have hs₀ : ‖s‖^2=1+y^2 := by rw [← Complex.normSq_eq_norm_sq]; simp [s,Complex.normSq_apply] <;> ring
  have hs₁ : ‖s+1‖^2=4+y^2 := by rw [← Complex.normSq_eq_norm_sq]; simp [s,Complex.normSq_apply] <;> ring
  have hprod : ‖s‖*‖s+1‖ ≤ y^2+5/2 := by nlinarith [sq_nonneg (‖s‖-‖s+1‖)]
  have htail := norm_trapezoid_tail_le (N:=12) (by omega) (s:=s) (by rw [hs]; norm_num)
  rw [hs] at htail
  norm_num [Real.rpow_neg_one] at htail
  norm_num [Complex.norm_ofNat]
  calc ‖s‖*‖s+1‖/2 * ‖∑' m : ℕ,trapezoidTerm (m+11) s‖ ≤
      (y^2+5/2)/2 * (1/(6*12*11)) :=
      mul_le_mul (div_le_div_of_nonneg_right hprod (by norm_num))
        (by norm_num; exact htail) (norm_nonneg _) (by positivity)
    _ = _ := by ring

private theorem norm_product_error (u v a b : ℂ) :
    ‖u*v-a*b‖ ≤ ‖u‖*‖v-b‖+‖u-a‖*‖b‖ := by
  rw [show u*v-a*b = u*(v-b)+(u-a)*b by ring]
  exact (norm_add_le _ _).trans (by rw [norm_mul,norm_mul])

private theorem finiteZeta_approx_error {y : ℚ} (hy : (1/2:ℚ)≤y) (hy' : y≤32) :
    ‖finiteZeta (y:ℝ) - qval (qZeta y)‖ ≤ 1/1000 := by
  have hyR : (1/2:ℝ)≤y := by
    have h : ((1/2:ℚ):ℝ)≤(y:ℝ) := by exact_mod_cast hy
    simpa using h
  have hy0 : (0:ℚ)≤y := by linarith
  rw [qval_Zeta,finiteZeta]
  have hsum : ‖(∑ j∈Finset.range 11,(1/((j+1:ℕ):ℂ))*eNative (y:ℝ) (j+1)) -
      ∑ j∈Finset.range 11,(1/((j+1:ℕ):ℂ))*qval (qExpPhase y (j+1))‖ ≤
        4/10000 := by
    rw [← Finset.sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    calc
      ∑ j∈Finset.range 11,
          ‖(1/((j+1:ℕ):ℂ))*eNative (y:ℝ) (j+1) -
            (1/((j+1:ℕ):ℂ))*qval (qExpPhase y (j+1))‖ ≤
        ∑ j∈Finset.range 11, (1/((j+1:ℕ):ℝ))*(1/10000) := by
        apply Finset.sum_le_sum
        intro j hj
        have h := qExpPhase_error hy0 hy' (n:=j+1) (by omega)
          (by have := Finset.mem_range.mp hj; omega)
        rw [← mul_sub,norm_mul,norm_div,norm_one,Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left h (by positivity)
      _ ≤ _ := by rw [← Finset.sum_mul]; linarith [finiteHarmonic_le]
  have hvertex : ‖eNative (y:ℝ) 12 * (-I/((y:ℝ):ℂ)+1/24) -
      qval (qExpPhase y 12)*(-I/(y:ℂ)+1/24)‖ ≤ (2+1/24)*(1/10000) := by
    rw [← show ((y:ℝ):ℂ)=(y:ℂ) by norm_cast,← sub_mul,norm_mul]
    have h := qExpPhase_error hy0 hy' (n:=12) (by omega) (by omega)
    have hb : ‖-I/((y:ℝ):ℂ)+1/24‖ ≤ (2:ℝ)+1/24 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_div,norm_neg,Complex.norm_I,Complex.norm_real,Real.norm_of_nonneg (by linarith),
        show ‖(1/24:ℂ)‖ = 1/24 by norm_num]
      have h := (div_le_iff₀ (by linarith : (0:ℝ)<y)).mpr (show (1:ℝ)≤2*(y:ℝ) by linarith)
      linarith
    exact (mul_le_mul h hb (norm_nonneg _) (by norm_num)).trans (by ring_nf; norm_num)
  rw [show (∑ j∈Finset.range 11,(1/((j+1:ℕ):ℂ))*eNative (y:ℝ) (j+1)) +
    eNative (y:ℝ) 12*(-I/((y:ℝ):ℂ)+1/24) -
    ((∑ j∈Finset.range 11,(1/((j+1:ℕ):ℂ))*qval (qExpPhase y (j+1))) +
      qval (qExpPhase y 12)*(-I/(y:ℂ)+1/24)) =
    ((∑ j∈Finset.range 11,(1/((j+1:ℕ):ℂ))*eNative (y:ℝ) (j+1)) -
      (∑ j∈Finset.range 11,(1/((j+1:ℕ):ℂ))*qval (qExpPhase y (j+1)))) +
    (eNative (y:ℝ) 12*(-I/((y:ℝ):ℂ)+1/24) -
      qval (qExpPhase y 12)*(-I/(y:ℂ)+1/24)) by ring]
  exact (norm_add_le _ _).trans ((add_le_add hsum hvertex).trans (by norm_num))

private theorem finiteSlope_approx_error {y : ℚ} (hy : (1/2:ℚ)≤y) (hy' : y≤32) :
    ‖finiteZetaSlope (y:ℝ) - qval (qSlope y)‖ ≤ 1/200 := by
  have hy0 : (0:ℚ)≤y := by linarith
  have hyR : (1/2:ℝ)≤y := by
    have h : ((1/2:ℚ):ℝ)≤(y:ℝ) := by exact_mod_cast hy
    simpa using h
  have hy_pos : 0 < (y:ℝ) := by linarith
  have h_inv : 1/(y:ℝ) ≤ 2 := (div_le_iff₀ hy_pos).mpr (by linarith)
  have h_inv_sq : 1/(y:ℝ)^2 ≤ 4 := by
    rw [← one_pow 2,← div_pow]
    have h := pow_le_pow_left₀ (by positivity) h_inv 2
    norm_num at h ⊢
    exact h
  rw [qval_Slope, finiteZetaSlope]
  have hsum : ‖(∑ j∈Finset.range 11, (-I*((Real.log (j+1:ℕ):ℝ):ℂ)/((j+1:ℕ):ℂ))*
      eNative (y:ℝ) (j+1)) -
      ∑ j∈Finset.range 11, (-I*(qLog (j+1):ℂ)/((j+1:ℕ):ℂ))*qval (qExpPhase y (j+1))‖ ≤
        1/800 := by
    rw [← Finset.sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    calc
      ∑ j∈Finset.range 11,
          ‖(-I*((Real.log (j+1:ℕ):ℝ):ℂ)/((j+1:ℕ):ℂ))*eNative (y:ℝ) (j+1) -
            (-I*(qLog (j+1):ℂ)/((j+1:ℕ):ℂ))*qval (qExpPhase y (j+1))‖ ≤
        ∑ j∈Finset.range 11, (5/2/10000+1/1000000*(1+1/10000))/((j+1:ℕ):ℝ) := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' : j+1≤12 := by have := Finset.mem_range.mp hj; omega
        have hL := log_nat_le_two_half (by omega : 1≤j+1) hj'
        have hlog := qLog_error (by omega : 1≤j+1) hj'
        have hE := qExpPhase_error hy0 hy' (by omega : 1≤j+1) hj'
        change ‖eNative (y:ℝ) (j+1) - qval (qExpPhase y (j+1))‖≤_ at hE
        have hQ := qExp_norm_le hy0 hy' (by omega : 1≤j+1) hj'
        have hc : ‖-I*((Real.log (j+1:ℕ):ℝ):ℂ)/((j+1:ℕ):ℂ)‖ ≤
            (5/2:ℝ)/((j+1:ℕ):ℝ) := by
          rw [norm_div,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,
            Real.norm_of_nonneg hL.1,Complex.norm_natCast]
          exact div_le_div_of_nonneg_right hL.2 (by positivity)
        have hcd : ‖-I*((Real.log (j+1:ℕ):ℝ):ℂ)/((j+1:ℕ):ℂ) -
            (-I*(qLog (j+1):ℂ)/((j+1:ℕ):ℂ))‖ ≤
            (1/1000000:ℝ)/((j+1:ℕ):ℝ) := by
          rw [← sub_div,← mul_sub,← show ((qLog (j+1):ℝ):ℂ) = (qLog (j+1):ℂ) by norm_cast,
            ← Complex.ofReal_sub,norm_div,norm_mul,norm_neg,Complex.norm_I,one_mul,
            Complex.norm_real,Real.norm_eq_abs,Complex.norm_natCast]
          exact div_le_div_of_nonneg_right hlog (by positivity)
        refine (norm_product_error _ _ _ _).trans ?_
        have h := add_le_add (mul_le_mul hc hE (norm_nonneg _) (by positivity))
          (mul_le_mul hcd hQ (norm_nonneg _) (by positivity))
        convert h using 1
        ring
      _ ≤ 1/800 := by
        rw [show (∑ j∈Finset.range 11, (5/2/10000+1/1000000*(1+1/10000))/((j+1:ℕ):ℝ)) =
          (5/2/10000+1/1000000*(1+1/10000))*(∑ j∈Finset.range 11,1/((j+1:ℕ):ℝ)) by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring]
        have h := mul_le_mul_of_nonneg_left finiteHarmonic_le
          (by norm_num : (0:ℝ)≤5/2/10000+1/1000000*(1+1/10000))
        linarith
  let C : ℂ := (-(Real.log (12:ℝ):ℂ)/((y:ℝ):ℂ)) +
    I*(1/((y:ℝ):ℂ)^2-(Real.log (12:ℝ):ℂ)/24)
  let Qc : ℂ := (-(qLog 12:ℂ)/(y:ℂ)) + I*(1/(y:ℂ)^2-(qLog 12:ℂ)/24)
  have hL := log_nat_le_two_half (n:=12) (by omega) (by omega)
  have hlog := qLog_error (n:=12) (by omega) (by omega)
  norm_num only [Nat.cast_ofNat] at hL hlog
  have hE := qExpPhase_error hy0 hy' (n:=12) (by omega) (by omega)
  change ‖eNative (y:ℝ) 12 - qval (qExpPhase y 12)‖≤_ at hE
  have hQ := qExp_norm_le hy0 hy' (n:=12) (by omega) (by omega)
  have hny : ‖(y:ℂ)‖=(y:ℝ) := by
    rw [← show ((y:ℝ):ℂ)=(y:ℂ) by norm_cast,Complex.norm_real,Real.norm_of_nonneg hy_pos.le]
  have hC : ‖C‖≤10 := by
    dsimp [C]
    refine (norm_add_le _ _).trans ?_
    rw [norm_div,norm_neg,Complex.norm_real,Real.norm_of_nonneg hL.1,
      hny,norm_mul,Complex.norm_I,one_mul]
    refine (add_le_add le_rfl (norm_sub_le _ _)).trans ?_
    rw [norm_div,norm_one,norm_pow,hny,
      norm_div,Complex.norm_real,Real.norm_of_nonneg hL.1,Complex.norm_ofNat]
    have hh := mul_le_mul hL.2 h_inv (by positivity) (by norm_num)
    simp only [div_eq_mul_inv,one_mul] at hh h_inv_sq ⊢
    linarith
  have hCd : ‖C-Qc‖≤3/1000000 := by
    rw [show C-Qc =
      -(((Real.log (12:ℝ)-(qLog 12:ℝ)):ℝ):ℂ)/((y:ℝ):ℂ) -
        I*(((Real.log (12:ℝ)-(qLog 12:ℝ)):ℝ):ℂ)/24 by
          dsimp [C,Qc]; push_cast; ring]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_div,norm_neg,Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,
      Real.norm_of_nonneg hy_pos.le,norm_div,norm_mul,Complex.norm_I,one_mul,
      Complex.norm_real,Real.norm_eq_abs,Complex.norm_ofNat]
    have hh := mul_le_mul hlog h_inv (by positivity) (by norm_num)
    simp only [div_eq_mul_inv,one_mul] at hh ⊢
    linarith
  have hvertex : ‖eNative (y:ℝ) 12*C-qval (qExpPhase y 12)*Qc‖≤1/500 := by
    rw [mul_comm (eNative (y:ℝ) 12),mul_comm (qval (qExpPhase y 12))]
    exact (norm_product_error _ _ _ _).trans
      ((add_le_add (mul_le_mul hC hE (norm_nonneg _) (by norm_num))
        (mul_le_mul hCd hQ (norm_nonneg _) (by norm_num))).trans (by norm_num))
  change ‖(∑ j∈Finset.range 11, (-I*((Real.log (j+1:ℕ):ℝ):ℂ)/((j+1:ℕ):ℂ))*
      eNative (y:ℝ) (j+1)) + eNative (y:ℝ) 12*C -
      ((∑ j∈Finset.range 11, (-I*(qLog (j+1):ℂ)/((j+1:ℕ):ℂ))*
      qval (qExpPhase y (j+1))) + qval (qExpPhase y 12)*Qc)‖ ≤ _
  rw [add_sub_add_comm]
  exact (norm_add_le _ _).trans ((add_le_add hsum hvertex).trans (by norm_num))

private theorem eNative_lipschitz {n : ℕ} (hn : 1≤n) (y c : ℝ) :
    ‖eNative y n - eNative c n‖ ≤ |y-c| * Real.log (n:ℝ) := by
  unfold eNative
  apply (exp_I_lipschitz _ _).trans
  rw [show -y*Real.log (n:ℝ) - -c*Real.log (n:ℝ) = -(y-c)*Real.log (n:ℝ) by ring,
    abs_mul,abs_neg,abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hn))]

private theorem eNative_linear_error {n : ℕ} (hn : 1≤n) (y c : ℝ)
    (h : |y-c| *Real.log (n:ℝ)≤1) :
    ‖eNative y n - eNative c n -
      ((y-c:ℝ):ℂ)*((-I*(Real.log (n:ℝ):ℂ))*eNative c n)‖ ≤
      (y-c)^2*(Real.log (n:ℝ))^2 := by
  let z : ℂ := I*((-(y-c)*Real.log (n:ℝ):ℝ):ℂ)
  have hz : ‖z‖ = |y-c| *Real.log (n:ℝ) := by
    dsimp [z]; rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_mul,abs_neg,abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hn))]
  have he : eNative y n = eNative c n * Complex.exp z := by
    unfold eNative z
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [he,show eNative c n * Complex.exp z - eNative c n -
      ((y-c:ℝ):ℂ)*((-I*(Real.log (n:ℝ):ℂ))*eNative c n) =
        eNative c n*(Complex.exp z-1-z) by dsimp [z]; push_cast; ring,
    norm_mul,eNative_norm,one_mul]
  have h' := Complex.norm_exp_sub_one_sub_id_le (show ‖z‖≤1 by rwa [hz])
  rw [hz,mul_pow,sq_abs] at h'
  exact h'

private def poleFactor (y : ℝ) : ℂ := -I/(y:ℂ)+1/24
private def poleSlope (y : ℝ) : ℂ := I/(y:ℂ)^2

private theorem poleFactor_norm_le {a y : ℝ} (ha : 0<a) (hy : a≤y) :
    ‖poleFactor y‖ ≤ 1/a+1/24 := by
  unfold poleFactor
  refine (norm_add_le _ _).trans ?_
  rw [norm_div,norm_neg,Complex.norm_I,Complex.norm_real,
    Real.norm_of_nonneg (ha.trans_le hy).le,show ‖(1/24:ℂ)‖=1/24 by norm_num]
  exact add_le_add (one_div_le_one_div_of_le ha hy) le_rfl

private theorem poleFactor_lipschitz {a y c : ℝ} (ha : 0<a) (hy : a≤y) (hc : a≤c) :
    ‖poleFactor y - poleFactor c‖ ≤ |y-c|/a^2 := by
  have hy0 := ha.trans_le hy
  have hc0 := ha.trans_le hc
  have he : poleFactor y-poleFactor c = I*((y-c:ℝ):ℂ)/((y:ℂ)*(c:ℂ)) := by
    unfold poleFactor
    push_cast
    field_simp [ofReal_ne_zero.mpr hy0.ne',ofReal_ne_zero.mpr hc0.ne']
    ring
  rw [he,norm_div,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
    norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg hy0.le,
    Real.norm_of_nonneg hc0.le]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
    (by rw [pow_two]; exact mul_le_mul hy hc ha.le hy0.le)

private theorem poleFactor_linear_error {a y c : ℝ} (ha : 0<a) (hy : a≤y) (hc : a≤c) :
    ‖poleFactor y-poleFactor c-((y-c:ℝ):ℂ)*poleSlope c‖ ≤ (y-c)^2/a^3 := by
  have hy0 := ha.trans_le hy
  have hc0 := ha.trans_le hc
  have he : poleFactor y-poleFactor c-((y-c:ℝ):ℂ)*poleSlope c =
      -I*((((y-c)^2):ℝ):ℂ)/((y:ℂ)*(c:ℂ)^2) := by
    unfold poleFactor poleSlope
    push_cast
    field_simp [ofReal_ne_zero.mpr hy0.ne',ofReal_ne_zero.mpr hc0.ne']
    ring
  rw [he,norm_div,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg _),norm_mul,norm_pow,Complex.norm_real,
    Complex.norm_real,Real.norm_of_nonneg hy0.le,Real.norm_of_nonneg hc0.le]
  apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
  rw [pow_succ]
  exact mul_le_mul (pow_le_pow_left₀ ha.le hc 2) hy ha.le (by positivity) |>.trans_eq (by ring)

private def remainderCoeff (a : ℝ) : ℝ :=
  6+(25/4)*(1/a+1/24)+(5/2)/a^2+1/a^3

private theorem finiteZeta_taylor {a y c : ℝ} (ha : 0<a) (hy : a≤y) (hc : a≤c)
    (hsmall : |y-c|≤1/5) :
    ‖finiteZeta y-finiteZeta c-((y-c:ℝ):ℂ)*finiteZetaSlope c‖ ≤
      (y-c)^2*remainderCoeff a := by
  let δ := y-c
  let L := Real.log (12:ℝ)
  let E := eNative c 12
  let Ed := -I*(L:ℂ)*E
  have hL0 := log_nat_le_two_half (n:=12) (by omega) (by omega)
  have hL : 0≤L ∧ L≤5/2 := by simpa [L] using hL0
  have hD : |δ| * L≤1 := by
    have h := mul_le_mul hsmall hL.2 hL.1 (by norm_num)
    change |δ| * L≤(1/5:ℝ)*(5/2) at h
    linarith
  have hsum :
      ‖(∑ j∈Finset.range 11,(1/((j+1:ℕ):ℂ))*eNative y (j+1)) -
        (∑ j∈Finset.range 11,(1/((j+1:ℕ):ℂ))*eNative c (j+1)) -
          (δ:ℂ)*(∑ j∈Finset.range 11,
            (-I*((Real.log (j+1:ℕ):ℝ):ℂ)/((j+1:ℕ):ℂ))*eNative c (j+1))‖≤
        δ^2*6 := by
    rw [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ j∈Finset.range 11,
        ‖(1/((j+1:ℕ):ℂ))*eNative y (j+1) -
          (1/((j+1:ℕ):ℂ))*eNative c (j+1) -
            (δ:ℂ)*((-I*((Real.log (j+1:ℕ):ℝ):ℂ)/((j+1:ℕ):ℂ))*eNative c (j+1))‖ ≤
          ∑ j∈Finset.range 11,
            δ^2*((Real.log ((j+1:ℕ):ℝ))^2/((j+1:ℕ):ℝ)) := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' : j+1≤12 := by have := Finset.mem_range.mp hj; omega
        have hlog := log_nat_le_two_half (by omega : 1≤j+1) hj'
        have hsm : |y-c| * Real.log ((j+1:ℕ):ℝ)≤1 := by
          have h := mul_le_mul hsmall hlog.2 hlog.1 (by norm_num)
          linarith
        have hb := eNative_linear_error (by omega : 1≤j+1) y c hsm
        rw [show (1/((j+1:ℕ):ℂ))*eNative y (j+1) -
            (1/((j+1:ℕ):ℂ))*eNative c (j+1) -
              (δ:ℂ)*((-I*((Real.log (j+1:ℕ):ℝ):ℂ)/((j+1:ℕ):ℂ))*eNative c (j+1)) =
            (1/((j+1:ℕ):ℂ))*(eNative y (j+1)-eNative c (j+1) -
              (δ:ℂ)*((-I*((Real.log (j+1:ℕ):ℝ):ℂ))*eNative c (j+1))) by ring,
          norm_mul,norm_div,norm_one,Complex.norm_natCast]
        have h := mul_le_mul_of_nonneg_left hb (by positivity : 0≤1/((j+1:ℕ):ℝ))
        convert h using 1
        ring
      _ ≤ δ^2*6 := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left finiteLogSquare_le (sq_nonneg _)
  have hvertex :
      ‖eNative y 12*poleFactor y - E*poleFactor c -
          (δ:ℂ)*(Ed*poleFactor c+E*poleSlope c)‖ ≤
        δ^2*((25/4)*(1/a+1/24)+(5/2)/a^2+1/a^3) := by
    have hId : eNative y 12*poleFactor y-E*poleFactor c-
        (δ:ℂ)*(Ed*poleFactor c+E*poleSlope c)=
      (eNative y 12-E-(δ:ℂ)*Ed)*poleFactor c+
      E*(poleFactor y-poleFactor c-(δ:ℂ)*poleSlope c)+
      (eNative y 12-E)*(poleFactor y-poleFactor c) := by ring
    rw [hId]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
    rw [norm_mul,norm_mul,norm_mul,show ‖E‖=1 by exact eNative_norm c 12,one_mul]
    have hE := eNative_linear_error (n:=12) (by omega) y c (by simpa [δ,L] using hD)
    change ‖eNative y 12-E-(δ:ℂ)*Ed‖≤δ^2*L^2 at hE
    have hE' := eNative_lipschitz (n:=12) (by omega) y c
    change ‖eNative y 12-E‖≤|δ| * L at hE'
    have hP := poleFactor_norm_le ha hc
    have hP' := poleFactor_lipschitz ha hy hc
    change ‖poleFactor y-poleFactor c‖≤ |δ| / a^2 at hP'
    have hP'' := poleFactor_linear_error ha hy hc
    change ‖poleFactor y-poleFactor c-(δ:ℂ)*poleSlope c‖≤δ^2/a^3 at hP''
    have hLsq : L^2≤25/4 := by nlinarith [mul_nonneg hL.1 (sub_nonneg.mpr hL.2)]
    have h₁ := mul_le_mul (hE.trans (mul_le_mul_of_nonneg_left hLsq (sq_nonneg δ))) hP
      (norm_nonneg _) (by positivity)
    have h₂ := mul_le_mul (hE'.trans (mul_le_mul_of_nonneg_left hL.2 (abs_nonneg δ))) hP'
      (norm_nonneg _) (by positivity)
    have h₃ := add_le_add (add_le_add h₁ hP'') h₂
    refine h₃.trans_eq ?_
    rw [show (|δ| * (5/2))* (|δ| / a^2)=δ^2*((5/2)/a^2) by
      calc (|δ| * (5/2))*(|δ| / a^2)=|δ| ^ 2*((5/2)/a^2) := by ring
           _ = _ := by rw [sq_abs]]
    ring
  have hEq : Ed*poleFactor c+E*poleSlope c =
      eNative c 12*((-(Real.log (12:ℝ):ℂ)/(c:ℂ))+I*(1/(c:ℂ)^2-(Real.log (12:ℝ):ℂ)/24)) := by
    dsimp [Ed,E,L,poleFactor,poleSlope]
    ring_nf
    simp [Complex.I_sq]
    ring
  unfold finiteZeta finiteZetaSlope
  change ‖(∑ j∈Finset.range 11,(1/((j+1:ℕ):ℂ))*eNative y (j+1)) +
      eNative y 12*poleFactor y -
      ((∑ j∈Finset.range 11,(1/((j+1:ℕ):ℂ))*eNative c (j+1))+E*poleFactor c) -
      (δ:ℂ)*((∑ j∈Finset.range 11,
        (-I*((Real.log (j+1:ℕ):ℝ):ℂ)/((j+1:ℕ):ℂ))*eNative c (j+1))+
          eNative c 12*((-(Real.log (12:ℝ):ℂ)/(c:ℂ))+I*(1/(c:ℂ)^2-(Real.log (12:ℝ):ℂ)/24)))‖ ≤ _
  rw [← hEq]
  rw [mul_add, add_sub_add_comm, add_sub_add_comm]
  exact (norm_add_le _ _).trans ((add_le_add hsum hvertex).trans_eq (by unfold remainderCoeff; ring))

private def intervalError (a b d : ℚ) : ℚ :=
  let h := (b-a)/2
  1/1000+(d+1/200)*h+
    (6+(25/4)*(1/a+1/24)+(5/2)/a^2+1/a^3)*h^2+
    (b^2+5/2)/(12*12*11)

private theorem intervalZeta_distance {a b d : ℚ} (ha : 1/2≤a) (hab : a≤b)
    (hb : b≤32) (hh : (b-a)/2≤1/5) (hd : 0≤d)
    (hslope : qNormSq (qSlope ((a+b)/2))≤d^2)
    {y : ℝ} (hy : (a:ℝ)≤y) (hy' : y≤(b:ℝ)) :
    ‖riemannZeta (1+I*(y:ℂ))-qval (qZeta ((a+b)/2))‖≤(intervalError a b d:ℝ) := by
  let c : ℚ := (a+b)/2
  let h : ℚ := (b-a)/2
  have hc : 1/2≤c := by dsimp [c]; linarith
  have hc' : c≤32 := by dsimp [c]; linarith
  have hR : |y-(c:ℝ)| ≤ (h:ℝ) := by
    apply abs_le.mpr
    dsimp [c,h]
    push_cast
    constructor <;> linarith
  have haR : (1/2:ℝ)≤a := by
    have h : ((1/2:ℚ):ℝ)≤(a:ℝ) := by exact_mod_cast ha
    simpa using h
  have habR : (a:ℝ)≤b := by exact_mod_cast hab
  have hsmall : |y-(c:ℝ)|≤1/5 := hR.trans (by
    have hh' : (h:ℝ)≤((1/5:ℚ):ℝ) := by exact_mod_cast hh
    simpa using hh')
  have hcR : (a:ℝ)≤c := by dsimp [c]; push_cast; linarith
  have hpos : 0<(a:ℝ) := by linarith
  have ht := finiteZeta_taylor hpos hy hcR hsmall
  have hz := finiteZeta_approx_error hc hc'
  have hs := finiteSlope_approx_error hc hc'
  have hdR : 0≤(d:ℝ) := by exact_mod_cast hd
  have hnorm : ‖qval (qSlope c)‖≤(d:ℝ) := by
    apply (sq_le_sq₀ (norm_nonneg _) hdR).mp
    rw [qval_normSq]
    exact_mod_cast hslope
  have hs' : ‖finiteZetaSlope (c:ℝ)‖≤(d:ℝ)+1/200 := by
    have h := norm_add_le (finiteZetaSlope (c:ℝ)-qval (qSlope c)) (qval (qSlope c))
    rw [sub_add_cancel] at h
    linarith
  have hf : ‖finiteZeta y-qval (qZeta c)‖≤
      1/1000+((d:ℝ)+1/200)*(h:ℝ)+remainderCoeff (a:ℝ)*(h:ℝ)^2 := by
    have he : finiteZeta y-qval (qZeta c)=
        (finiteZeta y-finiteZeta (c:ℝ)-((y-(c:ℝ):ℝ):ℂ)*finiteZetaSlope (c:ℝ))+
          ((y-(c:ℝ):ℝ):ℂ)*finiteZetaSlope (c:ℝ)+
          (finiteZeta (c:ℝ)-qval (qZeta c)) := by ring
    rw [he]
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    have hsq : (y-(c:ℝ))^2≤(h:ℝ)^2 := by
      rw [← sq_abs (y-(c:ℝ))]
      exact pow_le_pow_left₀ (abs_nonneg _) hR 2
    have hm : 0≤remainderCoeff (a:ℝ) := by unfold remainderCoeff; positivity
    have h₁ := mul_le_mul_of_nonneg_right hsq hm
    have h₂ := mul_le_mul hR hs' (norm_nonneg _) (by positivity : 0≤(h:ℝ))
    linarith
  have he := finiteZeta_error (hpos.trans_le hy)
  have hbnd : (y^2+5/2)/(12*12*11)≤((b:ℝ)^2+5/2)/(12*12*11) := by
    have hs := pow_le_pow_left₀ (hpos.trans_le hy).le hy' 2
    linarith
  refine (norm_sub_le_norm_sub_add_norm_sub _ (finiteZeta y) _).trans ?_
  have hsum := add_le_add (he.trans hbnd) hf
  refine hsum.trans_eq ?_
  unfold intervalError remainderCoeff
  push_cast
  dsimp [h]
  push_cast
  ring

private structure ResidueRow where
  low : ℕ
  high : ℕ
  slope : ℕ
  highFour : ℕ
  slopeFour : ℕ
  halfWeight : ℕ
  ratio : ℕ

private def ep (i : ℕ) : ℚ :=
  if i≤75 then 1/4+(i:ℚ)/100
  else if i≤115 then 1+((i-75:ℕ):ℚ)/40
  else if i≤155 then 2+((i-115:ℕ):ℚ)/20
  else 4+((i-155:ℕ):ℚ)/10

private def expRecipBound (a : ℚ) : ℚ :=
  1/(∑ j∈Finset.range 48, ((3141592/1000000:ℚ)*a)^j/(j.factorial:ℚ))
private def residueRows : List ResidueRow := [
  ⟨2008,2009,3919,1077,1036,9853,19154⟩,
  ⟨1936,1937,3635,1044,964,9841,18980⟩,
  ⟨1869,1870,3380,1013,901,9830,18809⟩,
  ⟨1807,1808,3152,985,844,9818,18639⟩,
  ⟨1749,1750,2947,959,792,9805,18470⟩,
  ⟨1696,1697,2762,936,746,9793,18303⟩,
  ⟨1645,1646,2594,914,704,9779,18136⟩,
  ⟨1598,1599,2442,893,666,9766,17970⟩,
  ⟨1554,1555,2302,874,631,9752,17804⟩,
  ⟨1513,1514,2175,857,599,9738,17638⟩,
  ⟨1474,1475,2058,840,570,9723,17472⟩,
  ⟨1437,1438,1951,825,543,9708,17306⟩,
  ⟨1403,1404,1852,811,518,9693,17140⟩,
  ⟨1370,1371,1761,798,495,9678,16973⟩,
  ⟨1339,1340,1677,785,474,9662,16807⟩,
  ⟨1310,1311,1599,774,455,9646,16640⟩,
  ⟨1282,1283,1526,763,437,9629,16473⟩,
  ⟨1255,1256,1459,753,420,9612,16305⟩,
  ⟨1230,1231,1396,744,404,9595,16138⟩,
  ⟨1206,1207,1337,735,390,9578,15970⟩,
  ⟨1184,1185,1282,727,376,9560,15802⟩,
  ⟨1162,1163,1231,719,363,9542,15634⟩,
  ⟨1141,1142,1183,712,351,9524,15466⟩,
  ⟨1121,1122,1137,705,340,9505,15298⟩,
  ⟨1103,1104,1095,699,330,9486,15131⟩,
  ⟨1084,1085,1055,693,320,9467,14963⟩,
  ⟨1067,1068,1017,687,311,9448,14795⟩,
  ⟨1051,1052,982,682,302,9428,14628⟩,
  ⟨1035,1036,948,678,294,9408,14461⟩,
  ⟨1020,1021,916,673,287,9388,14295⟩,
  ⟨1005,1006,886,669,280,9368,14129⟩,
  ⟨991,992,858,665,273,9347,13963⟩,
  ⟨978,979,831,662,267,9327,13798⟩,
  ⟨965,966,805,659,261,9306,13634⟩,
  ⟨952,953,780,656,255,9284,13470⟩,
  ⟨940,941,757,653,250,9263,13307⟩,
  ⟨929,930,735,650,245,9241,13145⟩,
  ⟨918,919,714,648,240,9219,12984⟩,
  ⟨907,908,694,646,236,9197,12823⟩,
  ⟨897,898,675,644,232,9175,12664⟩,
  ⟨887,888,657,643,228,9153,12505⟩,
  ⟨878,879,639,641,224,9130,12348⟩,
  ⟨869,870,623,640,221,9107,12191⟩,
  ⟨860,861,607,639,217,9084,12036⟩,
  ⟨851,852,592,638,214,9061,11881⟩,
  ⟨843,844,577,637,211,9038,11728⟩,
  ⟨835,836,563,637,208,9015,11576⟩,
  ⟨828,829,550,637,205,8991,11425⟩,
  ⟨820,821,537,637,202,8968,11275⟩,
  ⟨813,814,524,637,200,8944,11127⟩,
  ⟨806,807,512,637,197,8920,10980⟩,
  ⟨800,801,501,637,195,8896,10834⟩,
  ⟨793,794,490,638,193,8872,10689⟩,
  ⟨787,788,479,638,191,8847,10546⟩,
  ⟨781,782,469,639,188,8823,10404⟩,
  ⟨776,777,460,640,186,8799,10264⟩,
  ⟨770,771,450,641,184,8774,10124⟩,
  ⟨765,766,441,643,182,8749,9987⟩,
  ⟨759,760,432,644,180,8725,9850⟩,
  ⟨754,755,424,646,179,8700,9715⟩,
  ⟨750,751,416,648,177,8675,9581⟩,
  ⟨745,746,408,649,175,8650,9449⟩,
  ⟨740,741,400,651,173,8625,9318⟩,
  ⟨736,737,393,653,171,8600,9189⟩,
  ⟨732,733,386,656,170,8574,9061⟩,
  ⟨728,729,379,658,168,8549,8934⟩,
  ⟨724,725,373,660,166,8524,8809⟩,
  ⟨720,721,366,663,165,8499,8685⟩,
  ⟨716,717,360,666,163,8473,8563⟩,
  ⟨712,713,354,668,162,8448,8442⟩,
  ⟨709,710,349,671,160,8422,8323⟩,
  ⟨706,707,343,674,159,8397,8205⟩,
  ⟨702,703,338,677,157,8371,8088⟩,
  ⟨699,700,332,680,156,8346,7973⟩,
  ⟨696,697,327,683,154,8320,7859⟩,
  ⟨691,692,319,689,152,8256,7855⟩,
  ⟨684,685,308,697,149,8192,7573⟩,
  ⟨678,679,297,706,146,8128,7301⟩,
  ⟨673,674,288,715,144,8064,7037⟩,
  ⟨668,669,279,724,142,8000,6782⟩,
  ⟨663,664,271,734,141,7936,6535⟩,
  ⟨659,660,263,744,140,7872,6296⟩,
  ⟨655,656,256,754,139,7808,6066⟩,
  ⟨651,652,249,764,139,7745,5843⟩,
  ⟨648,649,243,775,140,7682,5628⟩,
  ⟨646,647,238,786,141,7619,5420⟩,
  ⟨643,644,232,798,142,7556,5220⟩,
  ⟨641,642,227,810,144,7494,5026⟩,
  ⟨640,641,223,822,146,7432,4839⟩,
  ⟨638,639,218,835,148,7371,4659⟩,
  ⟨637,638,214,849,150,7310,4486⟩,
  ⟨636,637,210,862,152,7249,4318⟩,
  ⟨636,637,207,877,154,7189,4156⟩,
  ⟨636,637,203,892,156,7130,4001⟩,
  ⟨636,637,200,907,158,7071,3851⟩,
  ⟨636,637,197,922,159,7012,3706⟩,
  ⟨636,637,194,938,161,6954,3567⟩,
  ⟨637,638,191,954,162,6896,3432⟩,
  ⟨638,639,189,970,162,6839,3303⟩,
  ⟨639,640,186,987,163,6782,3178⟩,
  ⟨641,642,184,1003,163,6726,3058⟩,
  ⟨643,644,181,1019,163,6671,2943⟩,
  ⟨645,646,179,1035,163,6616,2832⟩,
  ⟨647,648,176,1051,163,6561,2724⟩,
  ⟨649,650,174,1066,163,6507,2621⟩,
  ⟨652,653,172,1082,163,6454,2522⟩,
  ⟨654,655,170,1097,163,6401,2426⟩,
  ⟨657,658,168,1112,163,6349,2334⟩,
  ⟨660,661,166,1127,164,6298,2245⟩,
  ⟨664,665,164,1141,165,6246,2160⟩,
  ⟨667,668,162,1156,167,6196,2078⟩,
  ⟨670,671,160,1170,169,6146,1999⟩,
  ⟨674,675,158,1184,171,6097,1923⟩,
  ⟨678,679,156,1198,174,6048,1850⟩,
  ⟨682,683,155,1212,178,6000,1779⟩,
  ⟨688,689,152,1234,184,5905,1732⟩,
  ⟨696,697,149,1261,194,5812,1602⟩,
  ⟨705,706,146,1288,205,5721,1482⟩,
  ⟨714,715,144,1314,216,5633,1370⟩,
  ⟨723,724,142,1338,227,5547,1267⟩,
  ⟨733,734,141,1358,238,5462,1172⟩,
  ⟨743,744,140,1375,247,5380,1084⟩,
  ⟨753,754,139,1388,255,5299,1002⟩,
  ⟨763,764,139,1395,261,5221,927⟩,
  ⟨774,775,140,1397,266,5144,857⟩,
  ⟨785,786,141,1395,271,5070,793⟩,
  ⟨797,798,142,1387,275,4997,733⟩,
  ⟨809,810,144,1374,280,4925,678⟩,
  ⟨821,822,146,1357,286,4856,627⟩,
  ⟨834,835,148,1335,294,4788,579⟩,
  ⟨848,849,150,1308,305,4722,536⟩,
  ⟨861,862,152,1276,318,4657,495⟩,
  ⟨876,877,154,1238,334,4594,458⟩,
  ⟨891,892,156,1194,351,4532,423⟩,
  ⟨906,907,158,1142,370,4472,392⟩,
  ⟨921,922,159,1083,389,4413,362⟩,
  ⟨937,938,161,1015,408,4355,335⟩,
  ⟨953,954,162,940,426,4299,310⟩,
  ⟨969,970,162,858,442,4244,286⟩,
  ⟨986,987,163,769,457,4190,265⟩,
  ⟨1002,1003,163,677,469,4138,245⟩,
  ⟨1018,1019,163,583,480,4086,226⟩,
  ⟨1034,1035,163,493,490,4036,209⟩,
  ⟨1050,1051,163,412,499,3987,193⟩,
  ⟨1065,1066,163,354,507,3939,179⟩,
  ⟨1081,1082,163,332,516,3892,165⟩,
  ⟨1096,1097,163,356,526,3846,153⟩,
  ⟨1111,1112,163,420,538,3801,141⟩,
  ⟨1126,1127,164,510,553,3757,131⟩,
  ⟨1140,1141,165,615,569,3713,121⟩,
  ⟨1155,1156,167,729,588,3671,112⟩,
  ⟨1169,1170,169,848,609,3630,103⟩,
  ⟨1183,1184,171,970,630,3589,96⟩,
  ⟨1197,1198,174,1092,652,3550,88⟩,
  ⟨1211,1212,178,1212,673,3511,82⟩,
  ⟨1233,1234,184,1382,702,3435,77⟩,
  ⟨1260,1261,194,1580,731,3363,66⟩,
  ⟨1287,1288,205,1731,748,3293,56⟩,
  ⟨1313,1314,216,1822,753,3226,48⟩,
  ⟨1337,1338,227,1852,750,3162,41⟩,
  ⟨1357,1358,238,1818,744,3100,35⟩,
  ⟨1374,1375,247,1726,739,3040,30⟩,
  ⟨1387,1388,255,1577,739,2982,26⟩,
  ⟨1394,1395,261,1374,740,2927,22⟩,
  ⟨1396,1397,266,1122,737,2873,19⟩,
  ⟨1394,1395,271,838,725,2821,16⟩,
  ⟨1386,1387,275,564,700,2771,14⟩,
  ⟨1373,1374,280,416,660,2723,12⟩,
  ⟨1356,1357,286,520,606,2676,10⟩,
  ⟨1334,1335,294,736,545,2631,9⟩,
  ⟨1307,1308,305,932,483,2587,8⟩,
  ⟨1275,1276,318,1065,432,2544,7⟩,
  ⟨1237,1238,334,1119,400,2503,6⟩,
  ⟨1193,1194,351,1092,397,2463,5⟩,
  ⟨1141,1142,370,987,427,2425,4⟩,
  ⟨1082,1083,389,817,486,2387,4⟩,
  ⟨1014,1015,408,618,571,2351,3⟩,
  ⟨939,940,426,502,672,2316,3⟩,
  ⟨857,858,442,636,782,2281,3⟩,
  ⟨768,769,457,955,891,2248,2⟩,
  ⟨676,677,469,1316,990,2216,2⟩,
  ⟨582,583,480,1645,1070,2184,2⟩,
  ⟨492,493,490,1895,1125,2154,2⟩,
  ⟨411,412,499,2038,1151,2124,1⟩,
  ⟨353,354,507,2060,1149,2095,1⟩,
  ⟨331,332,516,1964,1119,2067,1⟩,
  ⟨355,356,526,1763,1067,2039,1⟩,
  ⟨419,420,538,1482,997,2012,1⟩,
  ⟨509,510,553,1152,912,1986,1⟩,
  ⟨614,615,569,814,812,1961,1⟩,
  ⟨728,729,588,538,695,1936,1⟩,
  ⟨847,848,609,453,561,1912,1⟩,
  ⟨969,970,630,563,408,1888,1⟩,
  ⟨1091,1092,652,690,250,1865,1⟩,
  ⟨1211,1212,673,734,167,1842,1⟩
]

private def row (i : ℕ) : ResidueRow :=
  residueRows[i]?.getD ⟨0,0,0,0,0,0,0⟩

private def rowOK (i : ℕ) : Prop :=
  let a := ep i
  let b := ep (i+1)
  let c := (a+b)/2
  let z := row i
  let s : ℚ := z.halfWeight/10000
  let r : ℚ := z.ratio/10000
  let q := expRecipBound a
  1/4≤a ∧ a<b ∧ b≤8 ∧ b-a≤1/10 ∧
  (z.low/1000:ℚ)^2≤qNormSq (qZeta (2*c)) ∧
    qNormSq (qZeta (2*c))≤(z.high/1000:ℚ)^2 ∧
    qNormSq (qSlope (2*c))≤(z.slope/1000:ℚ)^2 ∧
    qNormSq (qZeta (4*c))≤(z.highFour/1000:ℚ)^2 ∧
    qNormSq (qSlope (4*c))≤(z.slopeFour/1000:ℚ)^2 ∧
    s^2*(1+4*b^2/9)≤1 ∧
    4*(1+16*b^2)/(1+4*a^2)*q*(1+q^2)≤r^2

private instance (i : ℕ) : Decidable (rowOK i) := by
  unfold rowOK
  infer_instance

private def rowLower (i : ℕ) : ℚ :=
  max 0 ((row i).low/1000 - intervalError (2*ep i) (2*ep (i+1)) ((row i).slope/1000))

private def rowUpperTwo (i : ℕ) : ℚ :=
  (row i).high/1000 + intervalError (2*ep i) (2*ep (i+1)) ((row i).slope/1000)

private def rowUpperFour (i : ℕ) : ℚ :=
  (row i).highFour/1000 + intervalError (4*ep i) (4*ep (i+1)) ((row i).slopeFour/1000)

private def rowUpper (i : ℕ) : ℚ :=
  let s : ℚ := (row i).halfWeight/10000
  let r : ℚ := (row i).ratio/10000
  let B := r*rowUpperTwo i*rowUpperFour i-s*(rowLower i)^2
  max B (s*B)


private theorem expRecipBound_pos {a : ℚ} (ha : 0≤a) : 0<expRecipBound a := by
  unfold expRecipBound
  apply one_div_pos.mpr
  have hterm : ∀ j ∈ Finset.range 48, 0≤(((3141592/1000000:ℚ)*a)^j/(j.factorial:ℚ)) := by
    intro j _
    positivity
  have h₁ := Finset.single_le_sum hterm (show 0∈Finset.range 48 by simp)
  norm_num at h₁
  linarith

private theorem exp_neg_pi_le_expRecipBound {a : ℚ} (ha : 0≤a)
    {t : ℝ} (ht : (a:ℝ)≤t) : Real.exp (-Real.pi*t)≤(expRecipBound a:ℝ) := by
  let x : ℝ := (3141592/1000000:ℝ)*(a:ℝ)
  have haR : 0≤(a:ℝ) := by exact_mod_cast ha
  have hx : 0≤x := by dsimp [x]; positivity
  have hpi : (3141592/1000000:ℝ)≤Real.pi := by linarith [Real.pi_gt_d20]
  have hxt : x≤Real.pi*t := by
    unfold x
    exact mul_le_mul hpi ht haR Real.pi_pos.le
  have hsum := Real.sum_le_exp_of_nonneg hx 48
  have hsum' : (0:ℝ)<∑ j∈Finset.range 48,x^j/(j.factorial:ℝ) := by
    have hh := Finset.single_le_sum
      (fun j (_ : j∈Finset.range 48) => show (0:ℝ)≤x^j/(j.factorial:ℝ) by positivity)
      (show 0∈Finset.range 48 by simp)
    norm_num at hh
    linarith
  have h := one_div_le_one_div_of_le hsum' (hsum.trans (Real.exp_le_exp.mpr hxt))
  simpa [expRecipBound,x,Real.exp_neg,one_div, mul_comm] using h

private theorem cosh_ratio_sharp {x q : ℝ} (hq : 0≤q)
    (he : Real.exp (-x)≤q) : Real.cosh x / Real.cosh (2*x)≤q*(1+q^2) := by
  let e := Real.exp (-x)
  have he0 : 0<e := Real.exp_pos _
  have heq : Real.cosh x/Real.cosh (2*x)=e*(1+e^2)/(1+e^4) := by
    rw [Real.cosh_eq,Real.cosh_eq,show -(2*x)=2*(-x) by ring,
      two_mul x,two_mul (-x),Real.exp_add,Real.exp_add]
    unfold e
    rw [Real.exp_neg]
    field_simp [Real.exp_ne_zero]
    <;> ring
  rw [heq]
  apply (div_le_self (by positivity) (by linarith [pow_nonneg he0.le 4] : 1≤1+e^4)).trans
  apply mul_le_mul he
  · gcongr
  · positivity
  · exact hq

private theorem qNormSq_lower {z : QPlane} {l : ℚ} (hl : 0≤l)
    (h : l^2≤qNormSq z) : (l:ℝ)≤‖qval z‖ := by
  apply (sq_le_sq₀ (by exact_mod_cast hl) (norm_nonneg _)).mp
  rw [qval_normSq]
  exact_mod_cast h

private theorem qNormSq_upper {z : QPlane} {u : ℚ} (hu : 0≤u)
    (h : qNormSq z≤u^2) : ‖qval z‖≤(u:ℝ) := by
  apply (sq_le_sq₀ (norm_nonneg _) (by exact_mod_cast hu)).mp
  rw [qval_normSq]
  exact_mod_cast h

private theorem row_pointwise {i κ : ℕ} (hi : rowOK i) (hκ : 2≤κ)
    {t : ℝ} (ht : (ep i:ℝ)≤t) (ht' : t≤(ep (i+1):ℝ)) :
    normalizedSquareResidue κ t≤(rowUpper i:ℝ) := by
  let a := ep i
  let b := ep (i+1)
  let z := row i
  let s : ℚ := z.halfWeight/10000
  let r : ℚ := z.ratio/10000
  let q := expRecipBound a
  let c := (a+b)/2
  let E₂ := intervalError (2*a) (2*b) (z.slope/1000)
  let E₄ := intervalError (4*a) (4*b) (z.slopeFour/1000)
  obtain ⟨ha,hab,hb,hw,hlo,hup,hd,hv,he,hs,hr⟩ := hi
  have ha0 : 0<a := by linarith
  have haR : 0<(a:ℝ) := by exact_mod_cast ha0
  have hbR : (a:ℝ)≤b := by exact_mod_cast hab.le
  have ht0 : 0<t := haR.trans_le ht
  have hq : 0<q := expRecipBound_pos ha0.le
  have hqR : 0<(q:ℝ) := by exact_mod_cast hq
  have hdist₂ : ‖riemannZeta (1+I*((2*t:ℝ):ℂ))-qval (qZeta (2*c))‖≤(E₂:ℝ) := by
    have hh := intervalZeta_distance (a:=2*a) (b:=2*b) (d:=z.slope/1000)
      (by linarith) (by linarith) (by linarith) (by linarith) (by positivity)
    rw [show (2*a+2*b)/2=2*c by unfold c; ring] at hh
    exact hh hd (by push_cast; linarith) (by push_cast; linarith)
  have hdist₄ : ‖riemannZeta (1+I*((4*t:ℝ):ℂ))-qval (qZeta (4*c))‖≤(E₄:ℝ) := by
    have hh := intervalZeta_distance (a:=4*a) (b:=4*b) (d:=z.slopeFour/1000)
      (by linarith) (by linarith) (by linarith) (by linarith) (by positivity)
    rw [show (4*a+4*b)/2=4*c by unfold c; ring] at hh
    exact hh he (by push_cast; linarith) (by push_cast; linarith)
  have hl := qNormSq_lower (by positivity : 0≤(z.low/1000:ℚ)) hlo
  have hu := qNormSq_upper (by positivity : 0≤(z.high/1000:ℚ)) hup
  have hv' := qNormSq_upper (by positivity : 0≤(z.highFour/1000:ℚ)) hv
  push_cast at hl hu hv'
  change (z.low:ℝ)/1000≤‖qval (qZeta (2*c))‖ at hl
  change ‖qval (qZeta (2*c))‖≤(z.high:ℝ)/1000 at hu
  change ‖qval (qZeta (4*c))‖≤(z.highFour:ℝ)/1000 at hv'
  have hN₂ := norm_sub_norm_le (riemannZeta (1+I*((2*t:ℝ):ℂ))) (qval (qZeta (2*c)))
  have hN₂' := norm_sub_norm_le (qval (qZeta (2*c))) (riemannZeta (1+I*((2*t:ℝ):ℂ)))
  rw [norm_sub_rev] at hN₂'
  have hN₄ := norm_sub_norm_le (riemannZeta (1+I*((4*t:ℝ):ℂ))) (qval (qZeta (4*c)))
  have hL : (rowLower i:ℝ)≤‖riemannZeta (1+I*((2*t:ℝ):ℂ))‖ := by
    change ((max 0 (z.low/1000-E₂):ℚ):ℝ)≤_
    push_cast
    push_cast at hdist₂ hN₂'
    exact max_le (norm_nonneg _) (by linarith)
  have hU : ‖riemannZeta (1+I*((2*t:ℝ):ℂ))‖≤(rowUpperTwo i:ℝ) := by
    change _≤((z.high/1000+E₂:ℚ):ℝ)
    push_cast
    push_cast at hdist₂ hN₂
    linarith
  have hV : ‖riemannZeta (1+I*((4*t:ℝ):ℂ))‖≤(rowUpperFour i:ℝ) := by
    change _≤((z.highFour/1000+E₄:ℚ):ℝ)
    push_cast
    push_cast at hdist₄ hN₄
    linarith
  have hrR : 4*(1+16*t^2)/(1+4*t^2)*
      (Real.cosh (Real.pi*t)/Real.cosh (2*(Real.pi*t)))≤(r:ℝ)^2 := by
    have h₁ := pow_le_pow_left₀ haR.le ht 2
    have h₂ := pow_le_pow_left₀ ht0.le ht' 2
    have hn : 4*(1+16*t^2)≤4*(1+16*(b:ℝ)^2) := by linarith
    have hd' : 1+4*(a:ℝ)^2≤1+4*t^2 := by linarith
    have hfrac : 4*(1+16*t^2)/(1+4*t^2)≤4*(1+16*(b:ℝ)^2)/(1+4*(a:ℝ)^2) :=
      (div_le_div_of_nonneg_right hn (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hd')
    have hExp := exp_neg_pi_le_expRecipBound ha0.le ht
    rw [neg_mul] at hExp
    have hcosh := cosh_ratio_sharp (x:=Real.pi*t) hqR.le hExp
    have h := mul_le_mul hfrac hcosh (by positivity) (by positivity)
    calc
      _ ≤ 4*(1+16*(b:ℝ)^2)/(1+4*(a:ℝ)^2)*((q:ℝ)*(1+(q:ℝ)^2)) := h
      _ ≤ (r:ℝ)^2 := by
        have h : ((4*(1+16*b^2)/(1+4*a^2)*q*(1+q^2):ℚ):ℝ)≤(r:ℝ)^2 := by exact_mod_cast hr
        push_cast at h
        linarith
  have hsR : (s:ℝ)^2*(1+4*(b:ℝ)^2/9)≤1 := by
    have h : ((s^2*(1+4*b^2/9):ℚ):ℝ)≤((1:ℚ):ℝ) := by exact_mod_cast hs
    push_cast at h
    exact h
  have h := normalizedSquareResidue_interval hκ ht0 ht'
    (s:=(s:ℝ)) (r:=(r:ℝ)) (L:=(rowLower i:ℝ))
    (U:=(rowUpperTwo i:ℝ)) (V:=(rowUpperFour i:ℝ))
    (by positivity) hsR (by positivity) hrR
    (by unfold rowLower; push_cast; exact le_max_left _ _) hL hU hV
  unfold rowUpper
  push_cast
  simpa [s,r,z,Rat.cast_div] using h

/-- Every local rational enclosure used by the compact integral is checked
by kernel reduction, independently of the procedure which selected the
rational interval endpoints and bounds. -/
private theorem row_checked_000 : rowOK 0 := by decide +kernel
private theorem row_checked_001 : rowOK 1 := by decide +kernel
private theorem row_checked_002 : rowOK 2 := by decide +kernel
private theorem row_checked_003 : rowOK 3 := by decide +kernel
private theorem row_checked_004 : rowOK 4 := by decide +kernel
private theorem row_checked_005 : rowOK 5 := by decide +kernel
private theorem row_checked_006 : rowOK 6 := by decide +kernel
private theorem row_checked_007 : rowOK 7 := by decide +kernel
private theorem row_checked_008 : rowOK 8 := by decide +kernel
private theorem row_checked_009 : rowOK 9 := by decide +kernel
private theorem row_checked_010 : rowOK 10 := by decide +kernel
private theorem row_checked_011 : rowOK 11 := by decide +kernel
private theorem row_checked_012 : rowOK 12 := by decide +kernel
private theorem row_checked_013 : rowOK 13 := by decide +kernel
private theorem row_checked_014 : rowOK 14 := by decide +kernel
private theorem row_checked_015 : rowOK 15 := by decide +kernel
private theorem row_checked_016 : rowOK 16 := by decide +kernel
private theorem row_checked_017 : rowOK 17 := by decide +kernel
private theorem row_checked_018 : rowOK 18 := by decide +kernel
private theorem row_checked_019 : rowOK 19 := by decide +kernel
private theorem row_checked_020 : rowOK 20 := by decide +kernel
private theorem row_checked_021 : rowOK 21 := by decide +kernel
private theorem row_checked_022 : rowOK 22 := by decide +kernel
private theorem row_checked_023 : rowOK 23 := by decide +kernel
private theorem row_checked_024 : rowOK 24 := by decide +kernel
private theorem row_checked_025 : rowOK 25 := by decide +kernel
private theorem row_checked_026 : rowOK 26 := by decide +kernel
private theorem row_checked_027 : rowOK 27 := by decide +kernel
private theorem row_checked_028 : rowOK 28 := by decide +kernel
private theorem row_checked_029 : rowOK 29 := by decide +kernel
private theorem row_checked_030 : rowOK 30 := by decide +kernel
private theorem row_checked_031 : rowOK 31 := by decide +kernel
private theorem row_checked_032 : rowOK 32 := by decide +kernel
private theorem row_checked_033 : rowOK 33 := by decide +kernel
private theorem row_checked_034 : rowOK 34 := by decide +kernel
private theorem row_checked_035 : rowOK 35 := by decide +kernel
private theorem row_checked_036 : rowOK 36 := by decide +kernel
private theorem row_checked_037 : rowOK 37 := by decide +kernel
private theorem row_checked_038 : rowOK 38 := by decide +kernel
private theorem row_checked_039 : rowOK 39 := by decide +kernel
private theorem row_checked_040 : rowOK 40 := by decide +kernel
private theorem row_checked_041 : rowOK 41 := by decide +kernel
private theorem row_checked_042 : rowOK 42 := by decide +kernel
private theorem row_checked_043 : rowOK 43 := by decide +kernel
private theorem row_checked_044 : rowOK 44 := by decide +kernel
private theorem row_checked_045 : rowOK 45 := by decide +kernel
private theorem row_checked_046 : rowOK 46 := by decide +kernel
private theorem row_checked_047 : rowOK 47 := by decide +kernel
private theorem row_checked_048 : rowOK 48 := by decide +kernel
private theorem row_checked_049 : rowOK 49 := by decide +kernel
private theorem row_checked_050 : rowOK 50 := by decide +kernel
private theorem row_checked_051 : rowOK 51 := by decide +kernel
private theorem row_checked_052 : rowOK 52 := by decide +kernel
private theorem row_checked_053 : rowOK 53 := by decide +kernel
private theorem row_checked_054 : rowOK 54 := by decide +kernel
private theorem row_checked_055 : rowOK 55 := by decide +kernel
private theorem row_checked_056 : rowOK 56 := by decide +kernel
private theorem row_checked_057 : rowOK 57 := by decide +kernel
private theorem row_checked_058 : rowOK 58 := by decide +kernel
private theorem row_checked_059 : rowOK 59 := by decide +kernel
private theorem row_checked_060 : rowOK 60 := by decide +kernel
private theorem row_checked_061 : rowOK 61 := by decide +kernel
private theorem row_checked_062 : rowOK 62 := by decide +kernel
private theorem row_checked_063 : rowOK 63 := by decide +kernel
private theorem row_checked_064 : rowOK 64 := by decide +kernel
private theorem row_checked_065 : rowOK 65 := by decide +kernel
private theorem row_checked_066 : rowOK 66 := by decide +kernel
private theorem row_checked_067 : rowOK 67 := by decide +kernel
private theorem row_checked_068 : rowOK 68 := by decide +kernel
private theorem row_checked_069 : rowOK 69 := by decide +kernel
private theorem row_checked_070 : rowOK 70 := by decide +kernel
private theorem row_checked_071 : rowOK 71 := by decide +kernel
private theorem row_checked_072 : rowOK 72 := by decide +kernel
private theorem row_checked_073 : rowOK 73 := by decide +kernel
private theorem row_checked_074 : rowOK 74 := by decide +kernel
private theorem row_checked_075 : rowOK 75 := by decide +kernel
private theorem row_checked_076 : rowOK 76 := by decide +kernel
private theorem row_checked_077 : rowOK 77 := by decide +kernel
private theorem row_checked_078 : rowOK 78 := by decide +kernel
private theorem row_checked_079 : rowOK 79 := by decide +kernel
private theorem row_checked_080 : rowOK 80 := by decide +kernel
private theorem row_checked_081 : rowOK 81 := by decide +kernel
private theorem row_checked_082 : rowOK 82 := by decide +kernel
private theorem row_checked_083 : rowOK 83 := by decide +kernel
private theorem row_checked_084 : rowOK 84 := by decide +kernel
private theorem row_checked_085 : rowOK 85 := by decide +kernel
private theorem row_checked_086 : rowOK 86 := by decide +kernel
private theorem row_checked_087 : rowOK 87 := by decide +kernel
private theorem row_checked_088 : rowOK 88 := by decide +kernel
private theorem row_checked_089 : rowOK 89 := by decide +kernel
private theorem row_checked_090 : rowOK 90 := by decide +kernel
private theorem row_checked_091 : rowOK 91 := by decide +kernel
private theorem row_checked_092 : rowOK 92 := by decide +kernel
private theorem row_checked_093 : rowOK 93 := by decide +kernel
private theorem row_checked_094 : rowOK 94 := by decide +kernel
private theorem row_checked_095 : rowOK 95 := by decide +kernel
private theorem row_checked_096 : rowOK 96 := by decide +kernel
private theorem row_checked_097 : rowOK 97 := by decide +kernel
private theorem row_checked_098 : rowOK 98 := by decide +kernel
private theorem row_checked_099 : rowOK 99 := by decide +kernel
private theorem row_checked_100 : rowOK 100 := by decide +kernel
private theorem row_checked_101 : rowOK 101 := by decide +kernel
private theorem row_checked_102 : rowOK 102 := by decide +kernel
private theorem row_checked_103 : rowOK 103 := by decide +kernel
private theorem row_checked_104 : rowOK 104 := by decide +kernel
private theorem row_checked_105 : rowOK 105 := by decide +kernel
private theorem row_checked_106 : rowOK 106 := by decide +kernel
private theorem row_checked_107 : rowOK 107 := by decide +kernel
private theorem row_checked_108 : rowOK 108 := by decide +kernel
private theorem row_checked_109 : rowOK 109 := by decide +kernel
private theorem row_checked_110 : rowOK 110 := by decide +kernel
private theorem row_checked_111 : rowOK 111 := by decide +kernel
private theorem row_checked_112 : rowOK 112 := by decide +kernel
private theorem row_checked_113 : rowOK 113 := by decide +kernel
private theorem row_checked_114 : rowOK 114 := by decide +kernel
private theorem row_checked_115 : rowOK 115 := by decide +kernel
private theorem row_checked_116 : rowOK 116 := by decide +kernel
private theorem row_checked_117 : rowOK 117 := by decide +kernel
private theorem row_checked_118 : rowOK 118 := by decide +kernel
private theorem row_checked_119 : rowOK 119 := by decide +kernel
private theorem row_checked_120 : rowOK 120 := by decide +kernel
private theorem row_checked_121 : rowOK 121 := by decide +kernel
private theorem row_checked_122 : rowOK 122 := by decide +kernel
private theorem row_checked_123 : rowOK 123 := by decide +kernel
private theorem row_checked_124 : rowOK 124 := by decide +kernel
private theorem row_checked_125 : rowOK 125 := by decide +kernel
private theorem row_checked_126 : rowOK 126 := by decide +kernel
private theorem row_checked_127 : rowOK 127 := by decide +kernel
private theorem row_checked_128 : rowOK 128 := by decide +kernel
private theorem row_checked_129 : rowOK 129 := by decide +kernel
private theorem row_checked_130 : rowOK 130 := by decide +kernel
private theorem row_checked_131 : rowOK 131 := by decide +kernel
private theorem row_checked_132 : rowOK 132 := by decide +kernel
private theorem row_checked_133 : rowOK 133 := by decide +kernel
private theorem row_checked_134 : rowOK 134 := by decide +kernel
private theorem row_checked_135 : rowOK 135 := by decide +kernel
private theorem row_checked_136 : rowOK 136 := by decide +kernel
private theorem row_checked_137 : rowOK 137 := by decide +kernel
private theorem row_checked_138 : rowOK 138 := by decide +kernel
private theorem row_checked_139 : rowOK 139 := by decide +kernel
private theorem row_checked_140 : rowOK 140 := by decide +kernel
private theorem row_checked_141 : rowOK 141 := by decide +kernel
private theorem row_checked_142 : rowOK 142 := by decide +kernel
private theorem row_checked_143 : rowOK 143 := by decide +kernel
private theorem row_checked_144 : rowOK 144 := by decide +kernel
private theorem row_checked_145 : rowOK 145 := by decide +kernel
private theorem row_checked_146 : rowOK 146 := by decide +kernel
private theorem row_checked_147 : rowOK 147 := by decide +kernel
private theorem row_checked_148 : rowOK 148 := by decide +kernel
private theorem row_checked_149 : rowOK 149 := by decide +kernel
private theorem row_checked_150 : rowOK 150 := by decide +kernel
private theorem row_checked_151 : rowOK 151 := by decide +kernel
private theorem row_checked_152 : rowOK 152 := by decide +kernel
private theorem row_checked_153 : rowOK 153 := by decide +kernel
private theorem row_checked_154 : rowOK 154 := by decide +kernel
private theorem row_checked_155 : rowOK 155 := by decide +kernel
private theorem row_checked_156 : rowOK 156 := by decide +kernel
private theorem row_checked_157 : rowOK 157 := by decide +kernel
private theorem row_checked_158 : rowOK 158 := by decide +kernel
private theorem row_checked_159 : rowOK 159 := by decide +kernel
private theorem row_checked_160 : rowOK 160 := by decide +kernel
private theorem row_checked_161 : rowOK 161 := by decide +kernel
private theorem row_checked_162 : rowOK 162 := by decide +kernel
private theorem row_checked_163 : rowOK 163 := by decide +kernel
private theorem row_checked_164 : rowOK 164 := by decide +kernel
private theorem row_checked_165 : rowOK 165 := by decide +kernel
private theorem row_checked_166 : rowOK 166 := by decide +kernel
private theorem row_checked_167 : rowOK 167 := by decide +kernel
private theorem row_checked_168 : rowOK 168 := by decide +kernel
private theorem row_checked_169 : rowOK 169 := by decide +kernel
private theorem row_checked_170 : rowOK 170 := by decide +kernel
private theorem row_checked_171 : rowOK 171 := by decide +kernel
private theorem row_checked_172 : rowOK 172 := by decide +kernel
private theorem row_checked_173 : rowOK 173 := by decide +kernel
private theorem row_checked_174 : rowOK 174 := by decide +kernel
private theorem row_checked_175 : rowOK 175 := by decide +kernel
private theorem row_checked_176 : rowOK 176 := by decide +kernel
private theorem row_checked_177 : rowOK 177 := by decide +kernel
private theorem row_checked_178 : rowOK 178 := by decide +kernel
private theorem row_checked_179 : rowOK 179 := by decide +kernel
private theorem row_checked_180 : rowOK 180 := by decide +kernel
private theorem row_checked_181 : rowOK 181 := by decide +kernel
private theorem row_checked_182 : rowOK 182 := by decide +kernel
private theorem row_checked_183 : rowOK 183 := by decide +kernel
private theorem row_checked_184 : rowOK 184 := by decide +kernel
private theorem row_checked_185 : rowOK 185 := by decide +kernel
private theorem row_checked_186 : rowOK 186 := by decide +kernel
private theorem row_checked_187 : rowOK 187 := by decide +kernel
private theorem row_checked_188 : rowOK 188 := by decide +kernel
private theorem row_checked_189 : rowOK 189 := by decide +kernel
private theorem row_checked_190 : rowOK 190 := by decide +kernel
private theorem row_checked_191 : rowOK 191 := by decide +kernel
private theorem row_checked_192 : rowOK 192 := by decide +kernel
private theorem row_checked_193 : rowOK 193 := by decide +kernel
private theorem row_checked_194 : rowOK 194 := by decide +kernel

private theorem all_rowOK (i : ℕ) (hi : i<195) : rowOK i := by
  interval_cases i
  · exact row_checked_000
  · exact row_checked_001
  · exact row_checked_002
  · exact row_checked_003
  · exact row_checked_004
  · exact row_checked_005
  · exact row_checked_006
  · exact row_checked_007
  · exact row_checked_008
  · exact row_checked_009
  · exact row_checked_010
  · exact row_checked_011
  · exact row_checked_012
  · exact row_checked_013
  · exact row_checked_014
  · exact row_checked_015
  · exact row_checked_016
  · exact row_checked_017
  · exact row_checked_018
  · exact row_checked_019
  · exact row_checked_020
  · exact row_checked_021
  · exact row_checked_022
  · exact row_checked_023
  · exact row_checked_024
  · exact row_checked_025
  · exact row_checked_026
  · exact row_checked_027
  · exact row_checked_028
  · exact row_checked_029
  · exact row_checked_030
  · exact row_checked_031
  · exact row_checked_032
  · exact row_checked_033
  · exact row_checked_034
  · exact row_checked_035
  · exact row_checked_036
  · exact row_checked_037
  · exact row_checked_038
  · exact row_checked_039
  · exact row_checked_040
  · exact row_checked_041
  · exact row_checked_042
  · exact row_checked_043
  · exact row_checked_044
  · exact row_checked_045
  · exact row_checked_046
  · exact row_checked_047
  · exact row_checked_048
  · exact row_checked_049
  · exact row_checked_050
  · exact row_checked_051
  · exact row_checked_052
  · exact row_checked_053
  · exact row_checked_054
  · exact row_checked_055
  · exact row_checked_056
  · exact row_checked_057
  · exact row_checked_058
  · exact row_checked_059
  · exact row_checked_060
  · exact row_checked_061
  · exact row_checked_062
  · exact row_checked_063
  · exact row_checked_064
  · exact row_checked_065
  · exact row_checked_066
  · exact row_checked_067
  · exact row_checked_068
  · exact row_checked_069
  · exact row_checked_070
  · exact row_checked_071
  · exact row_checked_072
  · exact row_checked_073
  · exact row_checked_074
  · exact row_checked_075
  · exact row_checked_076
  · exact row_checked_077
  · exact row_checked_078
  · exact row_checked_079
  · exact row_checked_080
  · exact row_checked_081
  · exact row_checked_082
  · exact row_checked_083
  · exact row_checked_084
  · exact row_checked_085
  · exact row_checked_086
  · exact row_checked_087
  · exact row_checked_088
  · exact row_checked_089
  · exact row_checked_090
  · exact row_checked_091
  · exact row_checked_092
  · exact row_checked_093
  · exact row_checked_094
  · exact row_checked_095
  · exact row_checked_096
  · exact row_checked_097
  · exact row_checked_098
  · exact row_checked_099
  · exact row_checked_100
  · exact row_checked_101
  · exact row_checked_102
  · exact row_checked_103
  · exact row_checked_104
  · exact row_checked_105
  · exact row_checked_106
  · exact row_checked_107
  · exact row_checked_108
  · exact row_checked_109
  · exact row_checked_110
  · exact row_checked_111
  · exact row_checked_112
  · exact row_checked_113
  · exact row_checked_114
  · exact row_checked_115
  · exact row_checked_116
  · exact row_checked_117
  · exact row_checked_118
  · exact row_checked_119
  · exact row_checked_120
  · exact row_checked_121
  · exact row_checked_122
  · exact row_checked_123
  · exact row_checked_124
  · exact row_checked_125
  · exact row_checked_126
  · exact row_checked_127
  · exact row_checked_128
  · exact row_checked_129
  · exact row_checked_130
  · exact row_checked_131
  · exact row_checked_132
  · exact row_checked_133
  · exact row_checked_134
  · exact row_checked_135
  · exact row_checked_136
  · exact row_checked_137
  · exact row_checked_138
  · exact row_checked_139
  · exact row_checked_140
  · exact row_checked_141
  · exact row_checked_142
  · exact row_checked_143
  · exact row_checked_144
  · exact row_checked_145
  · exact row_checked_146
  · exact row_checked_147
  · exact row_checked_148
  · exact row_checked_149
  · exact row_checked_150
  · exact row_checked_151
  · exact row_checked_152
  · exact row_checked_153
  · exact row_checked_154
  · exact row_checked_155
  · exact row_checked_156
  · exact row_checked_157
  · exact row_checked_158
  · exact row_checked_159
  · exact row_checked_160
  · exact row_checked_161
  · exact row_checked_162
  · exact row_checked_163
  · exact row_checked_164
  · exact row_checked_165
  · exact row_checked_166
  · exact row_checked_167
  · exact row_checked_168
  · exact row_checked_169
  · exact row_checked_170
  · exact row_checked_171
  · exact row_checked_172
  · exact row_checked_173
  · exact row_checked_174
  · exact row_checked_175
  · exact row_checked_176
  · exact row_checked_177
  · exact row_checked_178
  · exact row_checked_179
  · exact row_checked_180
  · exact row_checked_181
  · exact row_checked_182
  · exact row_checked_183
  · exact row_checked_184
  · exact row_checked_185
  · exact row_checked_186
  · exact row_checked_187
  · exact row_checked_188
  · exact row_checked_189
  · exact row_checked_190
  · exact row_checked_191
  · exact row_checked_192
  · exact row_checked_193
  · exact row_checked_194

private theorem compact_rational_sum :
    (∑ i∈Finset.range 195, (ep (i+1)-ep i)*rowUpper i) < -3/8 := by decide +kernel

private theorem normalizedSquareResidue_integrable {κ : ℕ} (hκ : 2≤κ) :
    Integrable (normalizedSquareResidue κ) := by
  obtain ⟨Cnear,hCnear,hnear⟩ := exists_unitEvenKernel_global_bound hκ
  obtain ⟨Cfar,hCfar,hfar⟩ := exists_unitEvenKernel_far_bound hκ
  let C := max Cnear Cfar
  have hC : 0<C := hCnear.trans_le (le_max_left _ _)
  have hnear' (t : ℝ) : |unitEvenKernel κ t| ≤ C*t^2 := by
    calc |unitEvenKernel κ t| ≤ Cnear*t^2/(1+t^4) := hnear t
      _ ≤ Cnear*t^2 := div_le_self (by positivity) (by nlinarith [sq_nonneg (t^2)])
      _ ≤ C*t^2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  have hfar' (t : ℝ) : |unitEvenKernel κ t| ≤ C/(1+t^2) :=
    (hfar t).trans (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))
  have hi := (tendsto_verticalMellin_subleading_two
    (continuous_unitEvenKernel hκ) hC hnear' hfar').1.const_mul ((κ:ℝ)-1/2)
  rw [show normalizedSquareResidue κ = (fun t : ℝ => ((κ:ℝ)-1/2)*(unitEvenKernel κ t *
      ‖riemannZeta (1+I*((2*t:ℝ):ℂ))‖^2)) by funext t; unfold normalizedSquareResidue; ring]
  exact hi

private theorem normalizedSquareResidue_even (κ : ℕ) (t : ℝ) :
    normalizedSquareResidue κ (-t)=normalizedSquareResidue κ t := by
  have hc : I*((-t:ℝ):ℂ)=conj (I*(t:ℂ)) := by
    simp [Complex.conj_I,map_mul]
  have hZ : 1+I*((2*(-t):ℝ):ℂ)=conj (1+I*((2*t:ℝ):ℂ)) := by
    rw [map_add,map_one,map_mul,conj_I,conj_ofReal]
    push_cast
    ring
  unfold normalizedSquareResidue unitEvenKernel
  rw [hc,E_unit_conj,Complex.conj_re,hZ,riemannZeta_conj,norm_conj,neg_sq]

private theorem compact_integral_bound {κ : ℕ} (hκ : 2≤κ) :
    (∫ t in (1/4:ℝ)..8, normalizedSquareResidue κ t)< -3/8 := by
  have hi := normalizedSquareResidue_integrable hκ
  have hsingle (i : ℕ) (hi' : i<195) :
      (∫ t in (ep i:ℝ)..(ep (i+1):ℝ), normalizedSquareResidue κ t)≤
        (((ep (i+1)-ep i)*rowUpper i:ℚ):ℝ) := by
    have hrow := all_rowOK i hi'
    have hab : ep i<ep (i+1) := hrow.2.1
    have habR : (ep i:ℝ)≤(ep (i+1):ℝ) := by exact_mod_cast hab.le
    have h := intervalIntegral.integral_mono_on habR (hi.intervalIntegrable)
      (intervalIntegrable_const (c:=(rowUpper i:ℝ)))
      (fun t ht => row_pointwise hrow hκ ht.1 ht.2)
    rw [intervalIntegral.integral_const,smul_eq_mul] at h
    push_cast
    exact h
  have hs := Finset.sum_le_sum (fun i (hi' : i∈Finset.range 195) => hsingle i (Finset.mem_range.mp hi'))
  rw [intervalIntegral.sum_integral_adjacent_intervals (fun _ _ => hi.intervalIntegrable)] at hs
  have h₀ : (ep 0:ℝ)=1/4 := by norm_num [ep]
  have h₁ : (ep 195:ℝ)=8 := by norm_num [ep]
  rw [h₀,h₁] at hs
  have hq : (((∑ i∈Finset.range 195, (ep (i+1)-ep i)*rowUpper i:ℚ):ℝ)) < (-3/8:ℝ) := by
    have h : (((∑ i∈Finset.range 195,(ep (i+1)-ep i)*rowUpper i:ℚ):ℝ)) < ((-3/8:ℚ):ℝ) := by
      exact_mod_cast compact_rational_sum
    simpa using h
  push_cast at hs hq
  exact hs.trans_lt hq

/-- The residual degree-two pole has strictly negative coefficient for every
holomorphic discrete-series weight in the stated problem. All three
intervals of the positive half-line, plus its reflected half, are included. -/
theorem unit_square_residue_neg (κ : ℕ) (hκ : 2≤κ) :
    (∫ t : ℝ, unitEvenKernel κ t *
      ‖riemannZeta (1+I*((2*t:ℝ):ℂ))‖^2)<0 := by
  let f := normalizedSquareResidue κ
  have hi : Integrable f := normalizedSquareResidue_integrable hκ
  have hnear : (∫ t in (0:ℝ)..(1/4), f t)≤7/24 := by
    have h := intervalIntegral.integral_mono_on_of_le_Ioo
      (by norm_num : (0:ℝ)≤1/4) (hi.intervalIntegrable)
      (intervalIntegrable_const (c:=(7/6:ℝ)))
      (fun t ht => normalizedSquareResidue_near hκ ht.1 ht.2.le)
    rw [intervalIntegral.integral_const,smul_eq_mul] at h
    norm_num at h
    exact h
  have hcompact : (∫ t in (1/4:ℝ)..8, f t)< -3/8 := compact_integral_bound hκ
  have htail : (∫ t in Ioi (8:ℝ), f t)<1/25 := by
    have ha : 0<(κ:ℝ)-1/2 := by
      have h : (2:ℝ)≤(κ:ℝ) := by exact_mod_cast hκ
      linarith
    apply lt_of_le_of_lt _ tail_majorant_integrable_and_small.2
    refine setIntegral_mono_on hi.integrableOn tail_majorant_integrable_and_small.1 measurableSet_Ioi ?_
    intro t ht
    have h := weighted_E_unit_tail_pointwise hκ ht.le
    refine le_trans ?_ h
    unfold f normalizedSquareResidue unitEvenKernel
    have hK : (E_unit κ (I*(t:ℂ))).re-((κ:ℝ)-1/2)/(((κ:ℝ)-1/2)^2+t^2)≤
        ‖E_unit κ (I*(t:ℂ))‖ :=
      (sub_le_self _ (by positivity)).trans (Complex.re_le_norm _)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hK ha.le) (sq_nonneg _)
  have h₁ := intervalIntegral.integral_Ioi_sub_Ioi (a:=(0:ℝ)) (b:=(1/4:ℝ)) hi.integrableOn (by norm_num)
  have h₂ := intervalIntegral.integral_Ioi_sub_Ioi (a:=(1/4:ℝ)) (b:=(8:ℝ)) hi.integrableOn (by norm_num)
  have hpos : (∫ t in Ioi (0:ℝ), f t)<0 := by linarith
  have hneg : (∫ t in Iic (0:ℝ), f t) = (∫ t in Ioi (0:ℝ), f t) := by
    have h := integral_comp_neg_Iic 0 f
    simp only [neg_zero] at h
    simpa only [f,normalizedSquareResidue_even] using h
  have hsum := integral_add_compl (s:=Iic (0:ℝ)) measurableSet_Iic hi
  rw [compl_Iic,hneg] at hsum
  have hall : (∫ t : ℝ, f t)<0 := by linarith
  unfold f normalizedSquareResidue at hall
  simp_rw [mul_assoc] at hall
  rw [integral_const_mul] at hall
  have ha : 0<(κ:ℝ)-1/2 := by
    have h : (2:ℝ)≤(κ:ℝ) := by exact_mod_cast hκ
    linarith
  exact neg_of_mul_neg_right hall ha.le

end

end TruthMines.Results.BeyondEndoscopySymPower
