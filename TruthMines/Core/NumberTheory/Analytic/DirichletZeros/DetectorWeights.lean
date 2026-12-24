module

public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.HighDerivatives
public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.MangoldtMoments
public import Mathlib.NumberTheory.DirichletCharacter.Bounds

/-!
# The actual high-moment Dirichlet coefficients

The Poisson-type normalized logarithmic weights permit absolute control of the small-n,
large-n and proper prime-power tails. These are the coefficients of the true normalized
derivative, and restricting them to prime support produces the polynomial to which the
pre-sifted large sieve applies.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Analytic

open Complex DirichletCharacter Filter
open scoped BigOperators LSeries.notation Classical

/-- The nonnegative normalized logarithmic moment. -/
noncomputable def densityPoissonWeight (k : ℕ) (v : ℝ) : ℝ :=
  Real.exp (-v) * v^k / k.factorial

theorem densityPoissonWeight_nonneg (k : ℕ) {v : ℝ} (hv : 0≤v) :
    0 ≤ densityPoissonWeight k v := by unfold densityPoissonWeight; positivity

theorem densityPoissonWeight_le_one (k : ℕ) {v : ℝ} (hv : 0≤v) :
    densityPoissonWeight k v ≤ 1 := by
  rw [densityPoissonWeight,mul_div_assoc]
  calc
    _ ≤ Real.exp (-v)*Real.exp v := mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp v hv k) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]

theorem densityPoissonWeight_le_small (k : ℕ) (hk : 0<k) {v : ℝ} (hv : 0≤v) :
    densityPoissonWeight k v ≤ (Real.exp 1*(v/k))^k := by
  have hkR : (0:ℝ)<k := by exact_mod_cast hk
  have hfac : (k.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  calc
    _ ≤ v^k/k.factorial := by
      rw [densityPoissonWeight,mul_div_assoc]
      exact mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.mpr (by linarith))
    _ = (v/(k:ℝ))^k * ((k:ℝ)^k/k.factorial) := by
      rw [div_pow]
      field_simp
    _ ≤ (v/(k:ℝ))^k * Real.exp k :=
      mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp (k:ℝ) hkR.le k) (by positivity)
    _ = _ := by rw [mul_pow,← Real.exp_nat_mul,mul_one,mul_comm]

theorem densityPoissonWeight_le_large (k : ℕ) {v : ℝ} (hv : 0≤v) :
    densityPoissonWeight k v ≤ 2^k*Real.exp (-v/2) := by
  calc
    _ = Real.exp (-v)*(2^k*((v/2)^k/k.factorial)) := by
      rw [densityPoissonWeight]
      have he : v^k = 2^k*(v/2)^k := by rw [← mul_pow]; congr 1; ring
      rw [he]
      ring
    _ ≤ Real.exp (-v)*(2^k*Real.exp (v/2)) := by
      gcongr
      exact Real.pow_div_factorial_le_exp (v/2) (by positivity) k
    _ = _ := by rw [← mul_assoc,mul_comm (Real.exp (-v)),mul_assoc,← Real.exp_add,
      show -v+v/2 = -v/2 by ring]

/-- The actual positive coefficient after removal of the character and the ordinate phase. -/
noncomputable def densityWeight (η : ℝ) (k n : ℕ) : ℝ :=
  η*ArithmeticFunction.vonMangoldt n/(n:ℝ)*densityPoissonWeight k (η*Real.log n)

@[simp] theorem densityWeight_zero (η : ℝ) (k : ℕ) : densityWeight η k 0 = 0 := by
  simp [densityWeight]

theorem densityWeight_nonneg {η : ℝ} (hη : 0≤η) (k n : ℕ) :
    0≤densityWeight η k n := by
  unfold densityWeight
  exact mul_nonneg (div_nonneg (mul_nonneg hη ArithmeticFunction.vonMangoldt_nonneg) (by positivity))
    (densityPoissonWeight_nonneg k (mul_nonneg hη (Real.log_natCast_nonneg n)))

private theorem exp_neg_log_rpow {n : ℕ} (hn : n ≠ 0) (x : ℝ) :
    Real.exp (-x*Real.log n) = (n:ℝ)^(-x) := by
  rw [Real.rpow_def_of_pos (by exact_mod_cast Nat.pos_of_ne_zero hn)]
  congr 1
  ring

theorem densityWeight_eq_moment (η : ℝ) (k n : ℕ) :
    densityWeight η k n =
      η^(k+1)/k.factorial * ArithmeticFunction.vonMangoldt n*(Real.log n)^k*(n:ℝ)^(-(1+η)) := by
  by_cases hn : n=0
  · subst n; simp
  have hnR : (0:ℝ)<n := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [densityWeight,densityPoissonWeight,show -(η*Real.log n)= -η*Real.log n by ring,
    exp_neg_log_rpow hn,mul_pow,pow_succ,show -(1+η)=(-1:ℝ)+(-η) by ring,
    Real.rpow_add hnR,Real.rpow_neg_one]
  ring

private theorem logMul_iterate_apply (a : ℕ → ℂ) (k n : ℕ) :
    (LSeries.logMul^[k] a) n = (Complex.log n)^k*a n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',LSeries.logMul,ih,pow_succ]
    ring

private theorem densityTerm_eq {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (η t : ℝ) (k n : ℕ) :
    (η:ℂ)^(k+1)/(k.factorial:ℂ) *
      LSeries.term (LSeries.logMul^[k] (↗χ*↗ArithmeticFunction.vonMangoldt))
        (densityEvaluationPoint η t) n =
      (densityWeight η k n:ℂ)*χ (n:ZMod N)*(n:ℂ)^(-(t:ℂ)*I) := by
  by_cases hn : n=0
  · subst n; simp
  have hnC : (n:ℂ)≠0 := Nat.cast_ne_zero.mpr hn
  rw [LSeries.term_of_ne_zero hn,logMul_iterate_apply,densityEvaluationPoint]
  simp_rw [div_eq_mul_inv]
  rw [← Complex.cpow_neg,neg_add,Complex.cpow_add _ _ hnC]
  have hp : (n:ℂ)^(-((1+η:ℝ):ℂ)) = (((n:ℝ)^(-(1+η)):ℝ):ℂ) := by
    rw [Complex.ofReal_cpow (Nat.cast_nonneg n) (-(1+η))]
    simp
  rw [hp,← Complex.natCast_log,densityWeight_eq_moment]
  push_cast
  rw [show -(I*(t:ℂ))=-(t:ℂ)*I by ring]
  simp only [Pi.mul_apply]
  ring

/-- The actual normalized derivative equals its absolutely summable series of the
positive logarithmic moments times the character and ordinate phase. -/
theorem densityLogDerivative_eq_tsum {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (η t : ℝ) (hη : 0<η) (k : ℕ) :
    Summable (fun n : ℕ => (densityWeight η k n:ℂ)*χ (n:ZMod N)*(n:ℂ)^(-(t:ℂ)*I)) ∧
    densityLogDerivative χ η t k =
      -(∑' n : ℕ, (densityWeight η k n:ℂ)*χ (n:ZMod N)*(n:ℂ)^(-(t:ℂ)*I)) := by
  let a : ℕ → ℂ := ↗χ*↗ArithmeticFunction.vonMangoldt
  let s := densityEvaluationPoint η t
  have hs : 1 < s.re := by simp [s]; linarith
  have hab : LSeries.abscissaOfAbsConv a ≤ (1:ℝ) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
      (fun z hz => DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hz)
  have hsum : LSeriesSummable (LSeries.logMul^[k] a) s :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re (by
      rw [LSeries.abscissaOfAbsConv_logPowMul]
      exact hab.trans_lt (by exact_mod_cast hs))
  have hterm := densityTerm_eq χ η t k
  refine ⟨?_,?_⟩
  · exact (hsum.mul_left ((η:ℂ)^(k+1)/(k.factorial:ℂ))).congr hterm
  · rw [density_logDerivative_eq_LSeries χ η t hη k]
    unfold LSeries
    rw [← tsum_mul_left]
    congr 1
    exact tsum_congr hterm

theorem densityTerm_norm_le {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {η : ℝ} (hη : 0≤η) (t : ℝ) (k n : ℕ) :
    ‖(densityWeight η k n:ℂ)*χ (n:ZMod N)*(n:ℂ)^(-(t:ℂ)*I)‖ ≤ densityWeight η k n := by
  by_cases hn : n=0
  · subst n; simp
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (densityWeight_nonneg hη k n),
    ← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast Nat.pos_of_ne_zero hn)]
  simp only [Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    mul_zero,neg_zero,sub_zero,Real.rpow_zero,mul_one]
  exact mul_le_of_le_one_right (densityWeight_nonneg hη k n) (DirichletCharacter.norm_le_one χ _)

/-- The prime-supported coefficient for the pre-sifted hybrid large sieve. -/
noncomputable def densityPrimeCoeff (η X Y : ℝ) (k n : ℕ) : ℂ :=
  if n.Prime ∧ X<(n:ℝ) ∧ (n:ℝ)≤Y then (densityWeight η k n:ℂ) else 0

/-- The prime polynomial used for zero detection. -/
noncomputable def densityPrimePolynomial {N : ℕ} (χ : DirichletCharacter ℂ N)
    (η X Y t : ℝ) (k : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌈Y⌉₊, densityPrimeCoeff η X Y k n*χ (n:ZMod N)*(n:ℂ)^(-(t:ℂ)*I)

end TruthMines.Core.NumberTheory.Analytic
