/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.GaussianTiltedHermite

/-! # Gaussian polynomial integration by parts and exact Hermite orthogonality -/

@[expose] public section
set_option autoImplicit false
open Polynomial MeasureTheory ProbabilityTheory Complex Finset

open scoped BigOperators
noncomputable section
namespace TruthMines.Core.Probability.GaussianSpectral

theorem hermite_derivative_succ (n : ℕ) :
    derivative (hermite (n+1)) = C ((n:ℤ)+1) * hermite n := by
  induction n with
  | zero => simp [hermite_zero]
  | succ n ih =>
    rw [hermite_succ (n+1),derivative_sub,derivative_mul,derivative_X,one_mul,ih,derivative_C_mul]
    calc
      _ = hermite (n+1)+C ((n:ℤ)+1)*(X*hermite n-derivative (hermite n)) := by ring
      _ = C (((n+1:ℕ):ℤ)+1)*hermite (n+1) := by
        rw [← hermite_succ n]
        simp only [Nat.cast_succ,map_add,map_one]
        ring

theorem gaussianMoment (n : ℕ) :
    (∫ x : ℝ,(x:ℂ)^n ∂standardNormal)=(-Complex.I)^n*aeval (0:ℂ) (hermite n) := by
  simpa using gaussianTiltedMoment n 0

theorem gaussianMoment_step (n : ℕ) :
    (∫ x : ℝ,(x:ℂ)^(n+2) ∂standardNormal)=(n+1:ℂ)*(∫ x : ℝ,(x:ℂ)^n ∂standardNormal) := by
  rw [gaussianMoment,gaussianMoment,show n+2=n+1+1 by omega,
    hermite_succ (n+1),map_sub,map_mul,aeval_X,zero_mul,zero_sub,
    hermite_derivative_succ,map_mul,aeval_C]
  simp only [map_add,map_natCast,map_one]
  rw [show n+1+1=n+2 by omega,pow_add]
  norm_num [Complex.I_sq]
  ring

theorem integrable_gaussianPolynomial (p : ℂ[X]) :
    Integrable (fun x : ℝ=>p.eval (x:ℂ)) standardNormal := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [show (fun x : ℝ=>(p+q).eval (x:ℂ))=(fun x : ℝ=>p.eval (x:ℂ))+(fun x : ℝ=>q.eval (x:ℂ)) by funext x; simp [Pi.add_apply]]
    exact hp.add hq
  | monomial n c =>
    simpa [Polynomial.eval_monomial] using (integrable_gaussianTiltedMonomial n 0).const_mul c

def gaussianPolynomialExpectation : ℂ[X] →ₗ[ℂ] ℂ where
  toFun p:=∫ x : ℝ,p.eval (x:ℂ) ∂standardNormal
  map_add' p q:=by
    simp only [eval_add]
    exact integral_add (integrable_gaussianPolynomial p) (integrable_gaussianPolynomial q)
  map_smul' c p:=by simp [Algebra.smul_def,integral_const_mul]

theorem gaussianPolynomialExpectation_monomial (n : ℕ) (c : ℂ) :
    gaussianPolynomialExpectation (monomial n c)=c*∫ x : ℝ,(x:ℂ)^n ∂standardNormal := by
  change (∫ x : ℝ,(monomial n c).eval (x:ℂ) ∂standardNormal)=_
  simp [eval_monomial,integral_const_mul]

theorem gaussianPolynomial_stein (p : ℂ[X]) :
    gaussianPolynomialExpectation (X*p)=gaussianPolynomialExpectation (derivative p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [mul_add,hp,hq]
  | monomial n c =>
    rw [X,monomial_mul_monomial,one_mul,derivative_monomial]
    rw [gaussianPolynomialExpectation_monomial,gaussianPolynomialExpectation_monomial]
    cases n with
    | zero =>
      have hm := gaussianMoment 1
      simp at hm
      simp [hm]
    | succ n =>
      rw [show 1+(n+1)=n+2 by omega,gaussianMoment_step]
      simp
      ring

def complexHermite (n : ℕ) : ℂ[X] := (hermite n).map (Int.castRingHom ℂ)

theorem complexHermite_zero : complexHermite 0=1 := by simp [complexHermite,hermite_zero]

theorem complexHermite_succ (n : ℕ) :
    complexHermite (n+1)=X*complexHermite n-derivative (complexHermite n) := by
  simp [complexHermite,hermite_succ,derivative_map]

theorem complexHermite_derivative (n : ℕ) :
    derivative (complexHermite (n+1))=C ((n:ℂ)+1)*complexHermite n := by
  unfold complexHermite
  rw [derivative_map,hermite_derivative_succ,Polynomial.map_mul,map_C]
  simp

theorem complexHermite_mean (n : ℕ) :
    gaussianPolynomialExpectation (complexHermite (n+1))=0 := by
  rw [complexHermite_succ,map_sub,gaussianPolynomial_stein,sub_self]

theorem complexHermite_orthog_step (m n : ℕ) :
    gaussianPolynomialExpectation (complexHermite (m+1)*complexHermite n)=
      gaussianPolynomialExpectation (complexHermite m * derivative (complexHermite n)) := by
  rw [complexHermite_succ,sub_mul,map_sub,mul_assoc,gaussianPolynomial_stein,derivative_mul,map_add]
  ring

theorem complexHermite_orthogonal (m n : ℕ) :
    gaussianPolynomialExpectation (complexHermite m*complexHermite n)=if m=n then (m.factorial:ℂ) else 0 := by
  induction m generalizing n with
  | zero =>
    rw [complexHermite_zero,one_mul]
    cases n with
    | zero =>
      rw [complexHermite_zero]
      simp [gaussianPolynomialExpectation]
    | succ n => simp [complexHermite_mean]
  | succ m ih =>
    rw [complexHermite_orthog_step]
    cases n with
    | zero => simp [complexHermite_zero]
    | succ n =>
      rw [complexHermite_derivative,← mul_assoc,mul_comm (complexHermite m) (C ((n:ℂ)+1)),mul_assoc]
      rw [← Polynomial.smul_eq_C_mul]
      rw [map_smul,ih]
      by_cases he : m=n
      · subst n
        simp [Nat.factorial_succ,Nat.cast_mul]
      · simp [he]

theorem complexHermite_eval (n : ℕ) (x : ℝ) :
    (complexHermite n).eval (x:ℂ)=((aeval x (hermite n):ℝ):ℂ) := by
  rw [complexHermite,eval_map]
  change aeval (x:ℂ) (hermite n)=((aeval x (hermite n):ℝ):ℂ)
  exact aeval_algHom_apply ((Algebra.ofId ℝ ℂ).restrictScalars ℤ) x (hermite n)

def normalizedHermitePolynomial (n : ℕ) : ℂ[X] :=
  C ((Real.sqrt (n.factorial:ℝ):ℂ)⁻¹)*complexHermite n

def normalizedHermite (n : ℕ) (x : ℝ) : ℂ := (normalizedHermitePolynomial n).eval (x:ℂ)

theorem normalizedHermite_real (n : ℕ) (x : ℝ) :
    normalizedHermite n x=((Real.sqrt (n.factorial:ℝ))⁻¹*(aeval x (hermite n):ℝ):ℝ) := by
  simp only [normalizedHermite,normalizedHermitePolynomial,eval_mul,eval_C,complexHermite_eval,Complex.ofReal_mul,Complex.ofReal_inv]

theorem normalizedHermite_star (n : ℕ) (x : ℝ) : star (normalizedHermite n x)=normalizedHermite n x := by
  rw [normalizedHermite_real]
  simp

theorem normalizedHermite_pair_integrable (i j : ℕ) :
    Integrable (fun x=>normalizedHermite i x*normalizedHermite j x) standardNormal := by
  simpa only [normalizedHermite,eval_mul] using integrable_gaussianPolynomial (normalizedHermitePolynomial i*normalizedHermitePolynomial j)

theorem normalizedHermite_orthonormal (i j : ℕ) :
    (∫ x,normalizedHermite i x*normalizedHermite j x ∂standardNormal)=if i=j then 1 else 0 := by
  rw [show (fun x : ℝ=>normalizedHermite i x*normalizedHermite j x)=(fun x : ℝ=>(normalizedHermitePolynomial i*normalizedHermitePolynomial j).eval (x:ℂ)) by funext x; simp [normalizedHermite,eval_mul]]
  change gaussianPolynomialExpectation (normalizedHermitePolynomial i*normalizedHermitePolynomial j)=_
  unfold normalizedHermitePolynomial
  rw [show C ((Real.sqrt (i.factorial:ℝ):ℂ)⁻¹)*complexHermite i *
      (C ((Real.sqrt (j.factorial:ℝ):ℂ)⁻¹)*complexHermite j)=
      (C ((Real.sqrt (i.factorial:ℝ):ℂ)⁻¹)*C ((Real.sqrt (j.factorial:ℝ):ℂ)⁻¹))*(complexHermite i*complexHermite j) by ring,
    ← map_mul,← Polynomial.smul_eq_C_mul,map_smul,complexHermite_orthogonal]
  by_cases h : i=j
  · subst j
    simp only [ite_true,smul_eq_mul,← mul_inv,← Complex.ofReal_mul]
    rw [← pow_two,Real.sq_sqrt (by positivity),← Complex.ofReal_natCast,inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero i)]
  · simp [h]

end TruthMines.Core.Probability.GaussianSpectral
