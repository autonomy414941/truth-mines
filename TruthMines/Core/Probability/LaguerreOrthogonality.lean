/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.GammaTiltedMoment
public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-! # Generalized monic Laguerre polynomials and exact gamma orthogonality -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Polynomial MeasureTheory ProbabilityTheory Complex
open scoped BigOperators
namespace TruthMines.Core.Probability.GaussianSpectral

/-- The standard monic generalized Laguerre polynomial (-1)^n n! L_n^α,
characterized by the Rodrigues identity below for integral α. -/
def laguerrePoly (R : Type*) [CommRing R] : ℕ → ℕ → R[X]
  | _,0=>1
  | α,n+1=>(X-C ((α:R)+1))*laguerrePoly R (α+1) n-X*derivative (laguerrePoly R (α+1) n)
termination_by _α n => n

theorem laguerrePoly_succ (R : Type*) [CommRing R] (α n : ℕ) :
    laguerrePoly R α (n+1)=(X-C ((α:R)+1))*laguerrePoly R (α+1) n-X*derivative (laguerrePoly R (α+1) n) := by
  rw [laguerrePoly]

theorem laguerrePoly_map {R S : Type*} [CommRing R] [CommRing S] (f : R→+*S) (α n : ℕ) :
    (laguerrePoly R α n).map f=laguerrePoly S α n := by
  induction n generalizing α with
  | zero => simp [laguerrePoly]
  | succ n ih => simp [laguerrePoly,Polynomial.map_mul,Polynomial.map_sub,← derivative_map,ih]

set_option maxHeartbeats 600000 in
theorem laguerrePoly_monic {R : Type*} [CommRing R] [Nontrivial R] (α n : ℕ) :
    IsMonicOfDegree (laguerrePoly R α n) n := by
  induction n generalizing α with
  | zero => simp [laguerrePoly]
  | succ n ih =>
    rw [laguerrePoly]
    have h := (isMonicOfDegree_X_sub_one ((α:R)+1)).mul (ih (α+1))
    rw [Nat.add_comm 1 n] at h
    refine IsMonicOfDegree.sub (n:=n+1) h ?_
    cases n with
    | zero => simp [laguerrePoly]
    | succ n =>
      calc
        (X*derivative (laguerrePoly R (α+1) (n+1))).natDegree ≤ X.natDegree+
            (derivative (laguerrePoly R (α+1) (n+1))).natDegree := natDegree_mul_le
        _ ≤ 1+((laguerrePoly R (α+1) (n+1)).natDegree-1) := by
          rw [natDegree_X]; exact Nat.add_le_add_left (natDegree_derivative_le _) _
        _ < n+1+1 := by rw [(ih (α+1)).natDegree_eq]; omega

theorem laguerrePoly_deriv {R : Type*} [CommRing R] (α n : ℕ) :
    derivative (laguerrePoly R α (n+1))=C ((n:R)+1)*laguerrePoly R (α+1) n := by
  induction n generalizing α with
  | zero => simp [laguerrePoly]
  | succ n ih =>
    rw [laguerrePoly,derivative_sub,derivative_mul,derivative_mul,derivative_sub,derivative_X,derivative_C,
      sub_zero,one_mul,one_mul,ih (α+1),derivative_C_mul]
    rw [show (laguerrePoly R (α+1) (n+1))=(X-C (((α+1:ℕ):R)+1))*laguerrePoly R (α+1+1) n-X*derivative (laguerrePoly R (α+1+1) n) by rw [laguerrePoly]]
    push_cast
    simp only [map_add,map_natCast,map_one,map_mul,map_ofNat]
    ring

theorem laguerrePoly_shift {R : Type*} [CommRing R] (α n : ℕ) :
    laguerrePoly R α (n+1)=laguerrePoly R (α+1) (n+1)+C ((n:R)+1)*laguerrePoly R (α+1) n := by
  induction n generalizing α with
  | zero => simp [laguerrePoly]; ring
  | succ n ih =>
    let A := laguerrePoly R (α+1+1) (n+1)
    let B := laguerrePoly R (α+1+1) n
    let c : R[X] := C ((n:R)+1)
    have hT : (X-C (((α+1:ℕ):R)+1))*B-X*derivative B=A+c*B := by
      dsimp [A,B,c]
      rw [← laguerrePoly_succ R (α+1) n,ih (α+1)]
    rw [laguerrePoly_succ R α (n+1),ih (α+1),derivative_add,derivative_C_mul,
      laguerrePoly_succ R (α+1) (n+1)]
    change (X-C ((α:R)+1))*(A+c*B)-X*(derivative A+c*derivative B)=
      (X-C (((α+1:ℕ):R)+1))*A-X*derivative A+C (((n+1:ℕ):R)+1)*(A+c*B)
    have hc : C (((n+1:ℕ):R)+1)=c+1 := by simp [c,Nat.cast_succ,add_assoc]
    rw [hc]
    have hd : C (((α+1:ℕ):R)+1)=C ((α:R)+1)+1 := by simp [Nat.cast_succ,add_assoc]
    rw [hd] at hT ⊢
    linear_combination c*hT

theorem laguerrePoly_xshift {R : Type*} [CommRing R] (α n : ℕ) :
    X*laguerrePoly R (α+1) n=laguerrePoly R α (n+1)+C ((n:R)+(α:R)+1)*laguerrePoly R α n := by
  induction n generalizing α with
  | zero => simp [laguerrePoly]
  | succ n ih =>
    rw [laguerrePoly_succ R α (n+1),laguerrePoly_deriv,mul_left_comm X,ih (α+1),laguerrePoly_shift (R:=R) α n]
    push_cast
    simp only [map_add,map_natCast,map_one,map_mul,map_ofNat]
    ring

theorem laguerrePoly_recur {R : Type*} [CommRing R] (α n : ℕ) :
    X*laguerrePoly R α (n+1)=laguerrePoly R α (n+2)+C ((2:R)*(n:R)+(α:R)+3)*laguerrePoly R α (n+1)+
      C (((n:R)+1)*((n:R)+(α:R)+1))*laguerrePoly R α n := by
  nth_rewrite 1 [laguerrePoly_shift (R:=R) α n]
  rw [mul_add,mul_left_comm X,laguerrePoly_xshift,laguerrePoly_xshift]
  have he : C (((n+1:ℕ):R)+(α:R)+1)+C ((n:R)+1)=C ((2:R)*(n:R)+(α:R)+3) := by
    rw [← map_add]
    congr 1
    push_cast
    ring
  have hm : C ((n:R)+1)*C ((n:R)+(α:R)+1)=C (((n:R)+1)*((n:R)+(α:R)+1)) := by rw [map_mul]
  calc
    _ = laguerrePoly R α (n+2)+(C (((n+1:ℕ):R)+(α:R)+1)+C ((n:R)+1))*laguerrePoly R α (n+1)+
        (C ((n:R)+1)*C ((n:R)+(α:R)+1))*laguerrePoly R α n := by ring
    _ = _ := by rw [he,hm]

theorem gammaMoment (α n : ℕ) :
    (∫ x : ℝ,(x:ℂ)^n ∂gammaBase α)=((α+n).factorial:ℂ)/α.factorial := by
  simpa using gammaBase_tilted_moment α n 0

theorem gammaPolynomial_integrable (α : ℕ) (p : ℂ[X]) :
    Integrable (fun x : ℝ=>p.eval (x:ℂ)) (gammaBase α) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [show (fun x : ℝ=>(p+q).eval (x:ℂ))=(fun x : ℝ=>p.eval (x:ℂ))+(fun x : ℝ=>q.eval (x:ℂ)) by funext x; simp [Pi.add_apply]]
    exact hp.add hq
  | monomial n c =>
    simpa [Polynomial.eval_monomial] using (gammaBase_tilted_integrable α n 0).const_mul c

def gammaExpectation (α : ℕ) : ℂ[X] →ₗ[ℂ] ℂ where
  toFun p:=∫ x : ℝ,p.eval (x:ℂ) ∂gammaBase α
  map_add' p q:=by simp only [eval_add]; exact integral_add (gammaPolynomial_integrable α p) (gammaPolynomial_integrable α q)
  map_smul' c p:=by simp [Algebra.smul_def,integral_const_mul]

theorem gammaExpectation_monomial (α n : ℕ) (c : ℂ) :
    gammaExpectation α (monomial n c)=c*((α+n).factorial:ℂ)/α.factorial := by
  change (∫ x : ℝ,(monomial n c).eval (x:ℂ) ∂gammaBase α)=_
  rw [show (fun x : ℝ=>(monomial n c).eval (x:ℂ))=fun x : ℝ=>c*(x:ℂ)^n by simp [eval_monomial],
    integral_const_mul,gammaMoment]
  ring

theorem gammaExpectation_shift (α : ℕ) (p : ℂ[X]) :
    gammaExpectation α (X*p)=((α:ℂ)+1)*gammaExpectation (α+1) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [mul_add,hp,hq]
  | monomial n c =>
    rw [X,monomial_mul_monomial,one_mul,gammaExpectation_monomial,gammaExpectation_monomial,
      show 1+n=n+1 by omega,show α+(n+1)=α+1+n by omega,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
    field_simp

/-- Gamma integration by parts for every polynomial, directly from its
exact moments. -/
theorem gammaExpectation_stein (α : ℕ) (p : ℂ[X]) :
    gammaExpectation α ((X-C ((α:ℂ)+1))*p)=gammaExpectation α (X*derivative p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    calc
      _ = gammaExpectation α ((X-C ((α:ℂ)+1))*p)+gammaExpectation α ((X-C ((α:ℂ)+1))*q) := by rw [mul_add,map_add]
      _ = gammaExpectation α (X*derivative p)+gammaExpectation α (X*derivative q) := by rw [hp,hq]
      _ = _ := by rw [derivative_add,mul_add,map_add]
  | monomial n c =>
    rw [sub_mul,map_sub,X,monomial_mul_monomial,one_mul,C_mul_monomial,derivative_monomial,
      monomial_mul_monomial,one_mul,gammaExpectation_monomial,gammaExpectation_monomial,gammaExpectation_monomial]
    cases n with
    | zero => simp [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]; ring
    | succ n =>
      rw [show 1+(n+1)=n+2 by omega,show α+(n+2)=α+(n+1)+1 by omega,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
      simp only [Nat.add_sub_cancel,Nat.cast_succ,Nat.cast_add,Nat.cast_one]
      rw [show 1+n=n+1 by omega]
      ring

theorem gammaExpectation_laguerre_step (α n : ℕ) (q : ℂ[X]) :
    gammaExpectation α (laguerrePoly ℂ α (n+1)*q)=
      ((α:ℂ)+1)*gammaExpectation (α+1) (laguerrePoly ℂ (α+1) n*derivative q) := by
  rw [laguerrePoly,sub_mul,map_sub,mul_assoc,mul_assoc,gammaExpectation_stein,derivative_mul,mul_add,map_add]
  rw [add_sub_cancel_left, gammaExpectation_shift]

def laguerreNorm (α n : ℕ) : ℂ := (n.factorial:ℂ)*((α+n).factorial:ℂ)/α.factorial

theorem laguerreNorm_succ (α n : ℕ) :
    laguerreNorm α (n+1)=((α:ℂ)+1)*((n:ℂ)+1)*laguerreNorm (α+1) n := by
  unfold laguerreNorm
  rw [show α+(n+1)=α+1+n by omega,Nat.factorial_succ n,Nat.factorial_succ α,Nat.cast_mul,
    Nat.cast_mul,Nat.cast_succ,Nat.cast_succ]
  field_simp

/-- Exact orthogonality relative to the native gamma probability. -/
theorem laguerre_orthogonal (α m n : ℕ) :
    gammaExpectation α (laguerrePoly ℂ α m*laguerrePoly ℂ α n)=if m=n then laguerreNorm α m else 0 := by
  induction m generalizing α n with
  | zero =>
    cases n with
    | zero =>
      simp only [laguerrePoly,one_mul,if_true,laguerreNorm,Nat.factorial_zero,Nat.cast_one,add_zero,one_mul]
      change (∫ x : ℝ, (1:ℂ[X]).eval (x:ℂ) ∂gammaBase α)=_
      haveI := gammaBase_probability α
      simp [div_self (show (α.factorial:ℂ)≠0 by exact_mod_cast Nat.factorial_ne_zero α)]
    | succ n =>
      rw [mul_comm,gammaExpectation_laguerre_step,laguerrePoly]
      simp
  | succ m ih =>
    rw [gammaExpectation_laguerre_step]
    cases n with
    | zero => simp [laguerrePoly]
    | succ n =>
      rw [laguerrePoly_deriv,← mul_assoc,mul_comm (laguerrePoly ℂ (α+1) m) (C ((n:ℂ)+1)),mul_assoc,
        ← Polynomial.smul_eq_C_mul,map_smul,ih]
      by_cases h : m=n
      · subst n
        rw [if_pos rfl,if_pos rfl,laguerreNorm_succ]
        simp [smul_eq_mul,mul_assoc]
      · simp [h]

/-- The standard Rodrigues derivative identity, including zero and all
nonnegative integer excesses. This identifies the polynomials independently
of their use in the matrix probability. -/
theorem laguerrePoly_rodrigues (α n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun t : ℝ=>t^(α+n)*Real.exp (-t)) x=
      (-1:ℝ)^n*x^α*Real.exp (-x)*(laguerrePoly ℝ α n).eval x := by
  induction n generalizing α x with
  | zero => simp [laguerrePoly]
  | succ n ih =>
    rw [iteratedDeriv_succ,show α+(n+1)=α+1+n by omega]
    have hf : iteratedDeriv n (fun t : ℝ=>t^(α+1+n)*Real.exp (-t))=
        (fun t : ℝ=>(-1:ℝ)^n*t^(α+1)*Real.exp (-t)*(laguerrePoly ℝ (α+1) n).eval t) := funext (ih (α+1))
    rw [hf]
    let p := laguerrePoly ℝ (α+1) n
    have hp : HasDerivAt (fun y : ℝ=>p.eval y) (p.derivative.eval x) x := p.hasDerivAt x
    have hx : HasDerivAt (fun y : ℝ=>y^(α+1)) (((α:ℝ)+1)*x^α) x := by
      simpa using! (hasDerivAt_id x).pow (α+1)
    have he : HasDerivAt (fun y : ℝ=>Real.exp (-y)) (-Real.exp (-x)) x := by
      simpa using ((hasDerivAt_id x).neg.exp)
    have h := ((hx.const_mul ((-1:ℝ)^n)).mul he).mul hp
    change deriv (fun y : ℝ=>(-1:ℝ)^n*y^(α+1)*Real.exp (-y)*p.eval y) x=_
    have hd := h.deriv
    change deriv (fun y : ℝ=>(-1:ℝ)^n*y^(α+1)*Real.exp (-y)*p.eval y) x=_ at hd
    rw [hd,laguerrePoly_succ,eval_sub,eval_mul,eval_mul,eval_sub,eval_X,eval_C,pow_succ]
    change _ = (-1:ℝ)^n*(-1)*x^α*Real.exp (-x)*((x-((α:ℝ)+1))*p.eval x-x*p.derivative.eval x)
    simp only [Pi.mul_apply,pow_succ]
    ring

def laguerreNormReal (α n : ℕ) : ℝ := (n.factorial:ℝ)*((α+n).factorial:ℝ)/α.factorial

theorem laguerreNormReal_pos (α n : ℕ) : 0<laguerreNormReal α n := by unfold laguerreNormReal; positivity

theorem laguerreNorm_ofReal (α n : ℕ) : (laguerreNormReal α n:ℂ)=laguerreNorm α n := by
  simp [laguerreNormReal,laguerreNorm]

def normalizedLaguerrePolynomial (α n : ℕ) : ℂ[X] :=
  C ((Real.sqrt (laguerreNormReal α n):ℂ)⁻¹)*laguerrePoly ℂ α n

def normalizedLaguerre (α n : ℕ) (x : ℝ) : ℂ := (normalizedLaguerrePolynomial α n).eval (x:ℂ)

theorem laguerrePoly_eval_real (α n : ℕ) (x : ℝ) :
    (laguerrePoly ℂ α n).eval (x:ℂ)=(((laguerrePoly ℝ α n).eval x:ℝ):ℂ) := by
  rw [← laguerrePoly_map Complex.ofRealHom α n,Polynomial.eval_map]
  exact Polynomial.eval₂_at_apply Complex.ofRealHom x

theorem normalizedLaguerre_real (α n : ℕ) (x : ℝ) :
    normalizedLaguerre α n x=((Real.sqrt (laguerreNormReal α n))⁻¹*((laguerrePoly ℝ α n).eval x):ℝ) := by
  simp only [normalizedLaguerre,normalizedLaguerrePolynomial,eval_mul,eval_C,laguerrePoly_eval_real,Complex.ofReal_mul,Complex.ofReal_inv]

theorem normalizedLaguerre_star (α n : ℕ) (x : ℝ) : star (normalizedLaguerre α n x)=normalizedLaguerre α n x := by
  rw [normalizedLaguerre_real]
  simp

theorem normalizedLaguerre_pair_integrable (α i j : ℕ) :
    Integrable (fun x=>normalizedLaguerre α i x*normalizedLaguerre α j x) (gammaBase α) := by
  simpa only [normalizedLaguerre,eval_mul] using gammaPolynomial_integrable α
    (normalizedLaguerrePolynomial α i*normalizedLaguerrePolynomial α j)

theorem normalizedLaguerre_orthonormal (α i j : ℕ) :
    (∫ x,normalizedLaguerre α i x*normalizedLaguerre α j x ∂gammaBase α)=if i=j then 1 else 0 := by
  rw [show (fun x : ℝ=>normalizedLaguerre α i x*normalizedLaguerre α j x)=(fun x : ℝ=>(normalizedLaguerrePolynomial α i*normalizedLaguerrePolynomial α j).eval (x:ℂ)) by funext x; simp [normalizedLaguerre,eval_mul]]
  change gammaExpectation α (normalizedLaguerrePolynomial α i*normalizedLaguerrePolynomial α j)=_
  unfold normalizedLaguerrePolynomial
  rw [show C ((Real.sqrt (laguerreNormReal α i):ℂ)⁻¹)*laguerrePoly ℂ α i *
      (C ((Real.sqrt (laguerreNormReal α j):ℂ)⁻¹)*laguerrePoly ℂ α j)=
      (C ((Real.sqrt (laguerreNormReal α i):ℂ)⁻¹)*C ((Real.sqrt (laguerreNormReal α j):ℂ)⁻¹))*(laguerrePoly ℂ α i*laguerrePoly ℂ α j) by ring,
    ← map_mul,← Polynomial.smul_eq_C_mul,map_smul,laguerre_orthogonal]
  by_cases h : i=j
  · subst j
    simp only [ite_true,smul_eq_mul,← mul_inv,← Complex.ofReal_mul]
    rw [← pow_two,Real.sq_sqrt (laguerreNormReal_pos α i).le,laguerreNorm_ofReal,
      inv_mul_cancel₀ (by rw [← laguerreNorm_ofReal]; exact_mod_cast (laguerreNormReal_pos α i).ne')]
  · simp [h]

end TruthMines.Core.Probability.GaussianSpectral
