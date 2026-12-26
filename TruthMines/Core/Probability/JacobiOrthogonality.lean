/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! # Shifted Jacobi polynomials for the native beta probability -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Polynomial MeasureTheory ProbabilityTheory Complex
open scoped BigOperators NNReal ENNReal Topology
namespace TruthMines.Core.Probability.GaussianSpectral

private theorem betaMeasure_ae_Ioo (a b : ℝ) :
    ∀ᵐ x ∂betaMeasure a b, x∈Set.Ioo (0:ℝ) 1 := by
  rw [ae_iff]
  change betaMeasure a b (Set.Ioo (0:ℝ) 1)ᶜ=0
  rw [betaMeasure,withDensity_apply _ measurableSet_Ioo.compl]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [ae_restrict_mem measurableSet_Ioo.compl] with x hx
  simp only [Set.mem_compl_iff,Set.mem_Ioo] at hx
  rcases not_and_or.mp hx with h|h
  · exact betaPDF_eq_zero_of_nonpos (le_of_not_gt h)
  · exact betaPDF_eq_zero_of_one_le (le_of_not_gt h)

theorem betaPolynomial_integrable (a b : ℝ) (ha : 0<a) (hb : 0<b) (p : ℝ[X]) :
    Integrable (fun x : ℝ=>p.eval x) (betaMeasure a b) := by
  haveI := isProbabilityMeasureBeta ha hb
  have h : ∀ᵐ x ∂betaMeasure a b,x∈Set.Icc (0:ℝ) 1 := by
    filter_upwards [betaMeasure_ae_Ioo a b] with x hx
    exact ⟨hx.1.le,hx.2.le⟩
  have hr : (betaMeasure a b).restrict (Set.Icc 0 1)=betaMeasure a b :=
    Measure.restrict_eq_self_of_ae_mem h
  rw [← hr]
  exact p.continuous.continuousOn.integrableOn_compact isCompact_Icc

def betaExpectation (a b : ℝ) (ha : 0<a) (hb : 0<b) : ℝ[X]→ₗ[ℝ]ℝ where
  toFun p:=∫ x : ℝ,p.eval x ∂betaMeasure a b
  map_add' p q:=by
    simpa only [eval_add] using integral_add (betaPolynomial_integrable a b ha hb p)
      (betaPolynomial_integrable a b ha hb q)
  map_smul' c p:=by simp [smul_eq_C_mul,integral_const_mul,smul_eq_mul]

theorem betaPDFReal_nonneg_of_shapes (a b x : ℝ) (ha : 0<a) (hb : 0<b) :
    0≤betaPDFReal a b x := by
  by_cases h : 0<x ∧ x<1
  · exact (betaPDFReal_pos h.1 h.2 ha hb).le
  · simp [betaPDFReal,h]

theorem betaPDF_measurable_native (a b : ℝ) : Measurable (betaPDF a b) :=
  ENNReal.measurable_ofReal.comp (measurable_betaPDFReal a b)

private theorem betaPDF_toReal_integral (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    (∫ x : ℝ,(betaPDF a b x).toReal ∂volume)=1 := by
  haveI := isProbabilityMeasureBeta ha hb
  have h : (∫ x : ℝ,(1:ℝ) ∂betaMeasure a b)=1 := by simp
  rw [betaMeasure,integral_withDensity_eq_integral_toReal_smul (betaPDF_measurable_native a b)
    (Filter.Eventually.of_forall fun _=>ENNReal.ofReal_lt_top)] at h
  simpa [smul_eq_mul] using h

private theorem betaPDF_pow (a b : ℝ) (ha : 0<a) (hb : 0<b) (n : ℕ) (x : ℝ) :
    (betaPDF a b x).toReal*x^n =
      beta (a+n) b / beta a b * (betaPDF (a+n) b x).toReal := by
  by_cases hx : 0<x ∧ x<1
  · rw [betaPDF,betaPDF,ENNReal.toReal_ofReal (betaPDFReal_nonneg_of_shapes a b x ha hb),
      ENNReal.toReal_ofReal (betaPDFReal_nonneg_of_shapes (a+n) b x (by positivity) hb),betaPDFReal,betaPDFReal,ite_eq_left hx,ite_eq_left hx]
    rw [show a+(n:ℝ)-1=(a-1)+(n:ℝ) by ring,Real.rpow_add hx.1,Real.rpow_natCast]
    field_simp [(beta_pos ha hb).ne',(beta_pos (show 0<a+n by positivity) hb).ne']
  · simp [betaPDF,betaPDFReal,hx]

theorem betaExpectation_X_pow (a b : ℝ) (ha : 0<a) (hb : 0<b) (n : ℕ) :
    betaExpectation a b ha hb (X^n)=beta (a+n) b/beta a b := by
  change (∫ x : ℝ,(X^n:ℝ[X]).eval x ∂betaMeasure a b)=_
  simp only [eval_pow,eval_X]
  rw [betaMeasure,integral_withDensity_eq_integral_toReal_smul (betaPDF_measurable_native a b)
    (Filter.Eventually.of_forall fun _=>ENNReal.ofReal_lt_top)]
  simp only [smul_eq_mul]
  simp_rw [betaPDF_pow a b ha hb n]
  rw [integral_const_mul,betaPDF_toReal_integral (a+n) b (by positivity) hb,mul_one]

theorem betaExpectation_monomial (a b : ℝ) (ha : 0<a) (hb : 0<b) (n : ℕ) (c : ℝ) :
    betaExpectation a b ha hb (monomial n c)=c*(beta (a+n) b/beta a b) := by
  rw [show monomial n c=c • (X^n:ℝ[X]) by rw [smul_X_eq_monomial]]
  simp [betaExpectation_X_pow,smul_eq_mul]

private theorem beta_succ_left (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    beta (a+1) b=a/(a+b)*beta a b := by
  unfold beta
  rw [Real.Gamma_add_one ha.ne',show a+1+b=a+b+1 by ring,Real.Gamma_add_one (add_pos ha hb).ne']
  field_simp [(add_pos ha hb).ne',(Real.Gamma_pos_of_pos (add_pos ha hb)).ne']

private theorem beta_succ_right (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    beta a (b+1)=b/(a+b)*beta a b := by
  unfold beta
  rw [Real.Gamma_add_one hb.ne',← add_assoc,Real.Gamma_add_one (add_pos ha hb).ne']
  field_simp [(add_pos ha hb).ne',(Real.Gamma_pos_of_pos (add_pos ha hb)).ne']


theorem betaExpectation_X_shift (a b : ℝ) (ha : 0<a) (hb : 0<b) (p : ℝ[X]) :
    betaExpectation a b ha hb (X*p)=a/(a+b)*betaExpectation (a+1) b (by positivity) hb p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [mul_add,hp,hq,map_add]
  | monomial n c =>
    rw [X,monomial_mul_monomial,one_mul,betaExpectation_monomial,betaExpectation_monomial,
      show (a:ℝ)+((1+n:ℕ):ℝ)=a+1+n by push_cast; ring,
      beta_succ_left a b ha hb]
    field_simp [(beta_pos ha hb).ne',(add_pos ha hb).ne',ha.ne']

theorem betaExpectation_one_sub_X_shift (a b : ℝ) (ha : 0<a) (hb : 0<b) (p : ℝ[X]) :
    betaExpectation a b ha hb ((1-X)*p)=b/(a+b)*betaExpectation a (b+1) ha (by positivity) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [mul_add,hp,hq,map_add]
  | monomial n c =>
    rw [sub_mul,one_mul,map_sub,X,monomial_mul_monomial,one_mul,
      betaExpectation_monomial,betaExpectation_monomial,betaExpectation_monomial,
      show (a:ℝ)+((1+n:ℕ):ℝ)=a+n+1 by push_cast; ring,
      beta_succ_left _ _ (by positivity) hb,beta_succ_right _ _ (by positivity) hb,
      beta_succ_right a b ha hb]
    have hsum : 0<a+(n:ℝ)+b := by positivity
    field_simp [(beta_pos ha hb).ne',(add_pos ha hb).ne',hb.ne',hsum.ne']
    <;> ring

theorem betaExpectation_X_one_sub_shift (a b : ℝ) (ha : 0<a) (hb : 0<b) (p : ℝ[X]) :
    betaExpectation a b ha hb ((X*(1-X))*p)=a*b/((a+b)*(a+b+1))*
      betaExpectation (a+1) (b+1) (by positivity) (by positivity) p := by
  rw [mul_assoc,betaExpectation_X_shift, betaExpectation_one_sub_X_shift]
  field_simp [(add_pos ha hb).ne',show a+b+1≠0 by positivity,show a+1+b≠0 by positivity]
  <;> ring

private theorem beta_succ_both (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    beta (a+1) (b+1)=a*b/((a+b)*(a+b+1))*beta a b := by
  rw [beta_succ_right _ _ (by positivity) hb,beta_succ_left a b ha hb]
  field_simp [show a+1+b≠0 by positivity,show a+b+1≠0 by positivity,(add_pos ha hb).ne']
  <;>ring

/-- Beta polynomial integration by parts via exact beta moments. -/
theorem betaExpectation_stein (a b : ℝ) (ha : 0<a) (hb : 0<b) (p : ℝ[X]) :
    betaExpectation a b ha hb ((C (a+b)*X-C a)*p)=
      betaExpectation a b ha hb ((X*(1-X))*derivative p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add] at hp hq
    simp only [mul_add,derivative_add,map_add,hp,hq]
  | monomial n c =>
    rw [sub_mul,map_sub,mul_assoc]
    simp only [← smul_eq_C_mul,map_smul,smul_eq_mul]
    have hx : (X:ℝ[X])*monomial n c=monomial (n+1) c := by
      rw [X,monomial_mul_monomial,one_mul,Nat.add_comm]
    rw [hx,betaExpectation_monomial,betaExpectation_monomial]
    cases n with
    | zero =>
      simp only [Nat.zero_add,Nat.cast_zero,add_zero,Nat.cast_one]
      rw [show derivative (monomial 0 c)=0 by simp,mul_zero,map_zero,
        beta_succ_left a b ha hb]
      field_simp [(add_pos ha hb).ne',(beta_pos ha hb).ne']
      <;> ring
    | succ n =>
      rw [betaExpectation_X_one_sub_shift]
      simp only [derivative_monomial,Nat.add_sub_cancel,betaExpectation_monomial]
      rw [show (a:ℝ)+((n+1+1:ℕ):ℝ)=a+((n+1:ℕ):ℝ)+1 by push_cast;ring,
        beta_succ_left _ _ (by positivity) hb,
        show a+1+(n:ℝ)=a+((n+1:ℕ):ℝ) by push_cast;ring,
        beta_succ_right _ _ (by positivity) hb,beta_succ_both a b ha hb]
      field_simp [(beta_pos ha hb).ne',(add_pos ha hb).ne',ha.ne',hb.ne',
        show a+b+1≠0 by positivity,show a+((n+1:ℕ):ℝ)+b≠0 by positivity]
      <;> ring


/-- Monic shifted Jacobi polynomial, with weight x^(a-1)(1-x)^(b-1).
The recursion is the normalized Rodrigues raising operator. -/
def jacobiPoly : ℝ→ℝ→ℕ→ℝ[X]
  | _,_,0=>1
  | a,b,n+1=>C ((a+b+(n:ℝ))⁻¹) *
      (C (a+b)*(X*jacobiPoly (a+1) (b+1) n)-C a*jacobiPoly (a+1) (b+1) n-
       X*derivative (jacobiPoly (a+1) (b+1) n)+X*(X*derivative (jacobiPoly (a+1) (b+1) n)))
termination_by _ _ n=>n

theorem jacobiPoly_step (a b : ℝ) (n : ℕ) :
    jacobiPoly a b (n+1)=C ((a+b+(n:ℝ))⁻¹) *
      ((C (a+b)*X-C a)*jacobiPoly (a+1) (b+1) n-X*(1-X)*derivative (jacobiPoly (a+1) (b+1) n)) := by
  rw [jacobiPoly]
  ring

theorem jacobiPoly_monic (a b : ℝ) (ha : 0<a) (hb : 0<b) (n : ℕ) :
    IsMonicOfDegree (jacobiPoly a b n) n := by
  induction n generalizing a b with
  | zero => simp [jacobiPoly]
  | succ n ih =>
    have hp := ih (a+1) (b+1) (by positivity) (by positivity)
    let p:=jacobiPoly (a+1) (b+1) n
    change IsMonicOfDegree p n at hp
    have hc : p.coeff n=1 := (isMonicOfDegree_iff p n).mp hp |>.2
    have hzero : p.coeff (n+1)=0 := coeff_eq_zero_of_natDegree_lt (by rw [hp.natDegree_eq]; omega)
    have hn : 0<a+b+(n:ℝ) := by positivity
    rw [jacobiPoly]
    change IsMonicOfDegree (C ((a+b+(n:ℝ))⁻¹)*
      (C (a+b)*(X*p)-C a*p-X*derivative p+X*(X*derivative p))) (n+1)
    rw [isMonicOfDegree_iff]
    have hX (q : ℝ[X]) : (X*q).natDegree≤q.natDegree+1 := by
      exact (natDegree_mul_le).trans (by simp [add_comm])
    have h1 : (C (a+b)*(X*p)).natDegree≤n+1 := (natDegree_C_mul_le _ _).trans (by rw [← hp.natDegree_eq]; exact hX p)
    have h2 : (C a*p).natDegree≤n+1 := (natDegree_C_mul_le _ _).trans (by rw [hp.natDegree_eq]; omega)
    have hd : p.derivative.natDegree≤n-1 := by rw [← hp.natDegree_eq]; exact natDegree_derivative_le _
    have h3 : (X*p.derivative).natDegree≤n+1 := (hX _).trans (by omega)
    have h4 : (X*(X*p.derivative)).natDegree≤n+1 := by
      cases n with
      | zero => have he : p=1 := isMonicOfDegree_zero_iff.mp hp; simp [he]
      | succ n => exact (hX _).trans (by have hh := hX (p.derivative); omega)
    constructor
    · exact (natDegree_C_mul_le _ _).trans <| (natDegree_add_le _ _).trans <|
        max_le ((natDegree_sub_le _ _).trans <| max_le ((natDegree_sub_le _ _).trans (max_le h1 h2)) h3) h4
    · rw [coeff_C_mul,coeff_add,coeff_sub,coeff_sub,coeff_C_mul,coeff_C_mul,coeff_X_mul,coeff_X_mul,coeff_derivative,
        hc,hzero]
      cases n with
      | zero => have he : p=1 := isMonicOfDegree_zero_iff.mp hp; simp [he,(add_pos ha hb).ne']
      | succ n =>
        rw [coeff_X_mul,coeff_X_mul,coeff_derivative,hc]
        push_cast
        field_simp [hn.ne']
        <;> ring

theorem betaExpectation_jacobi_step (a b : ℝ) (ha : 0<a) (hb : 0<b) (n : ℕ) (q : ℝ[X]) :
    betaExpectation a b ha hb (jacobiPoly a b (n+1)*q)=
      (a*b/((a+b)*(a+b+1)))/(a+b+(n:ℝ))*
        betaExpectation (a+1) (b+1) (by positivity) (by positivity) (jacobiPoly (a+1) (b+1) n*derivative q) := by
  rw [jacobiPoly_step,mul_assoc,← smul_eq_C_mul,map_smul,sub_mul,map_sub,mul_assoc,mul_assoc,
    betaExpectation_stein,derivative_mul,mul_add,map_add,add_sub_cancel_left,
    betaExpectation_X_one_sub_shift]
  simp only [smul_eq_mul]
  ring


def jacobiNorm : ℝ→ℝ→ℕ→ℝ
  | _,_,0=>1
  | a,b,n+1=>((n:ℝ)+1)*(a*b/((a+b)*(a+b+1)))/(a+b+(n:ℝ))*jacobiNorm (a+1) (b+1) n
termination_by _ _ n=>n

theorem jacobiNorm_pos (a b : ℝ) (ha : 0<a) (hb : 0<b) (n : ℕ) :
    0<jacobiNorm a b n := by
  induction n generalizing a b with
  | zero => simp [jacobiNorm]
  | succ n ih =>
    rw [jacobiNorm]
    exact mul_pos (by positivity) (ih (a+1) (b+1) (by positivity) (by positivity))

theorem betaExpectation_jacobi_lower (a b : ℝ) (ha : 0<a) (hb : 0<b) (n : ℕ)
    (q : ℝ[X]) (hq : q.natDegree<n) :
    betaExpectation a b ha hb (jacobiPoly a b n*q)=0 := by
  induction n generalizing a b q with
  | zero => omega
  | succ n ih =>
    rw [betaExpectation_jacobi_step]
    by_cases hq0 : q.natDegree=0
    · rw [eq_C_of_natDegree_eq_zero hq0,derivative_C,mul_zero,map_zero,mul_zero]
    · have hd : (derivative q).natDegree<n := by
        have := natDegree_derivative_le q
        omega
      rw [ih (a+1) (b+1) (by positivity) (by positivity) (derivative q) hd,mul_zero]

theorem betaExpectation_jacobi_moment (a b : ℝ) (ha : 0<a) (hb : 0<b) (n : ℕ) :
    betaExpectation a b ha hb (jacobiPoly a b n*X^n)=jacobiNorm a b n := by
  induction n generalizing a b with
  | zero =>
    simp only [jacobiPoly,jacobiNorm,one_mul]
    rw [betaExpectation_X_pow,Nat.cast_zero,add_zero,div_self (beta_pos ha hb).ne']
  | succ n ih =>
    rw [betaExpectation_jacobi_step,Polynomial.derivative_X_pow,
      mul_left_comm (jacobiPoly (a+1) (b+1) n),← smul_eq_C_mul,map_smul,Nat.add_sub_cancel,ih (a+1) (b+1),
      jacobiNorm]
    push_cast
    simp only [smul_eq_mul]
    ring

/-- Orthogonality with the actual scalar beta probability, every
positive real shape pair and every degree. -/
theorem jacobi_orthogonal (a b : ℝ) (ha : 0<a) (hb : 0<b) (m n : ℕ) :
    betaExpectation a b ha hb (jacobiPoly a b m*jacobiPoly a b n)=
      if m=n then jacobiNorm a b m else 0 := by
  by_cases he:m=n
  · subst n
    rw [ite_eq_left rfl]
    cases m with
    | zero =>
      simp only [jacobiPoly,one_mul,jacobiNorm]
      have h := betaExpectation_jacobi_moment a b ha hb 0
      simpa [jacobiPoly,jacobiNorm] using h
    | succ m =>
      obtain ⟨q,hq,hdeg⟩ := (jacobiPoly_monic a b ha hb (m+1)).exists_natDegree_lt (by omega)
      calc
        _=betaExpectation a b ha hb (jacobiPoly a b (m+1)*(X^(m+1)+q)) := by rw [← hq]
        _=_ := by rw [mul_add,map_add,betaExpectation_jacobi_moment,betaExpectation_jacobi_lower _ _ ha hb _ q hdeg,add_zero]
  · rw [ite_eq_right he]
    rcases lt_or_gt_of_ne he with h|h
    · rw [mul_comm]
      exact betaExpectation_jacobi_lower a b ha hb n _ (by rw [(jacobiPoly_monic a b ha hb m).natDegree_eq]; exact h)
    · exact betaExpectation_jacobi_lower a b ha hb m _ (by rw [(jacobiPoly_monic a b ha hb n).natDegree_eq]; exact h)

/-- Rising leading coefficient of the sign-adjusted shifted
Jacobi Rodrigues polynomial, before monic normalization. -/
def jacobiLeading : ℝ→ℝ→ℕ→ℝ
  | _,_,0=>1
  | a,b,n+1=>(a+b+(n:ℝ))*jacobiLeading (a+1) (b+1) n
termination_by _ _ n=>n

theorem jacobiLeading_pos (a b : ℝ) (ha : 0<a) (hb : 0<b) (n : ℕ) :
    0<jacobiLeading a b n := by
  induction n generalizing a b with
  | zero => simp [jacobiLeading]
  | succ n ih => rw [jacobiLeading]; exact mul_pos (by positivity) (ih _ _ (by positivity) (by positivity))

theorem jacobiLeading_eq_prod (a b : ℝ) (n : ℕ) :
    jacobiLeading a b n=∏ j∈Finset.range n, (a+b+(n:ℝ)-1+(j:ℝ)) := by
  induction n generalizing a b with
  | zero => simp [jacobiLeading]
  | succ n ih =>
    rw [jacobiLeading,ih,Finset.prod_range_succ']
    push_cast
    rw [mul_comm (a+b+(n:ℝ))]
    congr 1 <;> ring

theorem jacobiNorm_eq_beta (a b : ℝ) (ha : 0<a) (hb : 0<b) (n : ℕ) :
    jacobiNorm a b n=(n.factorial:ℝ)*beta (a+n) (b+n)/beta a b/jacobiLeading a b n := by
  induction n generalizing a b with
  | zero => simp [jacobiNorm,jacobiLeading,(beta_pos ha hb).ne']
  | succ n ih =>
    rw [jacobiNorm,ih (a+1) (b+1) (by positivity) (by positivity),jacobiLeading,Nat.factorial_succ,beta_succ_both a b ha hb]
    have hα : (a+1+(n:ℝ))=a+((n+1:ℕ):ℝ) := by push_cast;ring
    have hβ : (b+1+(n:ℝ))=b+((n+1:ℕ):ℝ) := by push_cast;ring
    rw [hα,hβ]
    push_cast
    field_simp [(beta_pos ha hb).ne',ha.ne',hb.ne',(add_pos ha hb).ne',
      show a+b+1≠0 by positivity,show a+b+(n:ℝ)≠0 by positivity,
      (jacobiLeading_pos (a+1) (b+1) (by positivity) (by positivity) n).ne']
    <;> ring


private theorem hasDerivAt_betaRaised (a b : ℝ) (p : ℝ[X]) (x : ℝ) (hx : x∈Set.Ioo (0:ℝ) 1) :
    HasDerivAt (fun t : ℝ=>t^a*(1-t)^b*p.eval t)
      (x^(a-1)*(1-x)^(b-1)*((a-(a+b)*x)*p.eval x+x*(1-x)*p.derivative.eval x)) x := by
  have hx1 : 0<x := hx.1
  have hx2 : 0<1-x := sub_pos.mpr hx.2
  have h1 := Real.hasDerivAt_rpow_const (p:=a) (Or.inl hx1.ne')
  have hlin : HasDerivAt (fun t : ℝ=>1-t) (-1) x := by
    convert (hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x) using 1 <;> norm_num <;> rfl
  have h2 := hlin.rpow_const (p:=b) (Or.inl hx2.ne')
  have hd := (h1.mul h2).mul (p.hasDerivAt x)
  have hxa : x^a=x^(a-1)*x := by
    calc
      _=x^((a-1)+1) := by congr 1; ring
      _=x^(a-1)*x^(1:ℝ) := Real.rpow_add hx1 _ _
      _=_ := by rw [Real.rpow_one]
  have hxb : (1-x)^b=(1-x)^(b-1)*(1-x) := by
    calc
      _=(1-x)^((b-1)+1) := by congr 1; ring
      _=(1-x)^(b-1)*(1-x)^(1:ℝ) := Real.rpow_add hx2 _ _
      _=_ := by rw [Real.rpow_one]
  convert hd using 1
  simp only [Pi.mul_apply]
  rw [hxa,hxb]
  ring


/-- The genuine shifted Jacobi Rodrigues identity on the complete
open beta interval, for arbitrary admissible real shapes. -/
theorem jacobiPoly_rodrigues (a b : ℝ) (ha : 0<a) (hb : 0<b) (n : ℕ) (x : ℝ)
    (hx : x∈Set.Ioo (0:ℝ) 1) :
    iteratedDeriv n (fun t : ℝ=>t^(a+(n:ℝ)-1)*(1-t)^(b+(n:ℝ)-1)) x =
      ((-1:ℝ)^n*jacobiLeading a b n)*(x^(a-1)*(1-x)^(b-1)*(jacobiPoly a b n).eval x) := by
  induction n generalizing a b x with
  | zero => simp [iteratedDeriv_zero,jacobiPoly,jacobiLeading]
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have harg : (fun t : ℝ=>t^(a+((n+1:ℕ):ℝ)-1)*(1-t)^(b+((n+1:ℕ):ℝ)-1)) =
      fun t : ℝ=>t^(a+1+(n:ℝ)-1)*(1-t)^(b+1+(n:ℝ)-1) := by
      funext t
      congr 2 <;> push_cast <;> ring
    rw [harg]
    have hev : iteratedDeriv n (fun t : ℝ=>t^(a+1+(n:ℝ)-1)*(1-t)^(b+1+(n:ℝ)-1)) =ᶠ[𝓝 x]
      (fun t=>((-1:ℝ)^n*jacobiLeading (a+1) (b+1) n)*(t^a*(1-t)^b*(jacobiPoly (a+1) (b+1) n).eval t)) := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
      rw [ih (a+1) (b+1) (by positivity) (by positivity) t ht,show a+1-1=a by ring,show b+1-1=b by ring]
    rw [hev.deriv_eq,((hasDerivAt_betaRaised a b (jacobiPoly (a+1) (b+1) n) x hx).const_mul _).deriv,
      jacobiLeading,jacobiPoly_step,eval_mul,eval_C,eval_sub,eval_mul,eval_sub,eval_mul,eval_C,eval_X,
      eval_mul,eval_mul,eval_X,eval_sub,eval_one,eval_X,pow_succ]
    simp only [eval_C]
    field_simp [show a+b+(n:ℝ)≠0 by positivity]
    <;>ring

private theorem betaExpectation_jacobi_same_degree (a b : ℝ) (ha : 0<a) (hb : 0<b) (q : ℝ[X]) :
    betaExpectation a b ha hb (jacobiPoly a b q.natDegree*q)=q.leadingCoeff*jacobiNorm a b q.natDegree := by
  by_cases h0 : q.natDegree=0
  · have hq := eq_C_of_natDegree_eq_zero h0
    have hE : betaExpectation a b ha hb 1=1 := by
      simpa [jacobiPoly,jacobiNorm] using betaExpectation_jacobi_moment a b ha hb 0
    calc
      _=betaExpectation a b ha hb (C (q.coeff 0))  := by rw [h0,jacobiPoly,one_mul,hq]; simp
      _=q.coeff 0 := by rw [show (C (q.coeff 0):ℝ[X])=q.coeff 0 • 1 by simp [smul_eq_C_mul],map_smul,hE,smul_eq_mul,mul_one]
      _=_ := by simp [h0,jacobiNorm,leadingCoeff]
  · have hd : q.eraseLead.natDegree<q.natDegree := q.eraseLead_natDegree_le.trans_lt (by omega)
    conv_lhs => arg 2; arg 2; rw [← q.eraseLead_add_C_mul_X_pow]
    simp only [mul_add,map_add]
    rw [betaExpectation_jacobi_lower _ _ ha hb _ _ hd,zero_add,
      mul_left_comm,← smul_eq_C_mul,map_smul,betaExpectation_jacobi_moment,smul_eq_mul]

private theorem jacobiPair_separates (a b : ℝ) (ha : 0<a) (hb : 0<b) (d : ℕ) (q : ℝ[X])
    (hq : q.natDegree≤d)
    (H : ∀ j≤d,betaExpectation a b ha hb (jacobiPoly a b j*q)=0) : q=0 := by
  have h := H q.natDegree hq
  rw [betaExpectation_jacobi_same_degree] at h
  exact leadingCoeff_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (jacobiNorm_pos a b ha hb _).ne')

private theorem jacobiMulX_monic (a b : ℝ) (ha : 0<a) (hb : 0<b) (n : ℕ) :
    IsMonicOfDegree (X*jacobiPoly a b n) (n+1) := by
  have hX : IsMonicOfDegree (X:ℝ[X]) 1 := by simp [isMonicOfDegree_iff]
  simpa [Nat.add_comm] using hX.mul (jacobiPoly_monic a b ha hb n)

/-- Diagonal coefficient in the monic three-term recurrence,
the expectation of multiplication by the actual coordinate. -/
def jacobiRecurrenceB (a b : ℝ) (ha : 0<a) (hb : 0<b) (n : ℕ) : ℝ :=
  betaExpectation a b ha hb (jacobiPoly a b n*(X*jacobiPoly a b n))/jacobiNorm a b n

theorem jacobiPoly_threeTerm (a b : ℝ) (ha : 0<a) (hb : 0<b) (n : ℕ) :
    X*jacobiPoly a b (n+1)=jacobiPoly a b (n+2)+
      C (jacobiRecurrenceB a b ha hb (n+1))*jacobiPoly a b (n+1)+
      C (jacobiNorm a b (n+1)/jacobiNorm a b n)*jacobiPoly a b n := by
  let p:=X*jacobiPoly a b (n+1)-jacobiPoly a b (n+2)-
      C (jacobiRecurrenceB a b ha hb (n+1))*jacobiPoly a b (n+1)-
      C (jacobiNorm a b (n+1)/jacobiNorm a b n)*jacobiPoly a b n
  have hd0 := (jacobiMulX_monic a b ha hb (n+1)).natDegree_sub_lt
    (by omega : n+1+1≠0) (jacobiPoly_monic a b ha hb (n+2))
  have hd1 := (natDegree_C_mul_le (jacobiRecurrenceB a b ha hb (n+1)) (jacobiPoly a b (n+1))).trans
    (jacobiPoly_monic a b ha hb (n+1)).natDegree_eq.le
  have hd2 := (natDegree_C_mul_le (jacobiNorm a b (n+1)/jacobiNorm a b n) (jacobiPoly a b n)).trans
    (jacobiPoly_monic a b ha hb n).natDegree_eq.le
  have hd : p.natDegree≤n+1 :=
    (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le (by omega) hd1)) (by omega))
  have hzero : p=0 := by
    apply jacobiPair_separates a b ha hb (n+1) p hd
    intro j hj
    dsimp [p]
    simp only [mul_sub,map_sub]
    rw [mul_left_comm _ (C _),mul_left_comm _ (C _)]
    simp only [← smul_eq_C_mul,map_smul,smul_eq_mul,jacobi_orthogonal]
    rw [ite_eq_right (by omega : j≠n+2),sub_zero]
    rcases lt_trichotomy j n with hlt|he|hgt
    · rw [ite_eq_right (by omega : j≠n+1),ite_eq_right (by omega : j≠n),mul_zero,mul_zero,sub_zero,sub_zero]
      rw [show jacobiPoly a b j*(X*jacobiPoly a b (n+1))=jacobiPoly a b (n+1)*(X*jacobiPoly a b j) by ring]
      apply betaExpectation_jacobi_lower a b ha hb
      rw [(jacobiMulX_monic a b ha hb j).natDegree_eq]
      omega
    · subst j
      rw [ite_eq_right (by omega : n≠n+1),ite_eq_left rfl,mul_zero,sub_zero,
        show jacobiPoly a b n*(X*jacobiPoly a b (n+1))=jacobiPoly a b (n+1)*(X*jacobiPoly a b n) by ring]
      have he := betaExpectation_jacobi_same_degree a b ha hb (X*jacobiPoly a b n)
      rw [(jacobiMulX_monic a b ha hb n).natDegree_eq,(jacobiMulX_monic a b ha hb n).leadingCoeff_eq,one_mul] at he
      rw [he,div_mul_cancel₀ _ (jacobiNorm_pos a b ha hb n).ne',sub_self]
    · have he : j=n+1 := by omega
      subst j
      rw [ite_eq_left rfl,ite_eq_right (by omega : n+1≠n),mul_zero,sub_zero]
      rw [jacobiRecurrenceB,div_mul_cancel₀ _ (jacobiNorm_pos a b ha hb (n+1)).ne',sub_self]
  dsimp [p] at hzero
  linear_combination hzero


end TruthMines.Core.Probability.GaussianSpectral
