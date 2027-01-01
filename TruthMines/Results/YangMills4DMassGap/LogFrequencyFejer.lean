/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.DyadicCascadeChebyshev
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Tactic

/-! # Exact polynomial Fejér window and logarithmic Chebyshev cutoff

Both factors are polynomials, including the removable point at zero.
The degree is explicit for use with finite propagation. The estimates
are on the genuine spectral interval [0,1/2].
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Polynomial Polynomial.Chebyshev
open TruthMines.Results.YangMills4DMassGap
namespace TruthMines.Results.YangMills4DMassGap.LogFrequency

def fejerNumerator (j:ℕ):ℝ[X]:=
  1-(T ℝ (j:ℤ)).comp (1-C 2*X)

def fejerPolynomial (j:ℕ):ℝ[X]:=
  C (1/(2*(j:ℝ)^2))*(fejerNumerator j).divX

theorem fejerNumerator_zero (j:ℕ):(fejerNumerator j).eval 0=0:=by
  simp [fejerNumerator]

theorem fejerPolynomial_degree (j:ℕ):(fejerPolynomial j).natDegree≤j-1:=by
  unfold fejerPolynomial
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C,zero_add,natDegree_divX_eq_natDegree_tsub_one]
  apply Nat.sub_le_sub_right
  unfold fejerNumerator
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · simp
  · calc
      _≤(T ℝ (j:ℤ)).natDegree*(1-C 2*X:ℝ[X]).natDegree:=natDegree_comp_le
      _≤j*1:=Nat.mul_le_mul (by simp [natDegree_T]) (by
        refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · simp
        · exact natDegree_mul_le.trans (by simp))
      _=j:=Nat.mul_one _

theorem fejerPolynomial_eval_zero {j:ℕ}(hj:0<j):(fejerPolynomial j).eval 0=1:=by
  have hz:((fejerNumerator j).divX).eval 0=((fejerNumerator j).derivative).eval 0:=by
    rw [←coeff_zero_eq_eval_zero,←coeff_zero_eq_eval_zero,coeff_divX,coeff_derivative]
    simp
  have hder:((fejerNumerator j).derivative).eval 0=2*(j:ℝ)^2:=by
    unfold fejerNumerator
    simp [derivative_comp,derivative_T_eval_one]
  have hjR:0<(j:ℝ):=by exact_mod_cast hj
  simp only [fejerPolynomial,eval_mul,eval_C,hz,hder]
  field_simp [hjR.ne']

theorem fejerPolynomial_eval {j:ℕ}{s:ℝ}(hs:0<s):
    (fejerPolynomial j).eval s=
      (1-(T ℝ (j:ℤ)).eval (1-2*s))/(2*(j:ℝ)^2*s):=by
  have he:=congrArg (Polynomial.eval s) (X_mul_divX_add (fejerNumerator j))
  have hz:(fejerNumerator j).coeff 0=0:=by rw [coeff_zero_eq_eval_zero,fejerNumerator_zero]
  rw [hz] at he
  simp only [eval_add,eval_mul,eval_X,eval_C,add_zero] at he
  unfold fejerPolynomial
  rw [eval_mul,eval_C]
  have hs':(fejerNumerator j).divX.eval s=(fejerNumerator j).eval s/s:=
    (eq_div_iff hs.ne').mpr (by linarith)
  rw [hs',fejerNumerator,eval_sub,eval_comp,eval_one,eval_sub,eval_mul,eval_C,eval_X]
  simp only [eval_one]
  ring

private theorem sin_nat_mul_abs_le (j:ℕ)(x:ℝ):
    |Real.sin ((j:ℝ)*x)|≤(j:ℝ)*|Real.sin x|:=by
  induction j with
  | zero=>simp
  | succ j ih=>
    rw [Nat.cast_succ,add_mul,one_mul,Real.sin_add]
    calc
      _≤|Real.sin ((j:ℝ)*x)*Real.cos x|+|Real.cos ((j:ℝ)*x)*Real.sin x|:=abs_add_le _ _
      _≤(j:ℝ)*|Real.sin x|+|Real.sin x|:=by
        simp only [abs_mul]
        exact add_le_add
          ((mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans ih)
          (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _))
      _=_:=by ring

theorem fejerPolynomial_trig {j:ℕ}(_hj:0<j){s:ℝ}(hs:0<s)(hs1:s≤1):
    (fejerPolynomial j).eval s=
      Real.sin ((j:ℝ)*Real.arcsin (Real.sqrt s))^2/((j:ℝ)^2*s):=by
  let x:=Real.arcsin (Real.sqrt s)
  have hroot:Real.sqrt s≤1:=Real.sqrt_le_one.mpr hs1
  have hx:Real.sin x=Real.sqrt s:=Real.sin_arcsin (by linarith [Real.sqrt_nonneg s]) hroot
  have hcos:Real.cos (2*x)=1-2*s:=by
    rw [Real.cos_two_mul',hx,Real.sq_sqrt hs.le]
    nlinarith [Real.sin_sq_add_cos_sq x, congrArg (fun z:ℝ=>z^2) hx,Real.sq_sqrt hs.le]
  have hnum:1-(T ℝ (j:ℤ)).eval (1-2*s)=2*Real.sin ((j:ℝ)*x)^2:=by
    rw [←hcos,T_real_cos]
    push_cast
    rw [show (j:ℝ)*(2*x)=2*((j:ℝ)*x) by ring,Real.cos_two_mul']
    nlinarith [Real.sin_sq_add_cos_sq ((j:ℝ)*x)]
  rw [fejerPolynomial_eval hs,hnum]
  ring

theorem fejerPolynomial_nonneg {j:ℕ}(hj:0<j){s:ℝ}(hs:s∈Icc (0:ℝ) 1):
    0≤(fejerPolynomial j).eval s:=by
  rcases eq_or_lt_of_le hs.1 with h0|hp
  · rw [←h0,fejerPolynomial_eval_zero hj];norm_num
  · rw [fejerPolynomial_trig hj hp hs.2];positivity

theorem fejerPolynomial_le_one {j:ℕ}(hj:0<j){s:ℝ}(hs:s∈Icc (0:ℝ) 1):
    (fejerPolynomial j).eval s≤1:=by
  rcases eq_or_lt_of_le hs.1 with h0|hp
  · rw [←h0,fejerPolynomial_eval_zero hj]
  · rw [fejerPolynomial_trig hj hp hs.2]
    have hjR:0<(j:ℝ):=by exact_mod_cast hj
    apply (div_le_one (mul_pos (sq_pos_of_pos hjR) hp)).mpr
    have H:=sin_nat_mul_abs_le j (Real.arcsin (Real.sqrt s))
    rw [Real.sin_arcsin (by linarith [Real.sqrt_nonneg s]) (Real.sqrt_le_one.mpr hs.2),
      abs_of_nonneg (Real.sqrt_nonneg _)] at H
    have H2:=pow_le_pow_left₀ (abs_nonneg _) H 2
    rwa [sq_abs,mul_pow,Real.sq_sqrt hp.le] at H2

theorem fejerPolynomial_tail {j:ℕ}(hj:0<j){s:ℝ}(hs:0<s)(hs1:s≤1):
    (fejerPolynomial j).eval s≤1/((j:ℝ)^2*s):=by
  rw [fejerPolynomial_trig hj hs hs1]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [←sq_abs]
  simpa using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_one _) 2

/-- The window decays like (1+L²s)^(-1) when the Fejér index is
at least cL. This includes the value at s=0. -/
theorem fejerPolynomial_scaled {j:ℕ}(hj:0<j){L c s:ℝ}(hL:0<L)(hc:0<c)
    (hscale:c*L≤j)(hs:s∈Icc (0:ℝ) 1):
    (fejerPolynomial j).eval s≤(1+c⁻¹^2)/(1+L^2*s):=by
  have hjR:0<(j:ℝ):=by exact_mod_cast hj
  apply (le_div_iff₀ (by positivity [hs.1])).mpr
  have H1:=fejerPolynomial_le_one hj hs
  have hnon:=fejerPolynomial_nonneg hj hs
  have hrat:L^2/(j:ℝ)^2≤c⁻¹^2:=by
    have H:=pow_le_pow_left₀ (mul_nonneg hc.le hL.le) hscale 2
    rw [inv_pow,←one_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    simpa [mul_pow,mul_comm,mul_left_comm,mul_assoc] using H
  have H2:(fejerPolynomial j).eval s*L^2*s≤c⁻¹^2:=by
    rcases eq_or_lt_of_le hs.1 with he|hp
    · rw [←he,mul_zero];positivity
    · have H:=mul_le_mul_of_nonneg_right (fejerPolynomial_tail hj hp hs.2) (by positivity : 0≤L^2*s)
      have he:1/((j:ℝ)^2*s)*(L^2*s)=L^2/(j:ℝ)^2:=by field_simp [hjR.ne',hp.ne']
      rw [he] at H
      simpa [mul_assoc] using H.trans hrat
  nlinarith

def logCutoff (eta:ℝ)(d:ℕ):ℝ[X]:=
  (cascadeCutoff (2*eta) d).comp (1-C 2*X)

def logFrequencyPolynomial (eta:ℝ)(d j q:ℕ):ℝ[X]:=
  logCutoff eta d*fejerPolynomial j^q

theorem logCutoff_eval (eta:ℝ)(d:ℕ)(s:ℝ):
    (logCutoff eta d).eval s=(cascadeCutoff (2*eta) d).eval (1-2*s):=by
  simp [logCutoff]

theorem logCutoff_degree (eta:ℝ)(d:ℕ):(logCutoff eta d).natDegree≤d:=by
  unfold logCutoff
  refine natDegree_comp_le.trans ?_
  calc
    _≤d*1:=Nat.mul_le_mul (cascadeCutoff_degree_le _ _) (by
      refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · simp
      · exact natDegree_mul_le.trans (by simp))
    _=d:=Nat.mul_one _

theorem logFrequencyPolynomial_degree (eta:ℝ)(d j q:ℕ):
    (logFrequencyPolynomial eta d j q).natDegree≤d+q*(j-1):=by
  unfold logFrequencyPolynomial
  refine natDegree_mul_le.trans (add_le_add (logCutoff_degree _ _) ?_)
  exact natDegree_pow_le.trans (by gcongr;exact fejerPolynomial_degree _)

theorem logFrequencyPolynomial_zero {eta:ℝ}(he:0≤eta)(he1:eta<1/2)(d:ℕ){j:ℕ}(hj:0<j)(q:ℕ):
    (logFrequencyPolynomial eta d j q).eval 0=1:=by
  simp only [logFrequencyPolynomial,eval_mul,eval_pow,logCutoff_eval,mul_zero,sub_zero]
  rw [cascadeCutoff_eval_one (by positivity) (by linarith),fejerPolynomial_eval_zero hj]
  simp

theorem logCutoff_abs_le_one {eta s:ℝ}(he:0≤eta)(he1:eta<1/2)(d:ℕ)(hs:s∈Icc (0:ℝ) (1/2)):
    |(logCutoff eta d).eval s|≤1:=by
  rw [logCutoff_eval]
  exact cascadeCutoff_abs_le_one (by positivity) (by linarith) (q:=1-2*s) d (by linarith [hs.1,hs.2]) (by linarith [hs.1,hs.2])

theorem logCutoff_tail {eta s:ℝ}(he:0≤eta)(he1:eta<1/2)(d:ℕ)(hs:eta≤s)(hs1:s≤1/2):
    |(logCutoff eta d).eval s|≤2*Real.exp (-(d:ℝ)*Real.sqrt (2*eta)):=by
  rw [logCutoff_eval]
  exact cascadeCutoff_shell_bound (by positivity) (by linarith) (q:=1-2*s) d (by linarith) (by linarith)

theorem logFrequencyPolynomial_scaled {eta s L c:ℝ}(he:0≤eta)(he1:eta<1/2)
    (d:ℕ){j:ℕ}(hj:0<j)(q:ℕ)(hL:0<L)(hc:0<c)(hscale:c*L≤j)
    (hs:s∈Icc (0:ℝ) (1/2)):
    |(logFrequencyPolynomial eta d j q).eval s|≤((1+c⁻¹^2)/(1+L^2*s))^q:=by
  have hs':s∈Icc (0:ℝ) 1:=⟨hs.1,by linarith [hs.2]⟩
  simp only [logFrequencyPolynomial,eval_mul,eval_pow,abs_mul,abs_pow,abs_of_nonneg (fejerPolynomial_nonneg hj hs')]
  exact (mul_le_of_le_one_left (by positivity [fejerPolynomial_nonneg hj hs'])
    (logCutoff_abs_le_one he he1 d hs)).trans
    (pow_le_pow_left₀ (fejerPolynomial_nonneg hj hs') (fejerPolynomial_scaled hj hL hc hscale hs') _)

theorem logFrequencyPolynomial_tail {eta s:ℝ}(he:0≤eta)(he1:eta<1/2)
    (d:ℕ){j:ℕ}(hj:0<j)(q:ℕ)(hs:eta≤s)(hs1:s≤1/2):
    |(logFrequencyPolynomial eta d j q).eval s|≤2*Real.exp (-(d:ℝ)*Real.sqrt (2*eta)):=by
  have hs':s∈Icc (0:ℝ) 1:=⟨he.trans hs,by linarith⟩
  simp only [logFrequencyPolynomial,eval_mul,eval_pow,abs_mul,abs_pow,abs_of_nonneg (fejerPolynomial_nonneg hj hs')]
  exact (mul_le_of_le_one_right (abs_nonneg _)
    (pow_le_one₀ (fejerPolynomial_nonneg hj hs') (fejerPolynomial_le_one hj hs'))).trans
      (logCutoff_tail he he1 d hs hs1)

end TruthMines.Results.YangMills4DMassGap.LogFrequency
end
