/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.DyadicHeatFilter
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Tactic

/-! # The normalized multiscale Chebyshev cutoff

The cutoff product, capped dyadic shells and positive integer degrees
are those of the cascade. The exponential estimate keeps its prefactor
and the loss from the floor, rather than asserting the uncapped
asymptotic exponent for every shell.
-/
@[expose] public noncomputable section
set_option autoImplicit false
open Finset Polynomial Polynomial.Chebyshev
open scoped InnerProductSpace
namespace TruthMines.Results.YangMills4DMassGap

def cascadeLinear (δ:ℝ):ℝ[X] := C (2/(1-δ))*X-1

def cascadeArgument (δ q:ℝ):ℝ := 2*q/(1-δ)-1

def cascadeCutoff (δ:ℝ)(r:ℕ):ℝ[X] :=
  C ((T ℝ (r:ℤ)).eval (cascadeArgument δ 1))⁻¹ *
    (T ℝ (r:ℤ)).comp (cascadeLinear δ)

theorem cascadeCutoff_eval (δ:ℝ)(r:ℕ)(q:ℝ):
    (cascadeCutoff δ r).eval q=
      (T ℝ (r:ℤ)).eval (cascadeArgument δ q) /
        (T ℝ (r:ℤ)).eval (cascadeArgument δ 1) := by
  simp [cascadeCutoff,cascadeLinear,cascadeArgument,div_eq_mul_inv,mul_comm,mul_left_comm]

theorem cascadeArgument_one_ge {δ:ℝ}(hδ:0≤δ)(hδ':δ<1):
    1≤cascadeArgument δ 1 := by
  unfold cascadeArgument
  have h:2≤2/(1-δ):=(le_div_iff₀ (by linarith)).mpr (by linarith)
  linarith

theorem cascadeCutoff_eval_one {δ:ℝ}(hδ:0≤δ)(hδ':δ<1)(r:ℕ):
    (cascadeCutoff δ r).eval 1=1 := by
  rw [cascadeCutoff_eval]
  exact div_self (by have := one_le_eval_T_real (r:ℤ) (cascadeArgument_one_ge hδ hδ'); linarith)

theorem cascadeCutoff_degree_le (δ:ℝ)(r:ℕ):(cascadeCutoff δ r).natDegree≤r := by
  unfold cascadeCutoff
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C,zero_add]
  refine natDegree_comp_le.trans ?_
  rw [natDegree_T,Int.natAbs_natCast]
  have hlin:(cascadeLinear δ).natDegree≤1:=by
    unfold cascadeLinear
    refine (natDegree_sub_le _ _).trans (max_le ?_ (by simp))
    exact natDegree_mul_le.trans (by simp)
  exact (Nat.mul_le_mul_left _ hlin).trans_eq (mul_one r)

private theorem T_eval_mono_nonnegative (r:ℕ){x y:ℝ}(hx:1≤x)(hxy:x≤y):
    (T ℝ (r:ℤ)).eval x≤(T ℝ (r:ℤ)).eval y := by
  have hy:=hx.trans hxy
  have ha:Real.arcosh x≤Real.arcosh y:=
    (Real.arcosh_le_arcosh (by linarith) (by linarith)).mpr hxy
  rw [←Real.cosh_arcosh hx,←Real.cosh_arcosh hy,T_real_cosh,T_real_cosh]
  apply Real.cosh_le_cosh.mpr
  rw [abs_of_nonneg (mul_nonneg (by positivity) (Real.arcosh_nonneg hx)),
    abs_of_nonneg (mul_nonneg (by positivity) (Real.arcosh_nonneg hy))]
  exact mul_le_mul_of_nonneg_left ha (by positivity)

/-- On the complete positive spectral interval the normalized factor
has absolute value at most one. -/
theorem cascadeCutoff_abs_le_one {δ q:ℝ}(hδ:0≤δ)(hδ':δ<1)
    (r:ℕ)(hq:0≤q)(hq':q≤1):|(cascadeCutoff δ r).eval q|≤1 := by
  have hden:=one_le_eval_T_real (r:ℤ) (cascadeArgument_one_ge hδ hδ')
  have hd:0<1-δ:=by linarith
  have hlow:-1≤cascadeArgument δ q:=by
    unfold cascadeArgument
    have :0≤2*q/(1-δ):=div_nonneg (by positivity) hd.le
    linarith
  have hhigh:cascadeArgument δ q≤cascadeArgument δ 1:=by
    unfold cascadeArgument
    exact sub_le_sub_right (div_le_div_of_nonneg_right (by linarith) hd.le) _
  rw [cascadeCutoff_eval,abs_div,abs_of_nonneg (by linarith : 0≤(T ℝ (r:ℤ)).eval (cascadeArgument δ 1))]
  apply (div_le_iff₀ (by linarith)).mpr
  rw [one_mul]
  by_cases hx:cascadeArgument δ q≤1
  · exact (abs_eval_T_real_le_one (r:ℤ) (abs_le.mpr ⟨hlow,hx⟩)).trans hden
  · have hx':1≤cascadeArgument δ q:=le_of_not_ge hx
    rw [abs_of_nonneg (by linarith [one_le_eval_T_real (r:ℤ) hx'])]
    exact T_eval_mono_nonnegative r hx' hhigh

private theorem cascade_arcosh_ge_sqrt {δ:ℝ}(hδ:0≤δ)(hδ':δ<1):
    Real.sqrt δ≤Real.arcosh (cascadeArgument δ 1) := by
  let a:=Real.sqrt δ
  have ha:0≤a:=Real.sqrt_nonneg _
  have ha2:a^2=δ:=Real.sq_sqrt hδ
  have ha1:a<1:=by nlinarith
  have hd:0<1-δ:=by linarith
  have hsq : (cascadeArgument δ 1)^2-1=(2*a/(1-δ))^2 := by
    unfold cascadeArgument
    field_simp [hd.ne']
    nlinarith
  have he:cascadeArgument δ 1+2*a/(1-δ)=(1+a)/(1-a):=by
    unfold cascadeArgument
    field_simp [hd.ne',show 1-a≠0 by linarith]
    nlinarith
  rw [Real.arcosh,hsq,Real.sqrt_sq (div_nonneg (by positivity) hd.le),he,
    Real.log_div (by positivity : 1+a≠0) (by linarith : 1-a≠0)]
  have H:=Real.log_le_sub_one_of_pos (show 0<1-a by linarith)
  have H':=Real.log_nonneg (show 1≤1+a by linarith)
  change a≤_
  linarith

/-- A conservative exact exponential shell estimate, valid for every
integer degree and including the factor two. -/
theorem cascadeCutoff_shell_bound {δ q:ℝ}(hδ:0≤δ)(hδ':δ<1)
    (r:ℕ)(hq:0≤q)(hq':q≤1-δ):
    |(cascadeCutoff δ r).eval q|≤2*Real.exp (-(r:ℝ)*Real.sqrt δ) := by
  have hden:=one_le_eval_T_real (r:ℤ) (cascadeArgument_one_ge hδ hδ')
  have hd:0<1-δ:=by linarith
  have harg:|cascadeArgument δ q|≤1:=by
    apply abs_le.mpr
    unfold cascadeArgument
    constructor
    · have H:0≤2*q/(1-δ):=div_nonneg (by positivity) hd.le
      linarith
    · have H:2*q/(1-δ)≤2:=(div_le_iff₀ hd).mpr (by linarith)
      linarith
  have hD:Real.exp ((r:ℝ)*Real.sqrt δ)/2≤(T ℝ (r:ℤ)).eval (cascadeArgument δ 1):=by
    rw [← Real.cosh_arcosh (cascadeArgument_one_ge hδ hδ'),T_real_cosh,Int.cast_natCast,Real.cosh_eq]
    have he:=Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (cascade_arcosh_ge_sqrt hδ hδ') (by positivity : (0:ℝ)≤r))
    exact div_le_div_of_nonneg_right (he.trans (le_add_of_nonneg_right
      (Real.exp_pos (-((r:ℝ)*Real.arcosh (cascadeArgument δ 1)))).le)) (by norm_num)
  rw [cascadeCutoff_eval,abs_div,abs_of_nonneg (by linarith : 0≤(T ℝ (r:ℤ)).eval (cascadeArgument δ 1))]
  calc
    _ ≤ 1/(T ℝ (r:ℤ)).eval (cascadeArgument δ 1) :=
      div_le_div_of_nonneg_right (abs_eval_T_real_le_one (r:ℤ) harg) (by linarith)
    _ ≤ 1/(Real.exp ((r:ℝ)*Real.sqrt δ)/2) :=
      one_div_le_one_div_of_le (by positivity) hD
    _ = _ := by rw [neg_mul,Real.exp_neg]; ring

/-- Shell spacing, including the cap at one half. -/
def cascadeDelta (c L:ℝ)(k:ℕ):ℝ := min (1/2) (c*4^k/L^2)

/-- Exact integer rounding of the source degree, using sqrt(2)^k
for 2^(k/2). -/
def cascadeDegree (ε L:ℝ)(k:ℕ):ℕ :=
  max 1 ⌊ε*L/(Real.sqrt 2)^k⌋₊

def cascadePolynomial (c ε L:ℝ)(K:ℕ):ℝ[X] :=
  ∏ k ∈ range (K+1), cascadeCutoff (cascadeDelta c L k) (cascadeDegree ε L k)

def cascadeFirstCap (c L:ℝ)(K:ℕ):Prop :=
  1/2≤c*4^K/L^2 ∧ ∀k<K,c*4^k/L^2<1/2

theorem exists_cascadeFirstCap {c L:ℝ}(hc:0<c)(hL:0<L):
    ∃K:ℕ,cascadeFirstCap c L K := by
  obtain ⟨n,hn⟩:=pow_unbounded_of_one_lt (L^2/(2*c)) (by norm_num : (1:ℝ)<4)
  have he:∃k:ℕ,1/2≤c*4^k/L^2:=by
    refine ⟨n,(le_div_iff₀ (by positivity)).mpr ?_⟩
    have H: L^2 < (4:ℝ)^n*(2*c):=(div_lt_iff₀ (by positivity)).mp hn
    nlinarith
  classical
  refine ⟨Nat.find he,Nat.find_spec he,?_⟩
  intro k hk
  exact lt_of_not_ge (Nat.find_min he hk)

theorem cascadeDelta_positive {c L:ℝ}(hc:0<c)(hL:0<L)(k:ℕ):0<cascadeDelta c L k := by
  unfold cascadeDelta
  exact lt_min (by norm_num) (by positivity)

theorem cascadeDelta_le_half (c L:ℝ)(k:ℕ):cascadeDelta c L k≤1/2:=min_le_left _ _

theorem cascadePolynomial_degree_le (c ε L:ℝ)(K:ℕ):
    (cascadePolynomial c ε L K).natDegree≤∑k∈range (K+1),cascadeDegree ε L k := by
  unfold cascadePolynomial
  exact (natDegree_prod_le _ _).trans (sum_le_sum fun _ _=>cascadeCutoff_degree_le _ _)

theorem cascadePolynomial_eval_one {c L:ℝ}(hc:0<c)(hL:0<L)(ε:ℝ)(K:ℕ):
    (cascadePolynomial c ε L K).eval 1=1 := by
  unfold cascadePolynomial
  rw [eval_prod]
  exact prod_eq_one fun k _=>cascadeCutoff_eval_one (cascadeDelta_positive hc hL k).le
    (lt_of_le_of_lt (cascadeDelta_le_half c L k) (by norm_num)) _

theorem cascadePolynomial_abs_le_one {c L q:ℝ}(hc:0<c)(hL:0<L)(ε:ℝ)(K:ℕ)
    (hq:0≤q)(hq':q≤1):|(cascadePolynomial c ε L K).eval q|≤1 := by
  unfold cascadePolynomial
  rw [eval_prod,abs_prod]
  exact prod_le_one₀ (fun _ _=>abs_nonneg _) (fun k _=>cascadeCutoff_abs_le_one
    (cascadeDelta_positive hc hL k).le
    (lt_of_le_of_lt (cascadeDelta_le_half c L k) (by norm_num)) _ hq hq')

theorem cascadePolynomial_abs_le_shell {c L q:ℝ}(hc:0<c)(hL:0<L)(ε:ℝ)
    {K k:ℕ}(hk:k≤K)(hq:0≤q)(hq':q≤1-cascadeDelta c L k):
    |(cascadePolynomial c ε L K).eval q|≤
      2*Real.exp (-(cascadeDegree ε L k:ℝ)*Real.sqrt (cascadeDelta c L k)) := by
  have hq1:q≤1:=by linarith [cascadeDelta_positive hc hL k]
  unfold cascadePolynomial
  rw [eval_prod,abs_prod,←mul_prod_erase _ _ (mem_range.mpr (Nat.lt_succ_of_le hk))]
  have H:(∏ j ∈ (range (K+1)).erase k,|(cascadeCutoff (cascadeDelta c L j)
      (cascadeDegree ε L j)).eval q|)≤1:=
    prod_le_one₀ (fun _ _=>abs_nonneg _) (fun j _=>cascadeCutoff_abs_le_one
      (cascadeDelta_positive hc hL j).le
      (lt_of_le_of_lt (cascadeDelta_le_half c L j) (by norm_num)) _ hq hq1)
  exact (mul_le_of_le_one_right (abs_nonneg _) H).trans
    (cascadeCutoff_shell_bound (cascadeDelta_positive hc hL k).le
      (lt_of_le_of_lt (cascadeDelta_le_half c L k) (by norm_num)) _ hq hq')

section Operator
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem norm_cascadePolynomial_le_one (Q:H→L[ℂ]H)(hQ₀:0≤Q)(hQ₁:Q≤1)
    {c L:ℝ}(hc:0<c)(hL:0<L)(ε:ℝ)(K:ℕ):‖aeval Q (cascadePolynomial c ε L K)‖≤1 := by
  rcases subsingleton_or_nontrivial H with h | h
  · have hz:aeval Q (cascadePolynomial c ε L K)=0:=Subsingleton.elim _ _
    simp [hz]
  have hnorm:‖Q‖≤1:=(CStarAlgebra.norm_le_one_iff_of_nonneg Q hQ₀).mpr hQ₁
  rw [←cfc_polynomial _ _ (IsSelfAdjoint.of_nonneg hQ₀)]
  apply norm_cfc_le (by norm_num)
  intro x hx
  have hx0:=spectrum_nonneg_of_nonneg hQ₀ hx
  have hx1:x≤1:=(le_abs_self _).trans (by rw [←Real.norm_eq_abs]; exact (spectrum.norm_le_norm_of_mem hx).trans hnorm)
  simpa only [Real.norm_eq_abs] using cascadePolynomial_abs_le_one hc hL ε K hx0 hx1

omit [CompleteSpace H] in
theorem cascadePolynomial_fixed_vector (Q:H→L[ℂ]H)(e:H)(he:Q e=e)
    {c L:ℝ}(hc:0<c)(hL:0<L)(ε:ℝ)(K:ℕ):
    (aeval Q (cascadePolynomial c ε L K)) e=e := by
  have hp(j:ℕ):(Q^j) e=e:=by
    induction j with
    | zero=>simp
    | succ j ih=>rw [pow_succ',mul_apply_eq_comp,ih,he]
  rw [aeval_eq_sum_range]
  simp only [_root_.sum_apply,smul_apply,hp,←Finset.sum_smul]
  have hcoeff:=(eval_eq_sum_range (p:=cascadePolynomial c ε L K) (1:ℝ)).symm.trans
    (cascadePolynomial_eval_one hc hL ε K)
  simp only [one_pow,mul_one] at hcoeff
  rw [hcoeff,one_smul]

end Operator
end TruthMines.Results.YangMills4DMassGap
end
