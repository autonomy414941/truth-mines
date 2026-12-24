/-
SPDX-License-Identifier: Apache-2.0
Selected quantitative Taylor coefficient and residue arguments adapted from
openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
lean/OAI/NumberTheory/PrimeGaps/TaylorBounds.lean (Apache 2.0).
Only the analytic coefficient argument is reused, not its external character model.
-/
module

public import Mathlib.NumberTheory.LSeries.Positivity
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Growth
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # A quantitative residue lower bound from positive Dirichlet-series coefficients

This is the classical Taylor coefficient argument used in Siegel's theorem.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Analytic

open Complex Filter Topology Set Finset DirichletCharacter Metric
open scoped Classical ContDiff

private theorem power_series_tail_bound {a : ℕ → ℝ} {M r z : ℝ}
    (hr : 0 < r) (hz : 0 ≤ z) (hzr : z < r)
    (hb : ∀ n, |a n| ≤ M/r^n) (N : ℕ) :
    |∑' n : ℕ, a (n+N)*z^(n+N)| ≤ M*(z/r)^N/(1-z/r) := by
  have hρ : 0 ≤ z/r := div_nonneg hz hr.le
  have hρ1 : z/r < 1 := (div_lt_one hr).mpr hzr
  have hg := (summable_geometric_of_lt_one hρ hρ1).mul_left (M*(z/r)^N)
  have hbound (n : ℕ) : ‖a (n+N)*z^(n+N)‖ ≤ (M*(z/r)^N)*(z/r)^n := by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hz _)]
    calc
      _ ≤ (M/r^(n+N))*z^(n+N) := mul_le_mul_of_nonneg_right (hb _) (pow_nonneg hz _)
      _ = M*(z/r)^(n+N) := by rw [div_pow]; ring
      _ = _ := by rw [pow_add]; ring
  have hn := hg.of_nonneg_of_le (fun n => norm_nonneg _) hbound
  calc
    _ = ‖∑' n : ℕ, a (n+N)*z^(n+N)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' n : ℕ, ‖a (n+N)*z^(n+N)‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' n : ℕ, (M*(z/r)^N)*(z/r)^n := hn.tsum_le_tsum hbound hg
    _ = _ := by rw [tsum_mul_left,tsum_geometric_of_lt_one hρ hρ1]; rfl

private theorem residue_lower_bound_of_taylor {a : ℕ → ℝ} {R M r z : ℝ} {N : ℕ}
    (hr : 0 < r) (hz : 1 < z) (hzr : z < r)
    (hb : ∀ n, |a n| ≤ M/r^n) (ha0 : 1-R ≤ a 0)
    (ha : ∀ n, -R ≤ a n) (hN : 1 ≤ N)
    (hvalue : (∑' n : ℕ, a n*z^n) ≤ R/(z-1))
    (htail : M*(z/r)^N/(1-z/r) ≤ 1/2) :
    (z-1)/2 ≤ R*z^N := by
  have heach : ∀ n, (if n=0 then 1 else (0:ℝ)) - R*z^n ≤ a n*z^n := by
    intro n
    by_cases hn : n=0
    · simpa [hn] using ha0
    · simp only [hn,↓reduceIte,zero_sub]
      nlinarith [mul_le_mul_of_nonneg_right (ha n) (pow_nonneg (zero_lt_one.trans hz).le n)]
  have hsum := Finset.sum_le_sum (s := range N) (fun n _ => heach n)
  have hzero : (∑ n ∈ range N, if n=0 then 1 else (0:ℝ)) = 1 := by
    simp [show 0 < N by omega]
  rw [sum_sub_distrib,hzero,←mul_sum] at hsum
  have htail' := power_series_tail_bound hr (zero_lt_one.trans hz).le hzr hb N
  have ht : -(1/2:ℝ) ≤ ∑' n : ℕ, a (n+N)*z^(n+N) := by
    have := (abs_le.mp (htail'.trans htail)).1
    linarith
  have hs : Summable (fun n : ℕ => a n*z^n) := by
    have hρ : 0 ≤ z/r := by positivity
    have hρ1 : z/r < 1 := (div_lt_one hr).mpr hzr
    apply ((summable_geometric_of_lt_one hρ hρ1).mul_left M).of_norm_bounded
    intro n
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg (zero_lt_one.trans hz).le _)]
    calc
      _ ≤ (M/r^n)*z^n := mul_le_mul_of_nonneg_right (hb _) (pow_nonneg (zero_lt_one.trans hz).le _)
      _ = M*(z/r)^n := by rw [div_mul_eq_mul_div,div_pow]; ring
  have hdecomp := hs.sum_add_tsum_nat_add N
  have hm : 1/2 ≤ R/(z-1)+R*(∑ n ∈ range N, z^n) := by linarith
  have hgeom := geom_sum_mul z N
  have hv := (le_div_iff₀ (sub_pos.mpr hz)).mp
    (show (1/2:ℝ) ≤ (R+R*(∑ n ∈ range N, z^n)*(z-1))/(z-1) from by
      rw [add_div,mul_div_cancel_right₀ _ (sub_pos.mpr hz).ne']
      exact hm)
  have hid : R+R*(∑ n ∈ range N, z^n)*(z-1) = R*z^N := by
    rw [mul_assoc R, hgeom]
    ring
  rw [hid] at hv
  linarith

private noncomputable def signedTaylorCoeff (H : ℂ → ℂ) (n : ℕ) : ℝ :=
  (((-1:ℂ)^n)*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2).re

private theorem signedTaylorCoeff_hasSum {H : ℂ → ℂ} {r z : ℝ}
    (hf : DifferentiableOn ℂ H (Metric.ball 2 r)) (hz : |z| < r) :
    HasSum (fun n => signedTaylorCoeff H n*z^n) (H ((2-z:ℝ):ℂ)).re := by
  have hmem : ((2-z:ℝ):ℂ) ∈ Metric.ball (2:ℂ) r := by
    rw [Metric.mem_ball,dist_eq_norm]
    have he : ((2-z:ℝ):ℂ)-(2:ℂ) = -(z:ℂ) := by push_cast; ring
    simpa [he,Complex.norm_real,Real.norm_eq_abs] using hz
  have hs := (Complex.hasSum_taylorSeries_on_ball hf hmem).map Complex.reCLM Complex.continuous_re
  change HasSum (fun n => ((n.factorial:ℂ)⁻¹ *
    ((((2-z:ℝ):ℂ)-2)^n * iteratedDeriv n H 2)).re) (H ((2-z:ℝ):ℂ)).re at hs
  convert hs using 1
  funext n
  dsimp [signedTaylorCoeff]
  have he : ((2-z:ℝ):ℂ)-(2:ℂ) = -(z:ℂ) := by push_cast; ring
  rw [he, show (-(z:ℂ))^n = (-1:ℂ)^n * (z:ℂ)^n by rw [←mul_pow]; congr 1; ring]
  have hmul : (n.factorial:ℂ)⁻¹*((-1:ℂ)^n*(z:ℂ)^n*iteratedDeriv n H 2) =
      ((-1:ℂ)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2)*(z:ℂ)^n := by ring
  rw [hmul]
  simp only [←Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero]

private theorem signedTaylorCoeff_norm_bound {H : ℂ → ℂ} {r M : ℝ} (hr : 0 < r)
    (hf : DiffContOnCl ℂ H (Metric.ball 2 r))
    (hb : ∀ s ∈ Metric.sphere 2 r, ‖H s‖ ≤ M) (n : ℕ) :
    |signedTaylorCoeff H n| ≤ M/r^n := by
  have hder := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hf hb
  have hfact : (n.factorial:ℝ) ≠ 0 := by positivity
  calc
    _ ≤ ‖(-1:ℂ)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2‖ := Complex.abs_re_le_norm _
    _ = (n.factorial:ℝ)⁻¹*‖iteratedDeriv n H 2‖ := by simp [norm_pow]
    _ ≤ (n.factorial:ℝ)⁻¹*((n.factorial:ℝ)*M/r^n) := by gcongr
    _ = _ := by field_simp

private theorem signedTaylorCoeff_pole (R : ℝ) (n : ℕ) :
    signedTaylorCoeff (fun s : ℂ => (R:ℂ)/(s-1)) n = R := by
  unfold signedTaylorCoeff
  simp only [div_eq_mul_inv,iteratedDeriv_const_mul_field]
  have hi : iteratedDeriv n (fun s : ℂ => (s-1)⁻¹) 2 = (-1:ℂ)^n*n.factorial := by
    rw [iteratedDeriv_eq_iterate]
    simpa only [one_mul,one_pow, show (2:ℂ)-1=1 by norm_num, one_zpow,mul_one] using
      congrFun (iter_deriv_inv_linear_sub n (1:ℂ) 1) 2
  rw [hi]
  have hf : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hp : (-1:ℂ)^n*(-1:ℂ)^n = 1 := by rw [←mul_pow]; simp
  have he : (-1:ℂ)^n*(n.factorial:ℂ)⁻¹*((R:ℂ)*((-1:ℂ)^n*n.factorial)) = R := by
    calc
      _ = ((-1:ℂ)^n*(-1:ℂ)^n)*(R:ℂ)*((n.factorial:ℂ)⁻¹*n.factorial) := by ring
      _ = _ := by rw [hp,inv_mul_cancel₀ hf]; ring
  rw [he,Complex.ofReal_re]

private theorem signedTaylorCoeff_sub {F G : ℂ → ℂ} (hF : AnalyticAt ℂ F 2)
    (hG : AnalyticAt ℂ G 2) (n : ℕ) :
    signedTaylorCoeff (fun s => F s-G s) n = signedTaylorCoeff F n-signedTaylorCoeff G n := by
  unfold signedTaylorCoeff
  have hd := iteratedDeriv_sub (n:=n) hF.contDiffAt hG.contDiffAt
  change iteratedDeriv n (fun s => F s-G s) 2 = _ at hd
  rw [hd,mul_sub,Complex.sub_re]

open scoped ComplexOrder in
private theorem signedTaylorCoeff_LSeries_nonneg {a : ℕ → ℂ} (ha : ∀ n, 0 ≤ a n)
    (hc : LSeries.abscissaOfAbsConv a < (2:ℝ)) (n : ℕ) :
    0 ≤ signedTaylorCoeff (LSeries a) n := by
  have h := LSeries.iteratedDeriv_alternating ha hc n
  have hf : (0:ℝ) ≤ (n.factorial:ℝ)⁻¹ := by positivity
  have hr := (Complex.nonneg_iff.mp h).1
  unfold signedTaylorCoeff
  have he : (-1:ℂ)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n (LSeries a) 2 =
      (n.factorial:ℂ)⁻¹*((-1:ℂ)^n*iteratedDeriv n (LSeries a) 2) := by ring
  rw [he]
  simpa using mul_nonneg hf hr

open scoped ComplexOrder in
private theorem LSeries_two_re_ge_one {a : ℕ → ℂ} (ha : ∀ n, 0 ≤ a n)
    (ha1 : 1 ≤ a 1) (hc : LSeries.abscissaOfAbsConv a < (2:ℝ)) :
    1 ≤ (LSeries a 2).re := by
  have hs : LSeriesSummable a 2 := LSeriesSummable_of_abscissaOfAbsConv_lt_re (by simpa using hc)
  have hl := hs.le_tsum 1 (fun n _ => LSeries.term_nonneg (ha n) 2)
  have hterm : LSeries.term a 2 1 = a 1 := by simp
  rw [hterm] at hl
  exact (Complex.le_def.mp (ha1.trans hl)).1

open scoped ComplexOrder in
private theorem signedTaylorCoeff_regular_nonneg {H : ℂ → ℂ} {a : ℕ → ℂ} {R : ℝ}
    (ha : ∀ n, 0 ≤ a n) (ha1 : 1 ≤ a 1)
    (hc : LSeries.abscissaOfAbsConv a < (2:ℝ))
    (he : H =ᶠ[𝓝 (2:ℂ)] fun s => LSeries a s-(R:ℂ)/(s-1)) :
    1-R ≤ (H 2).re ∧ ∀ n, -R ≤ signedTaylorCoeff H n := by
  have hL : AnalyticAt ℂ (LSeries a) 2 := LSeries_analyticOnNhd a 2 (by simpa using hc)
  have hP : AnalyticAt ℂ (fun s : ℂ => (R:ℂ)/(s-1)) 2 :=
    analyticAt_const.div (analyticAt_id.sub analyticAt_const) (by norm_num)
  constructor
  · rw [he.self_of_nhds]
    have h := LSeries_two_re_ge_one ha ha1 hc
    simp only [show (2:ℂ)-1=1 by norm_num,div_one,Complex.sub_re,Complex.ofReal_re]
    linarith
  · intro n
    unfold signedTaylorCoeff
    rw [he.iteratedDeriv_eq]
    change -R ≤ signedTaylorCoeff (fun s => LSeries a s-(R:ℂ)/(s-1)) n
    rw [signedTaylorCoeff_sub hL hP,signedTaylorCoeff_pole]
    linarith [signedTaylorCoeff_LSeries_nonneg ha hc n]

private theorem residue_polynomial_lower {a : ℕ → ℝ} {R A Q z ε : ℝ}
    (hA : 0 ≤ A) (hQ : 2 ≤ Q) (hQA : 12*A ≤ Q)
    (hz : 1 < z) (hz1 : z ≤ 5/4) (hzε : 60*(z-1) ≤ ε)
    (hb : ∀ n, |a n| ≤ (A*Q^4)/(3/2)^n)
    (ha0 : 1-R ≤ a 0) (ha : ∀ n, -R ≤ a n)
    (hv : (∑' n : ℕ, a n*z^n) ≤ R/(z-1)) :
    ((z-1)/(2*z))*Q^(-ε) ≤ R := by
  have hQ0 : 0 < Q := by linarith
  have hQ1 : 1 ≤ Q := by linarith
  have hlogQ : 0 < Real.log Q := Real.log_pos (by linarith)
  have hz0 : 0 < z := by linarith
  have hlogz : 0 < Real.log z := Real.log_pos hz
  let N : ℕ := ⌈60*Real.log Q⌉₊
  have hNlo : 60*Real.log Q ≤ (N:ℝ) := Nat.le_ceil _
  have hNhi : (N:ℝ) < 60*Real.log Q+1 := Nat.ceil_lt_add_one (by positivity)
  have hN : 1 ≤ N := by
    have : 0 < (N:ℝ) := lt_of_lt_of_le (by positivity) hNlo
    exact_mod_cast (show 1 ≤ N from Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast this.ne'))
  have hρ : 0 ≤ z/(3/2) := by positivity
  have hρ1 : z/(3/2) ≤ 5/6 := by linarith
  have hlogρ : Real.log (5/6:ℝ) ≤ -(1/6:ℝ) := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5/6)
    linarith
  have hdecay : (z/(3/2))^N ≤ Q^(-10:ℝ) := by
    calc
      _ ≤ (5/6:ℝ)^N := pow_le_pow_left₀ hρ hρ1 N
      _ = Real.exp (Real.log (5/6:ℝ)*(N:ℝ)) := by
        rw [←Real.rpow_natCast,Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 5/6)]
      _ ≤ Real.exp (Real.log Q*(-10)) := by
        apply Real.exp_le_exp.mpr
        have hN0 : (0:ℝ) ≤ N := Nat.cast_nonneg N
        nlinarith [mul_le_mul_of_nonneg_right hlogρ hN0]
      _ = _ := (Real.rpow_def_of_pos hQ0 _).symm
  have htail : (A*Q^4)*(z/(3/2))^N/(1-z/(3/2)) ≤ 1/2 := by
    have hden : 0 < 1-z/(3/2) := by linarith
    have hpow : Q^4*Q^(-10:ℝ) ≤ Q⁻¹ := by
      calc
        _ = Q^(-6:ℝ) := by
          rw [←Real.rpow_natCast,←Real.rpow_add hQ0]
          norm_num
        _ ≤ Q^(-1:ℝ) := Real.rpow_le_rpow_of_exponent_le hQ1 (by norm_num)
        _ = Q⁻¹ := Real.rpow_neg_one Q
    have hp : (A*Q^4)*(z/(3/2))^N ≤ A/Q := by
      calc
        _ ≤ (A*Q^4)*Q^(-10:ℝ) := mul_le_mul_of_nonneg_left hdecay (by positivity)
        _ ≤ A*Q⁻¹ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hpow hA
        _ = _ := by rw [div_eq_mul_inv]
    have hAQ : A/Q ≤ 1/12 := (div_le_iff₀ hQ0).mpr (by linarith)
    apply (div_le_iff₀ hden).mpr
    nlinarith
  have hres := residue_lower_bound_of_taylor (by norm_num : (0:ℝ) < 3/2) hz (by linarith : z < 3/2) hb ha0 ha hN hv htail
  have hzpow : z^N ≤ z*Q^ε := by
    have hlogz' : 60*Real.log z ≤ ε := by
      have := Real.log_le_sub_one_of_pos hz0
      linarith
    calc
      _ = Real.exp (Real.log z*(N:ℝ)) := by rw [←Real.rpow_natCast,Real.rpow_def_of_pos hz0]
      _ ≤ Real.exp (Real.log z+(Real.log Q)*ε) := by
        apply Real.exp_le_exp.mpr
        have h1 := mul_le_mul_of_nonneg_left hNhi.le hlogz.le
        have h2 := mul_le_mul_of_nonneg_left hlogz' hlogQ.le
        nlinarith
      _ = _ := by rw [Real.exp_add,Real.exp_log hz0,Real.rpow_def_of_pos hQ0]
  have hR : 0 ≤ R := by
    by_contra! h
    have := mul_neg_of_neg_of_pos h (pow_pos hz0 N)
    linarith
  have hres' : (z-1)/2 ≤ R*(z*Q^ε) := hres.trans (mul_le_mul_of_nonneg_left hzpow hR)
  rw [Real.rpow_neg hQ0.le,←div_eq_mul_inv]
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hQ0 ε)).mpr
  apply (div_le_iff₀ (by positivity : (0:ℝ) < 2*z)).mpr
  nlinarith


private theorem normalized_zeta_one :
    poleFreeLFunction (1 : DirichletCharacter ℂ 1) 1 = 1 := by
  simp [poleFreeLFunction,LFunctionTrivChar₁]

private theorem normalized_zeta_eq {s : ℂ} (hs : s ≠ 1) :
    poleFreeLFunction (1 : DirichletCharacter ℂ 1) s = (s-1)*riemannZeta s := by
  rw [poleFreeLFunction,ite_eq_left rfl,LFunctionTrivChar₁,
    Function.update_of_ne hs,LFunctionTrivChar,LFunction_modOne_eq]

/-- The regular part of a zeta product, with the removable singularity filled
by the native divided derivative of its normalized numerator. -/
private noncomputable def regularizedZetaProduct (P : ℂ → ℂ) : ℂ → ℂ :=
  dslope (fun s => poleFreeLFunction (1 : DirichletCharacter ℂ 1) s * P s) 1

private theorem regularizedZetaProduct_diff {P : ℂ → ℂ}
    (hP : DifferentiableOn ℂ P {s | 0 < s.re}) :
    DifferentiableOn ℂ (regularizedZetaProduct P) {s | 0 < s.re} := by
  unfold regularizedZetaProduct
  apply (Complex.differentiableOn_dslope
    ((isOpen_lt continuous_const continuous_re).mem_nhds (show (0:ℝ) < (1:ℂ).re by norm_num))).mpr
  exact (differentiable_poleFreeLFunction (1 : DirichletCharacter ℂ 1)).differentiableOn.mul hP

private theorem regularizedZetaProduct_eq {P : ℂ → ℂ} {s : ℂ} (hs : s ≠ 1) :
    regularizedZetaProduct P s = riemannZeta s * P s - P 1/(s-1) := by
  unfold regularizedZetaProduct
  rw [dslope_of_ne _ hs,slope_def_field,normalized_zeta_one,one_mul,normalized_zeta_eq hs]
  field_simp [sub_ne_zero.mpr hs]

private theorem closedBall_two_re_pos {s : ℂ} (hs : s ∈ closedBall (2:ℂ) (3/2:ℝ)) :
    1/2 ≤ s.re := by
  have hr := (Complex.abs_re_le_norm (s-2)).trans (mem_closedBall_iff_norm.mp hs)
  simp only [sub_re,re_ofNat,abs_le] at hr
  linarith

private theorem regularizedZetaProduct_sphere_bound {P : ℂ → ℂ} {B : ℝ}
    (hB : 0 ≤ B) (hb : ∀ s ∈ closedBall (2:ℂ) (3/2:ℝ), ‖P s‖ ≤ B)
    {s : ℂ} (hs : s ∈ sphere (2:ℂ) (3/2:ℝ)) :
    ‖regularizedZetaProduct P s‖ ≤ 320*B := by
  have hs' := sphere_subset_closedBall hs
  have hre := closedBall_two_re_pos hs'
  have hnorm : ‖s‖ ≤ 7/2 := by
    have ht := norm_le_norm_add_norm_sub' s (2:ℂ)
    rw [mem_sphere_iff_norm.mp hs,norm_ofNat] at ht
    linarith
  have hsep : 1/2 ≤ ‖s-1‖ := by
    have h := norm_sub_le_norm_sub_add_norm_sub s 1 (2:ℂ)
    rw [mem_sphere_iff_norm.mp hs,show (1:ℂ)-2=-1 by norm_num,norm_neg,norm_one] at h
    linarith
  have hne : s ≠ 1 := by rintro rfl; norm_num at hsep
  have hZ := norm_poleFreeLFunction_le_of_re (1 : DirichletCharacter ℂ 1)
    (s := s) (A := 6) (by linarith) (by norm_num) (by push_cast; linarith)
  have hzB : ‖poleFreeLFunction (1 : DirichletCharacter ℂ 1) s‖ ≤ 150 := by
    calc _ ≤ 6*(‖s‖+1)^2 := hZ
      _ ≤ 6*(7/2+1)^2 := by gcongr
      _ ≤ _ := by norm_num
  have hP1 := hb 1 (by rw [mem_closedBall_iff_norm]; norm_num)
  unfold regularizedZetaProduct
  rw [dslope_of_ne _ hne,slope_def_field,normalized_zeta_one,one_mul,norm_div]
  have hnum : ‖poleFreeLFunction (1 : DirichletCharacter ℂ 1) s*P s-P 1‖ ≤ 150*B+B := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    gcongr
    · exact hb s hs'
  calc _ ≤ (150*B+B)/‖s-1‖ := div_le_div_of_nonneg_right hnum (norm_nonneg _)
    _ ≤ (150*B+B)/(1/2) := div_le_div_of_nonneg_left (by positivity) (by norm_num) hsep
    _ ≤ _ := by linarith

open scoped ComplexOrder in
/-- A quantitative positive-coefficient residue lemma, the common analytic step
in the two cases of Siegel's classical ineffective lower-bound argument.
The product is the actual Riemann zeta function times a regular factor, and the
Dirichlet series has the stated actual nonnegative coefficients on Re s > 1. -/
theorem siegel_zeta_product_residue_lower {P : ℂ → ℂ} {a : ℕ → ℂ} {A B Q β ε : ℝ}
    (hP : DifferentiableOn ℂ P {s : ℂ | 0 < s.re})
    (hB : 0 ≤ B) (hb : ∀ s ∈ closedBall (2:ℂ) (3/2:ℝ), ‖P s‖ ≤ B)
    (hA : 0 ≤ A) (hQ : 2 ≤ Q) (hQA : 12*A ≤ Q) (hBQ : 320*B ≤ A*Q^4)
    (hβ : 3/4 ≤ β) (hβ1 : β < 1) (hβε : 60*(1-β) ≤ ε)
    (ha : ∀ n, 0 ≤ a n) (ha1 : 1 ≤ a 1) (haC : LSeries.abscissaOfAbsConv a ≤ 1)
    (haP : ∀ s : ℂ, 1 < s.re → LSeries a s = riemannZeta s*P s)
    (hvalue : (riemannZeta β*P β).re ≤ 0) (hreal : (P 1).im = 0) :
    ((1-β)/(2*(2-β)))*Q^(-ε) ≤ (P 1).re := by
  let H := regularizedZetaProduct P
  have hR : P 1 = ((P 1).re:ℂ) := by apply Complex.ext <;> simp [hreal]
  have hsub : closedBall (2:ℂ) (3/2:ℝ) ⊆ {s : ℂ | 0 < s.re} := by
    intro s hs
    exact lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (closedBall_two_re_pos hs)
  have hf : DiffContOnCl ℂ H (ball (2:ℂ) (3/2:ℝ)) :=
    (regularizedZetaProduct_diff hP).diffContOnCl_ball hsub
  have he : H =ᶠ[𝓝 (2:ℂ)] fun s => LSeries a s-((P 1).re:ℂ)/(s-1) := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (show (1:ℝ) < (2:ℂ).re by norm_num)] with s hs
    have hs1 : s ≠ 1 := by rintro rfl; norm_num at hs
    rw [show H s = regularizedZetaProduct P s from rfl,regularizedZetaProduct_eq hs1,← haP s hs,hR]
    simp only [ofReal_re]
  have hac : LSeries.abscissaOfAbsConv a < (2:ℝ) :=
    haC.trans_lt (by exact_mod_cast (show (1:ℝ) < 2 by norm_num))
  obtain ⟨ha0,han⟩ := signedTaylorCoeff_regular_nonneg ha ha1 hac he
  have hz : 1 < 2-β := by linarith
  have hz0 : 0 < 2-β := by linarith
  have hzr : 2-β < (3/2:ℝ) := by linarith
  have hv : (∑' n : ℕ, signedTaylorCoeff H n*(2-β)^n) ≤ (P 1).re/((2-β)-1) := by
    rw [(signedTaylorCoeff_hasSum hf.differentiableOn (by rwa [abs_of_pos hz0])).tsum_eq]
    rw [show (2-(2-β):ℝ)=β by ring]
    change (regularizedZetaProduct P β).re ≤ _
    have hβne : (β:ℂ) ≠ 1 := by intro h; have hh := congrArg Complex.re h; simp at hh; linarith
    rw [regularizedZetaProduct_eq hβne,Complex.sub_re,hR,←Complex.ofReal_one,
      ←Complex.ofReal_sub,←Complex.ofReal_div,Complex.ofReal_re]
    have hid : (P 1).re/(β-1) = -(P 1).re/((2-β)-1) := by
      rw [show β-1 = -((2-β)-1) by ring,div_neg,neg_div]
    change (riemannZeta β * P β).re - (P 1).re / (β-1) ≤ (P 1).re / (2-β-1)
    rw [hid,neg_div,sub_neg_eq_add]
    exact add_le_of_nonpos_left hvalue
  have hcoeff (n : ℕ) : |signedTaylorCoeff H n| ≤ (A*Q^4)/(3/2)^n := by
    have h := signedTaylorCoeff_norm_bound (by norm_num : (0:ℝ) < 3/2) hf
      (fun s hs => regularizedZetaProduct_sphere_bound hB hb hs) n
    exact h.trans (div_le_div_of_nonneg_right hBQ (by positivity))
  have h := residue_polynomial_lower (ε := ε) hA hQ hQA hz (by linarith) (by linarith) hcoeff (by simpa [signedTaylorCoeff] using ha0) han hv
  convert h using 1
  congr 2
  ring

/-- The actual Riemann zeta function has negative real part just to the left of one.
This is only the sign implied by its positive normalized residue at the simple pole. -/
theorem exists_riemannZeta_re_negative_left_one :
    ∃ d : ℝ, 0 < d ∧ ∀ β : ℝ, 1-d < β → β < 1 → (riemannZeta β).re < 0 := by
  have hc : Continuous (fun x : ℝ =>
      (poleFreeLFunction (1 : DirichletCharacter ℂ 1) (x:ℂ)).re) :=
    continuous_re.comp ((differentiable_poleFreeLFunction
      (1 : DirichletCharacter ℂ 1)).continuous.comp continuous_ofReal)
  obtain ⟨d,hd,hclose⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := 1))
    (1/2) (by norm_num)
  refine ⟨d,hd,?_⟩
  intro β hβ hβ1
  have hdist : dist β 1 < d := by rw [Real.dist_eq,abs_of_neg (by linarith : β-1 < 0)]; linarith
  have hv := hclose hdist
  change dist (poleFreeLFunction (1 : DirichletCharacter ℂ 1) β).re
    (poleFreeLFunction (1 : DirichletCharacter ℂ 1) (1:ℝ)).re < 1/2 at hv
  rw [ofReal_one,normalized_zeta_one,one_re,Real.dist_eq] at hv
  have hp : 0 < (poleFreeLFunction (1 : DirichletCharacter ℂ 1) β).re := by
    linarith [(abs_lt.mp hv).1]
  have hne : (β:ℂ) ≠ 1 := by intro h; have hh := congrArg Complex.re h; simp at hh; linarith
  rw [normalized_zeta_eq hne,Complex.mul_re,Complex.sub_re,ofReal_re,one_re,
    Complex.sub_im,ofReal_im,one_im,sub_zero,zero_mul,sub_zero] at hp
  exact (mul_pos_iff.mp hp).resolve_left (fun h => by linarith [h.1]) |>.2

end TruthMines.Core.NumberTheory.Analytic
