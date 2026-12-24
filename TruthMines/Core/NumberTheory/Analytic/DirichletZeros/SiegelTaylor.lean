module

public import Mathlib.NumberTheory.LSeries.Positivity
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Growth
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # A quantitative residue estimate from positive Dirichlet coefficients

Expand the holomorphic regular part at 2 and evaluate to its left. Each
signed Taylor coefficient loses at most the residue, while the constant
coefficient has an extra unit of mass. Truncate at the natural number
ceiling of 36 log Q: Cauchy's estimate and a geometric tail bound control
the discarded terms, while the finite geometric sum bounds the total
residue loss. This gives the analytic inequality used in Siegel's theorem.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Analytic

open Complex Filter Topology Set Finset DirichletCharacter Metric
open scoped Classical ContDiff

private noncomputable def reverseCoeff (F : ℂ → ℂ) (k : ℕ) : ℝ :=
  (((-1:ℂ)^k * iteratedDeriv k F 2) * (k.factorial:ℂ)⁻¹).re

@[simp] private theorem reverseCoeff_zero (F : ℂ → ℂ) : reverseCoeff F 0 = (F 2).re := by
  simp [reverseCoeff]

private theorem reverseCoeff_eval {F : ℂ → ℂ} {z : ℝ}
    (hF : DifferentiableOn ℂ F (ball (2:ℂ) (3/2:ℝ))) (hz : 0 < z) (hz' : z < 3/2) :
    HasSum (fun k => reverseCoeff F k * z^k) (F ((2-z:ℝ):ℂ)).re := by
  have hmem : ((2-z:ℝ):ℂ) ∈ ball (2:ℂ) (3/2:ℝ) := by
    rw [mem_ball_iff_norm,show ((2-z:ℝ):ℂ)-2 = -(z:ℂ) by push_cast; ring,
      norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hz]
    exact hz'
  have hs := Complex.reCLM.hasSum (Complex.hasSum_taylorSeries_on_ball hF hmem)
  convert hs using 1
  · funext k
    simp only [Complex.reCLM_apply,smul_eq_mul,←mul_assoc]
    change reverseCoeff F k*z^k =
      ((k.factorial:ℂ)⁻¹ * (((2-z:ℝ):ℂ)-(2:ℂ))^k * iteratedDeriv k F 2).re
    rw [show ((2-z:ℝ):ℂ)-2 = (-1:ℂ)*(z:ℂ) by push_cast; ring,mul_pow]
    have hmul : (k.factorial:ℂ)⁻¹ * ((-1:ℂ)^k*(z:ℂ)^k) * iteratedDeriv k F 2 =
        (((-1:ℂ)^k * iteratedDeriv k F 2) * (k.factorial:ℂ)⁻¹)*((z^k:ℝ):ℂ) := by
      push_cast
      ring
    rw [hmul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    rfl
  · rfl

private theorem reverseCoeff_abs_bound {F : ℂ → ℂ} {M : ℝ}
    (hF : DiffContOnCl ℂ F (ball (2:ℂ) (3/2:ℝ)))
    (hM : ∀ s ∈ sphere (2:ℂ) (3/2:ℝ), ‖F s‖ ≤ M) (k : ℕ) :
    |reverseCoeff F k| ≤ M/(3/2)^k := by
  have hf : (0:ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hd := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k
    (by norm_num : (0:ℝ) < 3/2) hF hM
  unfold reverseCoeff
  calc _ ≤ ‖((-1:ℂ)^k*iteratedDeriv k F 2)*(k.factorial:ℂ)⁻¹‖ := abs_re_le_norm _
    _ = ‖iteratedDeriv k F 2‖/(k.factorial:ℝ) := by
      rw [norm_mul,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,norm_inv,norm_natCast,div_eq_mul_inv]
    _ ≤ (k.factorial*M/(3/2)^k)/(k.factorial:ℝ) := div_le_div_of_nonneg_right hd hf.le
    _ = _ := by field_simp

private theorem reverseCoeff_pole (R : ℝ) (k : ℕ) :
    reverseCoeff (fun s : ℂ => (R:ℂ)/(s-1)) k = R := by
  have hs : (fun s : ℂ => (R:ℂ)/(s-1)) = fun s => (R:ℂ)*(s-1)⁻¹ := by
    funext s
    exact div_eq_mul_inv _ _
  have hne : (2:ℂ)-1 ≠ 0 := by norm_num
  have hcont : ContDiffAt ℂ k (fun s : ℂ => (s-1)⁻¹) 2 := by fun_prop
  have hder : iteratedDeriv k (fun s : ℂ => (s-1)⁻¹) (2:ℂ) =
      (-1:ℂ)^k * (k.factorial:ℂ) := by
    rw [iteratedDeriv_eq_iterate,show (fun s : ℂ => (s-1)⁻¹) =
      (fun s => ((1:ℂ)*s-1)⁻¹) by funext s; rw [one_mul],
      iter_deriv_inv_linear_sub]
    simp [show (2:ℂ)-1=1 by norm_num]
  have hsign : (-1:ℂ)^k * (-1:ℂ)^k = 1 := by
    rw [←pow_add]
    exact Even.neg_one_pow ⟨k,rfl⟩
  have hn : (k.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  unfold reverseCoeff
  rw [hs,iteratedDeriv_const_mul _ hcont,hder]
  have he : ((-1:ℂ)^k * ((R:ℂ)*((-1:ℂ)^k*(k.factorial:ℂ))))*(k.factorial:ℂ)⁻¹ =
      (R:ℂ) := by
    calc _ = (R:ℂ)*((-1:ℂ)^k*(-1:ℂ)^k)*((k.factorial:ℂ)*(k.factorial:ℂ)⁻¹) := by ring
      _ = _ := by rw [hsign,mul_inv_cancel₀ hn,mul_one,mul_one]
  rw [he,Complex.ofReal_re]

open scoped ComplexOrder in
private theorem reverseCoeff_mass {F : ℂ → ℂ} {a : ℕ → ℂ} {R : ℝ}
    (ha : ∀ n, 0 ≤ a n) (ha1 : 1 ≤ a 1) (hab : LSeries.abscissaOfAbsConv a < (2:ℝ))
    (he : F =ᶠ[𝓝 (2:ℂ)] fun s => LSeries a s-(R:ℂ)/(s-1)) :
    1-R ≤ reverseCoeff F 0 ∧ ∀ k, -R ≤ reverseCoeff F k := by
  have hanalytic : AnalyticAt ℂ (LSeries a) (2:ℂ) :=
    LSeries_analyticOnNhd a 2 (by simpa using hab)
  have hsplit (k : ℕ) : reverseCoeff F k = reverseCoeff (LSeries a) k - R := by
    have hne : (2:ℂ)-1 ≠ 0 := by norm_num
    have hcont : ContDiffAt ℂ k (fun s : ℂ => (R:ℂ)/(s-1)) 2 := by fun_prop
    have hid : iteratedDeriv k F (2:ℂ) =
        iteratedDeriv k (LSeries a) 2 - iteratedDeriv k (fun s => (R:ℂ)/(s-1)) 2 :=
      (he.iteratedDeriv_eq k).trans (iteratedDeriv_fun_sub hanalytic.contDiffAt hcont)
    unfold reverseCoeff
    rw [hid,mul_sub,sub_mul,Complex.sub_re]
    congr 1
    exact reverseCoeff_pole R k
  have hn (k : ℕ) : 0 ≤ reverseCoeff (LSeries a) k := by
    have hpos := LSeries.iteratedDeriv_alternating ha hab k
    have hinv : 0 ≤ (k.factorial:ℂ)⁻¹ := by
      rw [←Complex.ofReal_natCast,←Complex.ofReal_inv,Complex.zero_le_real]
      positivity
    exact (Complex.nonneg_iff.mp (mul_nonneg hpos hinv)).1
  have hs : LSeriesSummable a (2:ℂ) := LSeriesSummable_of_abscissaOfAbsConv_lt_re (by simpa using hab)
  have hr := Complex.reCLM.hasSum hs.hasSum
  simp only [Complex.reCLM_apply] at hr
  have hm : (LSeries.term a (2:ℂ) 1).re ≤ (LSeries a (2:ℂ)).re := by
    have ht := hr.summable.le_tsum 1 (fun k _ => (Complex.nonneg_iff.mp (LSeries.term_nonneg (ha k) (2:ℝ))).1)
    exact ht.trans_eq hr.tsum_eq
  have hm1 : (1:ℝ) ≤ (LSeries a (2:ℂ)).re := by
    have ha1' : (1:ℝ) ≤ (a 1).re := (Complex.le_def.mp ha1).1
    simpa [LSeries.term_def] using ha1'.trans (show (a 1).re ≤ (LSeries a 2).re by
      simpa [LSeries.term_def] using hm)
  refine ⟨?_,fun k => ?_⟩
  · rw [hsplit,reverseCoeff_zero]
    linarith
  · rw [hsplit]
    linarith [hn k]

private theorem log_truncation_bounds {Q z ε : ℝ} (hQ : 2 ≤ Q)
    (hz : 1 < z) (hε : 60*(z-1) ≤ ε) :
    ∃ N : ℕ, (5/6:ℝ)^N ≤ Q^(-5:ℝ) ∧ z^N ≤ Q^ε := by
  have hq : 0 < Q := by linarith
  have hlog2 : (1/2:ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)
    rw [Real.log_inv] at h
    norm_num at h
    linarith
  have hlog : (1/2:ℝ) ≤ Real.log Q :=
    hlog2.trans (Real.log_le_log (by norm_num) hQ)
  let N := ⌈36*Real.log Q⌉₊
  have hNlo : 36*Real.log Q ≤ (N:ℝ) := Nat.le_ceil _
  have hNhi : (N:ℝ) ≤ 38*Real.log Q := by
    have h := Nat.ceil_lt_add_one (by linarith : 0 ≤ 36*Real.log Q)
    dsimp [N]
    linarith
  refine ⟨N,?_,?_⟩
  · have hlogr : Real.log (5/6:ℝ) ≤ -1/6 :=
      (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    rw [←Real.rpow_natCast,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<5/6),
      Real.rpow_def_of_pos hq]
    apply Real.exp_le_exp.mpr
    rw [mul_comm (Real.log (5/6:ℝ)) (N:ℝ),mul_comm (Real.log Q) (-5:ℝ)]
    calc _ ≤ (N:ℝ)*(-1/6) := mul_le_mul_of_nonneg_left hlogr (Nat.cast_nonneg _)
      _ ≤ (36*Real.log Q)*(-1/6) := mul_le_mul_of_nonpos_right hNlo (by norm_num)
      _ ≤ _ := by linarith
  · have hlogz := Real.log_le_sub_one_of_pos (by linarith : 0 < z)
    rw [←Real.rpow_natCast,Real.rpow_def_of_pos (by linarith : 0<z),Real.rpow_def_of_pos hq]
    apply Real.exp_le_exp.mpr
    rw [mul_comm (Real.log z) (N:ℝ),mul_comm (Real.log Q) ε]
    calc _ ≤ (N:ℝ)*(z-1) := mul_le_mul_of_nonneg_left hlogz (Nat.cast_nonneg _)
      _ ≤ (38*Real.log Q)*(z-1) := mul_le_mul_of_nonneg_right hNhi (by linarith)
      _ ≤ (60*(z-1))*Real.log Q := by nlinarith [mul_nonneg (show 0 ≤ z-1 by linarith) (show 0 ≤ Real.log Q by linarith)]
      _ ≤ _ := mul_le_mul_of_nonneg_right hε (by linarith)

private theorem residue_from_finite_taylor {c : ℕ → ℝ} {R A Q z ε : ℝ}
    (hA : 0 ≤ A) (hQ : 2 ≤ Q) (hQA : 12*A ≤ Q)
    (hz : 1 < z) (hz' : z ≤ 5/4) (hε : 60*(z-1) ≤ ε)
    (hc : ∀ k, |c k| ≤ A*Q^4/(3/2)^k) (h0 : 1-R ≤ c 0)
    (hn : ∀ k, -R ≤ c k) (hs : Summable (fun k => c k*z^k))
    (hv : (∑' k, c k*z^k) ≤ R/(z-1)) :
    ((z-1)/(2*z))*Q^(-ε) ≤ R := by
  obtain ⟨N,hNth,hNz⟩ := log_truncation_bounds hQ hz hε
  let m := N+1
  let B := A*Q^4*(5/6:ℝ)^m
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hgeom : Summable (fun k : ℕ => B*(5/6:ℝ)^k) :=
    (summable_geometric_of_lt_one (by norm_num : 0≤(5/6:ℝ)) (by norm_num : (5/6:ℝ)<1)).mul_left _
  have htail (k : ℕ) : -(B*(5/6:ℝ)^k) ≤ c (k+m)*z^(k+m) := by
    have h1 := mul_le_mul_of_nonneg_right (hc (k+m)) (by positivity : 0 ≤ z^(k+m))
    have hratio : z/(3/2:ℝ) ≤ 5/6 := by linarith
    have hb : |c (k+m)*z^(k+m)| ≤ B*(5/6:ℝ)^k := calc
      _ = |c (k+m)| * z^(k+m) := by rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ z^(k+m))]
      _ ≤ _ := h1
      _ = (A*Q^4)*(z^(k+m)/(3/2:ℝ)^(k+m)) := by ring
      _ = (A*Q^4)*(z/(3/2:ℝ))^(k+m) := by rw [div_pow z (3/2:ℝ) (k+m)]
      _ ≤ (A*Q^4)*(5/6:ℝ)^(k+m) := by
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio _) (by positivity)
      _ = _ := by dsimp [B]; rw [pow_add]; ring
    linarith [neg_abs_le (c (k+m)*z^(k+m))]
  have hT : Summable (fun k : ℕ => c (k+m)*z^(k+m)) := (summable_nat_add_iff m).2 hs
  have ht := hgeom.neg.tsum_le_tsum htail hT
  have hTsum : (∑' k : ℕ, -(B*(5/6:ℝ)^k)) = -(6*B) := by
    rw [tsum_neg,tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    ring
  rw [hTsum] at ht
  have hBsmall : 6*B ≤ 1/2 := by
    have hq : 0 < Q := by linarith
    have hcut : (5/6:ℝ)^m ≤ (5/6:ℝ)^N := by
      dsimp [m]; rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) (by norm_num)
    calc _ = (6*A)*Q^4*(5/6:ℝ)^m := by dsimp [B]; ring
      _ ≤ (Q/2)*Q^4*(5/6:ℝ)^m := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity)
      _ ≤ (Q/2)*Q^4*Q^(-5:ℝ) := mul_le_mul_of_nonneg_left (hcut.trans hNth) (by positivity)
      _ = _ := by rw [Real.rpow_neg hq.le]; field_simp; exact (Real.rpow_natCast Q 5).symm
  have hs₀ : 1-R*(∑ k ∈ range m,z^k) ≤ ∑ k ∈ range m,c k*z^k := by
    have hpoint (k : ℕ) : (if k=0 then 1 else 0)-R*z^k ≤ c k*z^k := by
      by_cases hk : k=0
      · subst k; simpa using h0
      · simp only [hk,↓reduceIte,zero_sub]
        simpa [neg_mul] using mul_le_mul_of_nonneg_right (hn k) (show 0≤z^k by positivity)
    have hsum := Finset.sum_le_sum (fun k (_ : k ∈ range m) => hpoint k)
    rw [Finset.sum_sub_distrib,←Finset.mul_sum] at hsum
    simpa [m] using hsum
  have hsplit := hs.sum_add_tsum_nat_add m
  have hmass : (1:ℝ)/2 ≤ R*(∑ k ∈ range m,z^k)+R/(z-1) := by
    linarith [hs₀,ht,hBsmall,hsplit,hv]
  have hpos : 0 < z-1 := by linarith
  have hbalance : (z-1)/2 ≤ R*z^m := by
    calc _ = ((1:ℝ)/2)*(z-1) := by ring
      _ ≤ (R*(∑ k ∈ range m,z^k)+R/(z-1))*(z-1) := mul_le_mul_of_nonneg_right hmass hpos.le
      _ = R*((∑ k ∈ range m,z^k)*(z-1))+R := by
        rw [add_mul,div_mul_cancel₀ _ hpos.ne']; ring
      _ = _ := by rw [geom_sum_mul z m]; ring
  have hR : 0 ≤ R := by
    by_contra! h
    linarith [mul_neg_of_neg_of_pos h (pow_pos (by linarith : 0<z) m)]
  have hbalance' : (z-1)/2 ≤ R*(z*Q^ε) := hbalance.trans (by
    apply mul_le_mul_of_nonneg_left _ hR
    dsimp [m]
    rw [pow_succ,mul_comm (z^N) z]
    exact mul_le_mul_of_nonneg_left hNz (by linarith))
  have hq : 0 < Q := by linarith
  rw [Real.rpow_neg hq.le,←div_eq_mul_inv]
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hq ε)).2
  apply (div_le_iff₀ (by positivity : 0 < 2*z)).2
  nlinarith only [hbalance']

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
  obtain ⟨ha0,han⟩ := reverseCoeff_mass ha ha1 hac he
  have hz : 1 < 2-β := by linarith
  have hz0 : 0 < 2-β := by linarith
  have hzr : 2-β < (3/2:ℝ) := by linarith
  have hv : (∑' n : ℕ, reverseCoeff H n*(2-β)^n) ≤ (P 1).re/((2-β)-1) := by
    rw [(reverseCoeff_eval hf.differentiableOn hz0 hzr).tsum_eq]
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
  have hcoeff (n : ℕ) : |reverseCoeff H n| ≤ (A*Q^4)/(3/2)^n := by
    have h := reverseCoeff_abs_bound hf
      (fun s hs => regularizedZetaProduct_sphere_bound hB hb hs) n
    exact h.trans (div_le_div_of_nonneg_right hBQ (by positivity))
  have h := residue_from_finite_taylor (ε := ε) hA hQ hQA hz (by linarith) (by linarith) hcoeff ha0 han (reverseCoeff_eval hf.differentiableOn hz0 hzr).summable hv
  have hid : 2-β-1 = 1-β := by ring
  simpa only [hid] using h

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
