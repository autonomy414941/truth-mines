/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.BeyondEndoscopySymPower.ArchimedeanBounds
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.RiemannZetaVerticalBounds

/-! # Tail control for the symmetric-square residue

For degree two the zeta factor in the denominator of the completed-zeta
quotient cancels in the weighted modulus. The resulting exponential tail
bound uses only upper bounds for zeta on the line, rather than a global
lower bound for its modulus.
-/

@[expose] public section
set_option autoImplicit false

namespace TruthMines.Results.BeyondEndoscopySymPower
open TruthMines.Core.NumberTheory.Analytic (norm_riemannZeta_one_add_le_log)

open Complex Filter MeasureTheory Set
open scoped BigOperators Topology ComplexConjugate
noncomputable section

private theorem Gamma_half_norm_sq (y : ℝ) :
    ‖Complex.Gamma (1/2 + I*(y : ℂ))‖^2 = Real.pi / Real.cosh (Real.pi*y) := by
  let z : ℂ := 1/2+I*(y : ℂ)
  have hz : 1-z = conj z := by
    apply Complex.ext <;> simp [z,Complex.div_re,Complex.div_im,Complex.normSq_apply] <;> norm_num
  have hsin : Complex.sin ((Real.pi : ℂ)*z) =
      (Real.cosh (Real.pi*y) : ℂ) := by
    rw [show (Real.pi : ℂ)*z = ((Real.pi*y : ℝ) : ℂ)*I + (Real.pi : ℂ)/2 by
      unfold z; push_cast; ring, Complex.sin_add_pi_div_two, Complex.cos_mul_I,
      ← Complex.ofReal_cosh]
  have h := Complex.Gamma_mul_Gamma_one_sub z
  rw [hz,Complex.Gamma_conj,hsin,← Complex.ofReal_div,Complex.mul_conj] at h
  simpa only [Complex.ofReal_inj, Complex.normSq_eq_norm_sq, z] using h

private theorem GammaR_one_imag_norm_sq (y : ℝ) :
    ‖Gammaℝ (1+I*(y : ℂ))‖^2 = 1 / Real.cosh (Real.pi * y / 2) := by
  rw [Gammaℝ_def, norm_mul, mul_pow, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
  rw [show (-(1+I*(y : ℂ))/2).re = -(1:ℝ)/2 by
    simp [Complex.div_re,Complex.normSq_apply] <;> ring,
    show (1+I*(y : ℂ))/2 = 1/2+I*((y/2 : ℝ) : ℂ) by push_cast; ring,
    Gamma_half_norm_sq, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
  have hp := Real.pi_pos.ne'
  rw [show (-(1:ℝ)/2)*((2:ℕ):ℝ) = -1 by norm_num, Real.rpow_neg_one]
  ring_nf
  field_simp [hp]

private theorem xi_one_imag_norm_sq {y : ℝ} (hy : y ≠ 0) :
    ‖xiEntire (1+I*(y : ℂ))‖^2 =
      y^2*(1+y^2) / Real.cosh (Real.pi*y/2) * ‖riemannZeta (1+I*(y : ℂ))‖^2 := by
  let s : ℂ := 1+I*(y : ℂ)
  have hs1 : s ≠ 1 := by intro h; apply hy; simpa [s] using congrArg Complex.im h
  have hs : 0 < s.re := by simp [s]
  have hsn : ‖s‖^2 = 1+y^2 := by rw [← Complex.normSq_eq_norm_sq]; simp [s,Complex.normSq_apply] <;> ring
  have hys : ‖1-s‖^2 = y^2 := by rw [← Complex.normSq_eq_norm_sq]; simp [s,Complex.normSq_apply] <;> ring
  change ‖xiEntire s‖^2 = _
  rw [xiEntire_eq_mul_riemannZeta_of_re_pos hs hs1, norm_mul,norm_mul,norm_mul,
    mul_pow,mul_pow,mul_pow,hsn,hys]
  change (1+y^2)*y^2 * ‖Gammaℝ (1+I*(y : ℂ))‖^2 *
      ‖riemannZeta (1+I*(y : ℂ))‖^2 = _
  rw [GammaR_one_imag_norm_sq]
  ring

private theorem cosh_ratio_le {x : ℝ} (hx : 0 ≤ x) :
    Real.cosh x / Real.cosh (2*x) ≤ 2*Real.exp (-x) := by
  have h₁ : Real.cosh x ≤ Real.exp x := by
    rw [Real.cosh_eq]
    have h := Real.exp_le_exp.mpr (show -x ≤ x by linarith)
    linarith
  have h₂ : Real.exp (2*x)/2 ≤ Real.cosh (2*x) := by
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-(2*x))]
  calc Real.cosh x / Real.cosh (2*x) ≤ Real.exp x / Real.cosh (2*x) :=
      div_le_div_of_nonneg_right h₁ ((Real.cosh_pos _).le)
    _ ≤ Real.exp x / (Real.exp (2*x)/2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) h₂
    _ = 2*Real.exp (-x) := by
      rw [two_mul,Real.exp_add,Real.exp_neg]
      field_simp [Real.exp_ne_zero] <;> ring

private theorem E_unit_norm_mul_den {κ : ℕ} (hκ : 2≤κ) (t : ℝ) :
    ‖E_unit κ (I*(t:ℂ))‖*‖((((κ:ℝ)-1/2:ℝ):ℂ)+I*(t:ℂ))‖ =
      ‖U_mellin (I*(t:ℂ))‖ := by
  have hnorm (m : ℕ) (hm : m ∈ Finset.Ico 2 κ) :
      ‖((((m:ℝ)-1/2:ℝ):ℂ)-I*(t:ℂ)) /
        ((((m:ℝ)-1/2:ℝ):ℂ)+I*(t:ℂ))‖ = 1 := by
    have hma : 0 < (m:ℝ)-1/2 := by
      have h : (2:ℝ)≤(m:ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hm).1
      linarith
    have hn : ((((m:ℝ)-1/2:ℝ):ℂ)+I*(t:ℂ)) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    rw [norm_div,div_eq_one_iff_eq (norm_ne_zero_iff.mpr hn),← norm_conj]
    congr 1
    simp [map_sub,map_mul,Complex.conj_I,map_ofNat]
  have hκa : 0 < (κ:ℝ)-1/2 := by
    have h : (2:ℝ)≤(κ:ℝ) := by exact_mod_cast hκ
    linarith
  have hn : ((((κ:ℝ)-1/2:ℝ):ℂ)+I*(t:ℂ)) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  unfold E_unit
  rw [norm_mul,norm_div,norm_prod,Finset.prod_eq_one hnorm,mul_one,
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hn)]

private theorem E_unit_norm_le_scaled_U {κ : ℕ} (hκ : 2 ≤ κ) (t : ℝ) :
    ((κ : ℝ)-1/2) * ‖E_unit κ (I*(t : ℂ))‖ ≤ ‖U_mellin (I*(t : ℂ))‖ := by
  have h := E_unit_norm_mul_den hκ t
  have hden : (κ:ℝ)-1/2≤‖((((κ:ℝ)-1/2:ℝ):ℂ)+I*(t:ℂ))‖ := by
    simpa using Complex.re_le_norm ((((κ:ℝ)-1/2:ℝ):ℂ)+I*(t:ℂ))
  rw [← h]
  simpa [mul_comm] using mul_le_mul_of_nonneg_right hden (norm_nonneg (E_unit κ (I*(t:ℂ))))

private theorem U_norm_mul_xi (t : ℝ) :
    ‖U_mellin (I*(t:ℂ))‖ * ‖xiEntire (1+I*((2*t:ℝ):ℂ))‖ =
      ‖xiEntire (1+I*((4*t:ℝ):ℂ))‖ := by
  have hne : xiEntire (1+I*((2*t:ℝ):ℂ)) ≠ 0 :=
    xiEntire_ne_zero_of_one_le_re (by simp)
  have h1 : xiEntire (4*(I*(t:ℂ))) = conj (xiEntire (1+I*((4*t:ℝ):ℂ))) := by
    rw [← xiEntire_conj, ← xiEntire_one_sub]
    congr 1
    push_cast
    simp [map_add,map_mul,Complex.conj_I,map_ofNat]
    ring
  unfold U_mellin
  rw [show 1+2*(I*(t:ℂ)) = 1+I*((2*t:ℝ):ℂ) by push_cast; ring,
    h1,norm_div,norm_conj,div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hne)]

/-- The weight-independent exponential estimate after cancellation of one
zeta factor. It applies to actual kernels, not to a surrogate for them. -/
theorem weighted_U_tail_bound {t : ℝ} (ht : 0 < t) :
    ‖U_mellin (I*(t : ℂ))‖ * ‖riemannZeta (1+I*((2*t : ℝ) : ℂ))‖^2 ≤
      6*Real.exp (-(Real.pi/2)*t) *
        ‖riemannZeta (1+I*((4*t : ℝ) : ℂ))‖ *
        ‖riemannZeta (1+I*((2*t : ℝ) : ℂ))‖ := by
  let Z₂ := ‖riemannZeta (1+I*((2*t : ℝ) : ℂ))‖
  let Z₄ := ‖riemannZeta (1+I*((4*t : ℝ) : ℂ))‖
  let X := ‖U_mellin (I*(t : ℂ))‖
  have hZ₂ : 0<Z₂ := norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_le_re (by simp))
  have hZ₄ : 0≤Z₄ := norm_nonneg _
  have hX : 0≤X := norm_nonneg _
  have heq : X * ‖xiEntire (1+I*((2*t : ℝ) : ℂ))‖ =
      ‖xiEntire (1+I*((4*t : ℝ) : ℂ))‖ := U_norm_mul_xi t
  have hs := congrArg (fun x : ℝ => x^2) heq
  rw [mul_pow,xi_one_imag_norm_sq (by linarith : 2*t ≠ 0),
    xi_one_imag_norm_sq (by linarith : 4*t ≠ 0)] at hs
  have hc1 := Real.cosh_pos (Real.pi*t)
  have hc2 := Real.cosh_pos (2*(Real.pi*t))
  have hr : X^2*Z₂^2 = 4*(1+16*t^2)/(1+4*t^2) *
      (Real.cosh (Real.pi*t)/Real.cosh (2*(Real.pi*t))) * Z₄^2 := by
    change X^2 * ((2*t)^2*(1+(2*t)^2)/Real.cosh (Real.pi*(2*t)/2)*Z₂^2) =
      (4*t)^2*(1+(4*t)^2)/Real.cosh (Real.pi*(4*t)/2)*Z₄^2 at hs
    rw [show Real.pi*(2*t)/2 = Real.pi*t by ring,
      show Real.pi*(4*t)/2 = 2*(Real.pi*t) by ring] at hs
    field_simp [hc1.ne',hc2.ne'] at hs ⊢
    nlinarith [mul_pos ht hc1,mul_pos ht hc2]
  have hp : 4*(1+16*t^2)/(1+4*t^2) ≤ 16 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  have hc := cosh_ratio_le (mul_nonneg Real.pi_pos.le ht.le)
  have hratio : 0 ≤ Real.cosh (Real.pi*t) / Real.cosh (2*(Real.pi*t)) := by positivity
  have hB := calc
    X^2*Z₂^2 = 4*(1+16*t^2)/(1+4*t^2) *
        (Real.cosh (Real.pi*t)/Real.cosh (2*(Real.pi*t))) * Z₄^2 := hr
    _ ≤ 16*(2*Real.exp (-(Real.pi*t)))*Z₄^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul hp hc hratio (by norm_num)) (by positivity)
  have hsq : (X*Z₂^2)^2 ≤ (6*Real.exp (-(Real.pi/2)*t)*Z₄*Z₂)^2 := by
    rw [mul_pow,mul_pow,mul_pow,mul_pow,← Real.exp_nat_mul]
    rw [show ((2:ℕ):ℝ)* (-(Real.pi/2)*t) = -(Real.pi*t) by push_cast; ring]
    have h' := mul_le_mul_of_nonneg_right hB (sq_nonneg Z₂)
    nlinarith [mul_nonneg (Real.exp_pos (-(Real.pi*t))).le (mul_nonneg (sq_nonneg Z₄) (sq_nonneg Z₂))]
  exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq

private theorem log_one_add_four_le_half {t : ℝ} (ht : 8 ≤ t) :
    Real.log (1+4*t) ≤ t/2 := by
  have h₄₀ : (33:ℝ) ≤ (27/10:ℝ)^4 := by norm_num
  have h₄ : (33:ℝ) ≤ Real.exp 4 := by
    calc (33:ℝ) ≤ (27/10:ℝ)^4 := h₄₀
      _ ≤ (Real.exp 1)^4 := pow_le_pow_left₀ (by norm_num)
        (by linarith [Real.exp_one_gt_d9]) 4
      _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
  have h := Real.add_one_le_exp (t/2-4)
  have he : Real.exp (t/2) = Real.exp 4 * Real.exp (t/2-4) := by
    rw [← Real.exp_add]; congr 1; ring
  apply (Real.log_le_iff_le_exp (by linarith)).mpr
  rw [he]
  calc 1+4*t ≤ 33*(1+(t/2-4)) := by linarith
    _ ≤ Real.exp 4 * Real.exp (t/2-4) :=
      mul_le_mul h₄ (by linarith) (by linarith) (Real.exp_pos _).le

/-- An explicit upper bound, uniform over all weights, on the weighted
elliptic contribution beyond height eight. -/
theorem weighted_E_unit_tail_pointwise {κ : ℕ} (hκ : 2 ≤ κ) {t : ℝ} (ht : 8 ≤ t) :
    ((κ : ℝ)-1/2) * ‖E_unit κ (I*(t : ℂ))‖ *
      ‖riemannZeta (1+I*((2*t : ℝ) : ℂ))‖^2 ≤
      (675/8:ℝ)*t^2*Real.exp (-(3/2:ℝ)*t) := by
  have ht0 : 0<t := by linarith
  have h₂ := norm_riemannZeta_one_add_le_log (ε := 0) (y := 2*t)
    (by norm_num) (by norm_num) (by rw [abs_of_nonneg (by positivity)]; linarith)
  have h₄ := norm_riemannZeta_one_add_le_log (ε := 0) (y := 4*t)
    (by norm_num) (by norm_num) (by rw [abs_of_nonneg (by positivity)]; linarith)
  have hlog := log_one_add_four_le_half ht
  have h₂' : ‖riemannZeta (1+I*((2*t : ℝ) : ℂ))‖ ≤ (15/4:ℝ)*t := by
    simp only [ofReal_zero,add_zero, abs_of_nonneg (by positivity : (0:ℝ)≤2*t)] at h₂
    have h := Real.log_le_log (by linarith : (0:ℝ)<1+2*t)
      (show 1+2*t ≤ 1+4*t by linarith)
    linarith
  have h₄' : ‖riemannZeta (1+I*((4*t : ℝ) : ℂ))‖ ≤ (15/4:ℝ)*t := by
    simp only [ofReal_zero,add_zero, abs_of_nonneg (by positivity : (0:ℝ)≤4*t)] at h₄
    linarith
  have he : Real.exp (-(Real.pi/2)*t) ≤ Real.exp (-(3/2:ℝ)*t) := by
    apply Real.exp_le_exp.mpr
    nlinarith [Real.pi_gt_d2]
  have h := mul_le_mul_of_nonneg_right (E_unit_norm_le_scaled_U hκ t) (by positivity :
    0 ≤ ‖riemannZeta (1+I*((2*t : ℝ) : ℂ))‖^2)
  refine h.trans ((weighted_U_tail_bound ht0).trans ?_)
  calc
    6*Real.exp (-(Real.pi/2)*t) *
      ‖riemannZeta (1+I*((4*t : ℝ) : ℂ))‖ *
      ‖riemannZeta (1+I*((2*t : ℝ) : ℂ))‖ ≤
      6*Real.exp (-(3/2:ℝ)*t)*((15/4:ℝ)*t)*((15/4:ℝ)*t) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num)) (norm_nonneg _)) (norm_nonneg _) |>.trans
        (mul_le_mul (mul_le_mul_of_nonneg_left h₄' (by positivity)) h₂' (norm_nonneg _) (by positivity))
    _ = (675/8:ℝ)*t^2*Real.exp (-(3/2:ℝ)*t) := by ring

private def tailMajorantPrimitive (t : ℝ) : ℝ :=
  -(2/3*t^2+8/9*t+16/27)*Real.exp (-(3/2:ℝ)*t)

private theorem tailMajorantPrimitive_deriv (t : ℝ) :
    HasDerivAt tailMajorantPrimitive (t^2*Real.exp (-(3/2:ℝ)*t)) t := by
  unfold tailMajorantPrimitive
  have h₁ := (((hasDerivAt_id t).pow 2).const_mul (2/3:ℝ)).add
    ((hasDerivAt_id t).const_mul (8/9:ℝ))
  have h₂ := ((hasDerivAt_id t).const_mul (-(3/2:ℝ))).exp
  convert ((h₁.add_const (16/27:ℝ)).neg).mul h₂ using 1
  · rfl
  · simp
    ring

private theorem tailMajorantPrimitive_tendsto :
    Tendsto tailMajorantPrimitive atTop (𝓝 0) := by
  have h₂ := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 (3/2) (by norm_num)
  have h₁ := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (3/2) (by norm_num)
  have h₀ := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 (3/2) (by norm_num)
  rw [show (fun x : ℝ => x^((2:ℝ))*Real.exp (-(3/2:ℝ)*x)) =
      (fun x : ℝ => x^(2:ℕ)*Real.exp (-(3/2:ℝ)*x)) by funext x; rw [Real.rpow_two]] at h₂
  simp only [Real.rpow_one,Real.rpow_zero,one_mul] at h₁ h₀
  have h := ((h₂.const_mul (2/3:ℝ)).add (h₁.const_mul (8/9:ℝ))).add
    (h₀.const_mul (16/27:ℝ)) |>.neg
  convert h using 1
  · funext x
    unfold tailMajorantPrimitive
    ring
  · norm_num

/-- Explicit integral of the elementary positive tail majorant. -/
theorem tail_majorant_integrable_and_small :
    IntegrableOn (fun t : ℝ => (675/8:ℝ)*t^2*Real.exp (-(3/2:ℝ)*t)) (Ioi 8) ∧
    (∫ t in Ioi (8:ℝ), (675/8:ℝ)*t^2*Real.exp (-(3/2:ℝ)*t)) < 1/25 := by
  have hd : ∀ t ∈ Ici (8:ℝ),
      HasDerivAt tailMajorantPrimitive (t^2*Real.exp (-(3/2:ℝ)*t)) t :=
    fun t _ => tailMajorantPrimitive_deriv t
  have hpos : ∀ t ∈ Ioi (8:ℝ), 0 ≤ t^2*Real.exp (-(3/2:ℝ)*t) :=
    fun _ _ => by positivity
  have hi := integrableOn_Ioi_deriv_of_nonneg' hd hpos tailMajorantPrimitive_tendsto
  have he := integral_Ioi_of_hasDerivAt_of_nonneg' hd hpos tailMajorantPrimitive_tendsto
  refine ⟨?_,?_⟩
  · change Integrable _ (volume.restrict (Ioi (8:ℝ)))
    simpa [mul_assoc] using hi.const_mul (675/8:ℝ)
  have h_eq : (fun t : ℝ => (675/8:ℝ)*t^2*Real.exp (-(3/2:ℝ)*t)) =
      fun t => (675/8:ℝ)*(t^2*Real.exp (-(3/2:ℝ)*t)) := by funext t; ring
  rw [h_eq,integral_const_mul,he,tailMajorantPrimitive]
  norm_num
  have hexp : (150000:ℝ) < Real.exp 12 := by
    calc (150000:ℝ) < (27/10:ℝ)^12 := by norm_num
      _ ≤ (Real.exp 1)^12 := pow_le_pow_left₀ (by norm_num)
        (by linarith [Real.exp_one_gt_d9]) 12
      _ = Real.exp 12 := by rw [← Real.exp_nat_mul]; norm_num
  rw [Real.exp_neg]
  have h := (inv_lt_inv₀ (Real.exp_pos 12) (by norm_num : (0:ℝ)<150000)).mpr hexp
  nlinarith

private theorem xi_one_imag_near_bounds {y : ℝ} (hy : |y|≤1) :
    1-(3/16:ℝ)*y^2 ≤ ‖xiEntire (1+I*(y:ℂ))‖^2 ∧
      ‖xiEntire (1+I*(y:ℂ))‖^2 ≤ 1+(1/5:ℝ)*y^2 := by
  let s : ℂ := 1+I*(y:ℂ)
  let A : ℂ := s*(s-1)*completedRiemannZeta₀ s
  have hL : ‖completedRiemannZeta₀ s‖ ≤ 1/32 := completedZeta_line_norm_bound y
  have hIm : |(completedRiemannZeta₀ s).im| ≤ |y|/16 := completedZeta_line_im_bound y
  have hRe : |(completedRiemannZeta₀ s).re| ≤ 1/32 :=
    (Complex.abs_re_le_norm _).trans hL
  have hA_re : |A.re| ≤ (3/32:ℝ)*y^2 := by
    have h : A.re = -y^2*(completedRiemannZeta₀ s).re - y*(completedRiemannZeta₀ s).im := by
      dsimp [A,s]
      simp [Complex.mul_re,Complex.mul_im,pow_two]
    rw [h]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg (sq_nonneg y)]
    have h₁ := mul_le_mul_of_nonneg_left hRe (sq_nonneg y)
    have h₂ := mul_le_mul_of_nonneg_left hIm (abs_nonneg y)
    nlinarith [sq_abs y]
  have hsn : ‖s‖^2=1+y^2 := by rw [← Complex.normSq_eq_norm_sq]; simp [s,Complex.normSq_apply] <;> ring
  have hys : ‖s-1‖^2=y^2 := by rw [← Complex.normSq_eq_norm_sq]; simp [s,Complex.normSq_apply] <;> ring
  have hA_norm : ‖A‖^2 ≤ y^2/512 := by
    unfold A
    rw [norm_mul,norm_mul,mul_pow,mul_pow,hsn,hys]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hL 2
    have hy2 : y^2≤1 := by simpa using (sq_le_sq.mpr (by simpa using hy : |y|≤|(1:ℝ)|))
    calc (1+y^2)*y^2*‖completedRiemannZeta₀ s‖^2 ≤
        2*y^2*((1/32:ℝ)^2) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)) hsq
            (sq_nonneg _) (by positivity)
      _ = y^2/512 := by ring
  have hxi : -xiEntire s = 1+A := by unfold xiEntire A; ring
  have hsq : ‖xiEntire s‖^2 = 1+2*A.re+‖A‖^2 := by
    rw [← norm_neg,hxi,← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply]
    ring
  change _ ≤ ‖xiEntire s‖^2 ∧ ‖xiEntire s‖^2 ≤ _
  rw [hsq]
  have hr := abs_le.mp hA_re
  constructor <;> nlinarith [sq_nonneg ‖A‖]

private theorem U_near_norm {t : ℝ} (ht : 0≤t) (ht' : t≤1/4) :
    ‖U_mellin (I*(t:ℂ))‖ ≤ 1+(21/10:ℝ)*t^2 := by
  obtain ⟨h₂,_⟩ := xi_one_imag_near_bounds (y:=2*t) (by
    rw [abs_of_nonneg (by positivity)]; linarith)
  obtain ⟨_,h₄⟩ := xi_one_imag_near_bounds (y:=4*t) (by
    rw [abs_of_nonneg (by positivity)]; linarith)
  have he := congrArg (fun x : ℝ => x^2) (U_norm_mul_xi t)
  rw [mul_pow] at he
  have ht2 : t^2≤1/16 := by nlinarith [mul_nonneg ht (sub_nonneg.mpr ht')]
  have hden : 0<1-(3/4:ℝ)*t^2 := by linarith
  have hbound : ‖U_mellin (I*(t:ℂ))‖^2*(1-(3/4:ℝ)*t^2) ≤ 1+(16/5:ℝ)*t^2 := by
    calc
      _ ≤ ‖U_mellin (I*(t:ℂ))‖^2*‖xiEntire (1+I*((2*t:ℝ):ℂ))‖^2 :=
        mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      _ = ‖xiEntire (1+I*((4*t:ℝ):ℂ))‖^2 := he
      _ ≤ _ := by linarith
  have hpoly : 1+(16/5:ℝ)*t^2 ≤ (1+(21/10:ℝ)*t^2)^2*(1-(3/4:ℝ)*t^2) := by
    have h := mul_nonneg (sq_nonneg (t^2)) (sub_nonneg.mpr ht2)
    nlinarith
  have hn : ‖U_mellin (I*(t:ℂ))‖^2 ≤ (1+(21/10:ℝ)*t^2)^2 :=
    le_of_mul_le_mul_right (hbound.trans hpoly) hden
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hn

private theorem zeta_near_weighted_square {t : ℝ} (ht : 0<t) (ht' : t≤1/4) :
    t^2*‖riemannZeta (1+I*((2*t:ℝ):ℂ))‖^2 ≤ 1/2 := by
  have hxi := xi_one_imag_norm_sq (show 2*t≠0 by linarith)
  have hcosh : Real.cosh (Real.pi*t) ≤ 15/8 := by
    have hπ : 0≤Real.pi*t := by positivity
    have hπ' : Real.pi*t≤1 := by nlinarith [Real.pi_lt_d2,mul_nonneg ht.le (sub_nonneg.mpr Real.pi_lt_d2.le)]
    rw [Real.cosh_eq]
    linarith [Real.exp_le_exp.mpr hπ',Real.exp_le_exp.mpr (show -(Real.pi*t)≤0 from neg_nonpos.mpr hπ),
      Real.exp_one_lt_d9,Real.exp_zero]
  obtain ⟨_,hW⟩ := xi_one_imag_near_bounds (y:=2*t) (by
    rw [abs_of_nonneg (by positivity)]; linarith)
  have ht2 : t^2≤1/16 := by nlinarith [mul_nonneg ht.le (sub_nonneg.mpr ht')]
  have hW' : ‖xiEntire (1+I*((2*t:ℝ):ℂ))‖^2 ≤ 21/20 := by linarith
  have hcoshpos := Real.cosh_pos (Real.pi*t)
  rw [show Real.pi*(2*t)/2=Real.pi*t by ring] at hxi
  have he : t^2*‖riemannZeta (1+I*((2*t:ℝ):ℂ))‖^2 =
      ‖xiEntire (1+I*((2*t:ℝ):ℂ))‖^2*Real.cosh (Real.pi*t)/(4*(1+4*t^2)) := by
    field_simp [hcoshpos.ne',show 1+4*t^2≠0 by positivity] at hxi ⊢
    nlinarith
  rw [he]
  apply (div_le_iff₀ (by positivity)).mpr
  have h := mul_le_mul hW' hcosh hcoshpos.le (by norm_num)
  nlinarith

/-- The actual degree-two residue integrand, normalized by the positive
half-weight. The estimate near zero is deliberately coarse; it suffices
when combined with the rigorous compact and tail estimates. -/
def normalizedSquareResidue (κ : ℕ) (t : ℝ) : ℝ :=
  ((κ : ℝ)-1/2)*unitEvenKernel κ t *
    ‖riemannZeta (1+I*((2*t:ℝ):ℂ))‖^2

theorem normalizedSquareResidue_near {κ : ℕ} (hκ : 2≤κ) {t : ℝ}
    (ht : 0<t) (ht' : t≤1/4) : normalizedSquareResidue κ t ≤ 7/6 := by
  let a : ℝ := (κ:ℝ)-1/2
  have ha : 3/2≤a := by
    have h : (2:ℝ)≤(κ:ℝ) := by exact_mod_cast hκ
    dsimp [a]
    linarith
  let d := ‖(a:ℂ)+I*(t:ℂ)‖
  have hd_sq : d^2=a^2+t^2 := by dsimp [d]; rw [← Complex.normSq_eq_norm_sq]; simp [Complex.normSq_apply,pow_two]
  have hd_ge : a≤d := by have h:=Complex.re_le_norm ((a:ℂ)+I*(t:ℂ)); simpa [d] using h
  have hd : 0<d := lt_of_lt_of_le (by linarith) hd_ge
  let u := a/d
  have hu : 0≤u := by dsimp [u]; positivity
  have hu₁ : u≤1 := (div_le_one hd).mpr hd_ge
  have ht2 : t^2≤1/16 := by nlinarith [mul_nonneg ht.le (sub_nonneg.mpr ht')]
  have hu_low : 1-(2/9:ℝ)*t^2≤u := by
    let x := t^2/a^2
    have ha0 : 0<a := by linarith
    have ha2 : (9/4:ℝ)≤a^2 := by nlinarith
    have hx0 : 0≤x := by dsimp [x]; positivity
    have hxB : x≤(4/9:ℝ)*t^2 := by
      apply (div_le_iff₀ (by positivity : 0<a^2)).mpr
      have h := mul_le_mul_of_nonneg_right ha2 (sq_nonneg t)
      nlinarith
    have hx1 : x≤1 := by linarith
    have hpoly : (1-x/2)^2*(1+x)≤1 := by
      have h := mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx1)
      nlinarith
    have hu_sq : u^2=1/(1+x) := by
      unfold u x
      rw [div_pow,hd_sq]
      field_simp
    have hh : 1-x/2≤u := by
      apply (sq_le_sq₀ (by linarith) hu).mp
      rw [hu_sq]
      exact (le_div_iff₀ (by positivity)).mpr hpoly
    exact (show 1-(2/9:ℝ)*t^2≤1-x/2 by linarith).trans hh
  have he : a*‖E_unit κ (I*(t:ℂ))‖ = u*‖U_mellin (I*(t:ℂ))‖ := by
    have h := E_unit_norm_mul_den hκ t
    change ‖E_unit κ (I*(t:ℂ))‖*d=‖U_mellin (I*(t:ℂ))‖ at h
    rw [← h]
    unfold u
    field_simp
  have hU := U_near_norm ht.le ht'
  have hK : a*unitEvenKernel κ t ≤ (7/3:ℝ)*t^2 := by
    change a*((E_unit κ (I*(t:ℂ))).re-a/(a^2+t^2)) ≤ _
    calc
      _ ≤ a*‖E_unit κ (I*(t:ℂ))‖-a*a/(a^2+t^2) := by
        rw [mul_sub,mul_div_assoc]
        exact sub_le_sub_right (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (by linarith)) _
      _ = u*(‖U_mellin (I*(t:ℂ))‖-u) := by
        rw [he,show a*a/(a^2+t^2)=u*u by unfold u; rw [← hd_sq]; field_simp]
        ring
      _ ≤ u*((7/3:ℝ)*t^2) := by
        apply mul_le_mul_of_nonneg_left _ hu
        nlinarith
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hu₁ (show 0≤(7/3:ℝ)*t^2 by positivity)
  unfold normalizedSquareResidue
  change a*unitEvenKernel κ t*‖riemannZeta (1+I*((2*t:ℝ):ℂ))‖^2 ≤ _
  have h := mul_le_mul_of_nonneg_right hK (sq_nonneg ‖riemannZeta (1+I*((2*t:ℝ):ℂ))‖)
  have hz := zeta_near_weighted_square ht ht'
  nlinarith

/-- Exact cancellation of one zeta factor in the modulus of the
completed-zeta quotient. This is the sharp identity used on the compact
part of the residue integral. -/
theorem weighted_U_exact_sq {t : ℝ} (ht : 0<t) :
    ‖U_mellin (I*(t:ℂ))‖^2 * ‖riemannZeta (1+I*((2*t:ℝ):ℂ))‖^2 =
      (4*(1+16*t^2)/(1+4*t^2)) *
        (Real.cosh (Real.pi*t)/Real.cosh (2*(Real.pi*t))) *
        ‖riemannZeta (1+I*((4*t:ℝ):ℂ))‖^2 := by
  have hs := congrArg (fun x : ℝ => x^2) (U_norm_mul_xi t)
  rw [mul_pow,xi_one_imag_norm_sq (by linarith : 2*t≠0),
    xi_one_imag_norm_sq (by linarith : 4*t≠0)] at hs
  have hc1 := Real.cosh_pos (Real.pi*t)
  have hc2 := Real.cosh_pos (2*(Real.pi*t))
  rw [show Real.pi*(2*t)/2 = Real.pi*t by ring,
    show Real.pi*(4*t)/2 = 2*(Real.pi*t) by ring] at hs
  field_simp [hc1.ne',hc2.ne'] at hs ⊢
  nlinarith [mul_pos ht hc1,mul_pos ht hc2]

/-- A pointwise interval upper bound for the actual symmetric-square
integrand, uniform in the holomorphic weight. -/
theorem normalizedSquareResidue_interval {κ : ℕ} (hκ : 2≤κ)
    {t b s r L U V : ℝ} (ht : 0<t) (htb : t≤b)
    (hs : 0≤s) (hsb : s^2*(1+4*b^2/9)≤1)
    (hr : 0≤r) (hrb : 4*(1+16*t^2)/(1+4*t^2) *
      (Real.cosh (Real.pi*t)/Real.cosh (2*(Real.pi*t)))≤r^2)
    (hL : 0≤L) (hZL : L≤‖riemannZeta (1+I*((2*t:ℝ):ℂ))‖)
    (hZU : ‖riemannZeta (1+I*((2*t:ℝ):ℂ))‖≤U)
    (hZV : ‖riemannZeta (1+I*((4*t:ℝ):ℂ))‖≤V) :
    normalizedSquareResidue κ t ≤ max (r*U*V-s*L^2) (s*(r*U*V-s*L^2)) := by
  let a : ℝ := (κ:ℝ)-1/2
  have ha : 3/2≤a := by
    have h : (2:ℝ)≤(κ:ℝ) := by exact_mod_cast hκ
    dsimp [a]
    linarith
  let d := ‖(a:ℂ)+I*(t:ℂ)‖
  have hd_sq : d^2=a^2+t^2 := by
    dsimp [d]; rw [← Complex.normSq_eq_norm_sq]; simp [Complex.normSq_apply,pow_two]
  have hd_ge : a≤d := by
    have h:=Complex.re_le_norm ((a:ℂ)+I*(t:ℂ))
    simpa [d] using h
  have hd : 0<d := lt_of_lt_of_le (by linarith) hd_ge
  let u := a/d
  have hu : 0≤u := by dsimp [u]; positivity
  have hu₁ : u≤1 := (div_le_one hd).mpr hd_ge
  have hsu : s≤u := by
    have h₁ : t^2≤b^2 := pow_le_pow_left₀ ht.le htb 2
    have h₂ : (9/4:ℝ)≤a^2 := by nlinarith
    have h₃ : t^2≤a^2*(4*b^2/9) := by
      calc t^2 ≤ b^2 := h₁
        _ = (9/4:ℝ)*(4*b^2/9) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h₂ (by positivity)
    have h₄ : a^2+t^2≤a^2*(1+4*b^2/9) := by linarith
    have h₅ : s^2*(a^2+t^2)≤a^2 := by
      calc _ ≤ s^2*(a^2*(1+4*b^2/9)) := mul_le_mul_of_nonneg_left h₄ (sq_nonneg _)
        _ = a^2*(s^2*(1+4*b^2/9)) := by ring
        _ ≤ a^2*1 := mul_le_mul_of_nonneg_left hsb (sq_nonneg _)
        _ = a^2 := by ring
    apply (sq_le_sq₀ hs hu).mp
    dsimp [u]; rw [div_pow,hd_sq]
    exact (le_div_iff₀ (by positivity)).mpr h₅
  have he : a*‖E_unit κ (I*(t:ℂ))‖ = u*‖U_mellin (I*(t:ℂ))‖ := by
    have h := E_unit_norm_mul_den hκ t
    change ‖E_unit κ (I*(t:ℂ))‖*d=‖U_mellin (I*(t:ℂ))‖ at h
    rw [← h]; unfold u; field_simp
  have hK : a*unitEvenKernel κ t ≤ u*(‖U_mellin (I*(t:ℂ))‖-u) := by
    change a*((E_unit κ (I*(t:ℂ))).re-a/(a^2+t^2)) ≤ _
    calc
      _ ≤ a*‖E_unit κ (I*(t:ℂ))‖-a*a/(a^2+t^2) := by
        rw [mul_sub,mul_div_assoc]
        exact sub_le_sub_right (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (by linarith)) _
      _ = _ := by
        rw [he,show a*a/(a^2+t^2)=u*u by unfold u; rw [← hd_sq]; field_simp]
        ring
  let Z := ‖riemannZeta (1+I*((2*t:ℝ):ℂ))‖
  let W := ‖riemannZeta (1+I*((4*t:ℝ):ℂ))‖
  let X := ‖U_mellin (I*(t:ℂ))‖
  have hZ : 0≤Z := norm_nonneg _
  have hW : 0≤W := norm_nonneg _
  have hX : 0≤X := norm_nonneg _
  have hZX : X*Z≤r*W := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,mul_pow]
    exact (weighted_U_exact_sq ht).le.trans (mul_le_mul_of_nonneg_right hrb (sq_nonneg W))
  have hXZ : X*Z^2≤r*U*V := by
    calc X*Z^2 = (X*Z)*Z := by ring
      _ ≤ (r*W)*Z := mul_le_mul_of_nonneg_right hZX hZ
      _ = r*(Z*W) := by ring
      _ ≤ r*(U*V) := mul_le_mul_of_nonneg_left
        (mul_le_mul hZU hZV hW (hZ.trans hZU)) hr
      _ = _ := by ring
  have hLZ : s*L^2≤u*Z^2 := mul_le_mul hsu
    (pow_le_pow_left₀ hL hZL 2) (sq_nonneg L) hu
  let B := r*U*V-s*L^2
  have hBound : normalizedSquareResidue κ t≤u*B := by
    change a*unitEvenKernel κ t*Z^2≤_
    calc
      _ ≤ (u*(X-u))*Z^2 := mul_le_mul_of_nonneg_right hK (sq_nonneg Z)
      _ = u*(X*Z^2-u*Z^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub hXZ hLZ) hu
  apply hBound.trans
  by_cases hB : 0≤B
  · exact (show u*B≤B by nlinarith [mul_nonneg (sub_nonneg.mpr hu₁) hB]).trans (le_max_left _ _)
  · exact (mul_le_mul_of_nonpos_right hsu (le_of_not_ge hB)).trans (le_max_right _ _)

end

end TruthMines.Results.BeyondEndoscopySymPower
