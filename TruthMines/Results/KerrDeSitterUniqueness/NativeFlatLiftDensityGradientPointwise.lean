/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeRadialLiftNewtonSmallness
public import TruthMines.Results.KerrDeSitterUniqueness.NativeEuclideanGreenGradientScale
import Mathlib.Tactic

/-! # Pointwise logarithmic density gradient on a genuine lifted ball

The normalization is by the positive density at the differentiation
point. A comparable positive density on the whole larger ball and its
actual projected potential equation yield the flat inverse kernel.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal ContDiff Laplacian

namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

theorem flatLift_logDensity_gradient_pointwise {p:ℕ}(hp:0<p)
    {C R H:ℝ}(hC:0≤C)(hR:0<R)(hH:1≤H)
    {projection:Euclidean (p+2)→Euclidean 2}
    (hker:HasFlatLiftKernelBounds projection p C):
    ∃A≥0,∃B≥0,∀(V:Euclidean 2→ℝ),Measurable V→(∀z,0≤V z)→
      ∀(c:Euclidean (p+2))(u:Euclidean (p+2)→ℝ),
      ContDiff ℝ ∞ u→0<u c→
      (∀z∈closedBall c R,u c/H≤u z∧u z≤H*u c)→
      (∀z∈closedBall c R,Δ u z=-(V (projection z)*u z))→
      ∀x∈closedBall c (R/2),
      ENNReal.ofReal ‖fderiv ℝ (fun z=>Real.log (u z)) x‖≤
        ENNReal.ofReal A+ENNReal.ofReal B*
          positiveEuclideanConvolution (fun y=>ENNReal.ofReal (V y))
            (fun y=>ENNReal.ofReal (radialPower (Ioo 0 (R/4)) (-1) y)) (projection x):=by
  obtain ⟨G,hG,hgrad⟩:=euclidean_local_center_gradient_estimate (n:=p+2) (by omega)
  have hHp:0<H:=by linarith
  let r:=R/4
  have hr:0<r:=by dsimp[r];positivity
  let A:=G*(2*H^2/r)
  let B:=G*H^2*C
  have hA:0≤A:=by dsimp[A];positivity
  have hB:0≤B:=by dsimp[B];positivity
  refine ⟨A,hA,B,hB,?_⟩
  intro V hVm hV0 c u hu huc hcmp hEq x hx
  have hxR:x∈closedBall c R:=closedBall_subset_closedBall (by linarith) hx
  have hux:0<u x:=(div_pos huc hHp).trans_le (hcmp x hxR).1
  have hsub:ball x r⊆closedBall c R:=by
    intro y hy
    have hyx:=mem_ball.mp hy
    have hxc:=mem_closedBall.mp hx
    exact mem_closedBall.mpr ((dist_triangle y x c).trans (by dsimp[r] at hyx;linarith))
  let w:Euclidean (p+2)→ℝ:=(u x)⁻¹ • u
  have hw:ContDiff ℝ ∞ w:=contDiff_const.smul hu
  have hwx:w x=1:=by simp [w,Pi.smul_apply,smul_eq_mul,hux.ne']
  have hw0(y:Euclidean (p+2))(hy:y∈closedBall c R):0≤w y:=by
    have H0:0<u y:=(div_pos huc hHp).trans_le (hcmp y hy).1
    change 0≤(u x)⁻¹*u y
    positivity
  have hwB(y:Euclidean (p+2))(hy:y∈closedBall c R):w y≤H^2:=by
    change (u x)⁻¹*u y≤H^2
    rw [←div_eq_inv_mul]
    apply (div_le_iff₀ hux).2
    have hh:(u c/H)*H≤u x*H:=mul_le_mul_of_nonneg_right (hcmp x hxR).1 hHp.le
    have hhc:(u c/H)*H=u c:=div_mul_cancel₀ _ hHp.ne'
    rw [hhc] at hh
    calc
      u y≤H*u c:=(hcmp y hy).2
      _≤H*(u x*H):=mul_le_mul_of_nonneg_left hh hHp.le
      _=H^2*u x:=by ring
  have hwEq(y:Euclidean (p+2))(hy:y∈closedBall c R):Δ w y=-(V (projection y)*w y):=by
    unfold w
    rw [InnerProductSpace.laplacian_smul _ (hu.contDiffAt.of_le (by simp)),hEq y hy]
    simp only [Pi.smul_apply,smul_eq_mul]
    ring
  have hab(y:Euclidean (p+2))(hy:y∈ball x r):|w y-w x|≤2*H^2:=by
    rw [abs_le]
    have ha:=hw0 y (hsub hy)
    have hb:=hwB y (hsub hy)
    have hc:=hw0 x hxR
    have hd:=hwB x hxR
    have hh:0≤H^2:=sq_nonneg H
    constructor <;> linarith
  have hd:=hgrad w x r (R/2) hr (by dsimp[r];linarith) hw.contDiffOn (2*H^2)
    (by positivity) hab
  have hD:fderiv ℝ w x=fderiv ℝ (fun z=>Real.log (u z)) x:=by
    have H1:=((hu.differentiable (by simp) x).hasFDerivAt.const_smul ((u x)⁻¹)).fderiv
    have H2:=((hu.differentiable (by simp) x).hasFDerivAt.log hux.ne').fderiv
    rw [H2]
    exact H1
  let P:=fun y:Euclidean (p+2)=>‖y-x‖^((1:ℝ)-(p+2:ℕ))*|Δ w y|
  let f:=fun z:Euclidean 2=>ENNReal.ofReal (V z)
  have hf:Measurable f:=hVm.ennreal_ofReal
  have hP0:∀y,0≤P y:=fun y=>mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (abs_nonneg _)
  have hpow(y:Euclidean (p+2)):‖y-x‖^((1:ℝ)-(p+2:ℕ))=(‖x-y‖^(p+1))⁻¹:=by
    rw [show (1:ℝ)-(p+2:ℕ)=-((p+1:ℕ):ℝ) by push_cast;ring,
      Real.rpow_neg (norm_nonneg _),Real.rpow_natCast,norm_sub_rev]
  have hI:(∫⁻ y in ball x r,ENNReal.ofReal (P y))≤
      ENNReal.ofReal (H^2)*(∫⁻ y in ball x r,ENNReal.ofReal ((‖x-y‖^(p+1))⁻¹)*f (projection y)):=by
    rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    have hyR:=hsub hy
    have hh:0≤V (projection y)*w y:=mul_nonneg (hV0 _) (hw0 y hyR)
    have hm:P y≤H^2*((‖x-y‖^(p+1))⁻¹*V (projection y)):=by
      dsimp [P]
      rw [hpow,hwEq y hyR,abs_neg,abs_of_nonneg hh]
      calc
        _≤(‖x-y‖^(p+1))⁻¹*(V (projection y)*H^2):=by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hwB y hyR) (hV0 _))
            (inv_nonneg.mpr (pow_nonneg (norm_nonneg _) _))
        _=_:=by ring
    exact (ENNReal.ofReal_le_ofReal hm).trans (by
      rw [ENNReal.ofReal_mul (sq_nonneg H),ENNReal.ofReal_mul
        (inv_nonneg.mpr (pow_nonneg (norm_nonneg _) _))])
  have hPi:ENNReal.ofReal (∫ y in ball x r,P y)≤
      ∫⁻ y in ball x r,ENNReal.ofReal (P y):=by
    by_cases hi:IntegrableOn P (ball x r)
    · rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hP0)]
    · rw [integral_undef hi,ENNReal.ofReal_zero]
      exact bot_le
  have hPint0:0≤∫ y in ball x r,P y:=integral_nonneg hP0
  change ‖fderiv ℝ w x‖≤G*(2*H^2/r+∫ y in ball x r,P y) at hd
  rw [←hD]
  refine (ENNReal.ofReal_le_ofReal hd).trans ?_
  rw [ENNReal.ofReal_mul hG,ENNReal.ofReal_add (by positivity) hPint0,mul_add]
  have E1:ENNReal.ofReal G*ENNReal.ofReal (2*H^2/r)=ENNReal.ofReal A:=
    (ENNReal.ofReal_mul hG).symm
  rw [E1]
  apply add_le_add le_rfl
  calc
    _≤ENNReal.ofReal G*(ENNReal.ofReal (H^2)*(∫⁻ y in ball x r,
        ENNReal.ofReal ((‖x-y‖^(p+1))⁻¹)*f (projection y))):=mul_le_mul_of_nonneg_left (hPi.trans hI) bot_le
    _≤ENNReal.ofReal G*(ENNReal.ofReal (H^2)*(ENNReal.ofReal C*
      positiveEuclideanConvolution f
        (fun y=>ENNReal.ofReal (radialPower (Ioo 0 r) (-1) y)) (projection x))):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hker x r f hf).2 bot_le) bot_le
    _=_:=by
      rw [←mul_assoc,←mul_assoc,←ENNReal.ofReal_mul hG,
        ←ENNReal.ofReal_mul (mul_nonneg hG (sq_nonneg H))]

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
