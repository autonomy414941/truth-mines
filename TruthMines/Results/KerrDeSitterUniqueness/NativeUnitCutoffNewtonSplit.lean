/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeProjectedNewtonPotentialBounds
import all TruthMines.Results.KerrDeSitterUniqueness.NativeFlatLiftDensityGradientL5
import Mathlib.Tactic

/-! # Smooth unit-window Newton splitting of the potential contribution

The source is minus one half of the actual potential multiplied by
a genuine radius-one-to-two smooth cutoff. Outside its support it is
zero; no hard-cutoff smoothness is used. Local data on a larger ball
are extended smoothly before multiplication. The resulting smooth
Newton potential has the required uniform value bound and a genuine
flat L5 majorant for its first derivatives.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric
open scoped ENNReal ContDiff Topology Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
open TruthMines.Results.KerrDeSitterUniqueness.NewtonFundamental
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

def unitNewtonCutoff {n:ℕ}(c:Euclidean n):ContDiffBump c:=
  ⟨1,2,by norm_num,by norm_num⟩

def unitNewtonSource {n:ℕ}(c:Euclidean n)(V:Euclidean n→ℝ)(x:Euclidean n):ℝ:=
  unitNewtonCutoff c x*(-V x/2)

theorem unitNewtonSource_properties {n:ℕ}{projection:Euclidean n→Euclidean 2}
    (c:Euclidean n)(Vp:Euclidean n→ℝ)(hp:ContDiffOn ℝ ∞ Vp (ball c 3))
    (V:Euclidean 2→ℝ)(hV0:∀x,0≤V x)
    (hComp:∀x∈ball c 2,|Vp x|≤V (projection x)):
    ∃VpExt:Euclidean n→ℝ,ContDiff ℝ ∞ VpExt ∧ EqOn VpExt Vp (closedBall c 2) ∧
      let f:=unitNewtonSource c VpExt
      ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      (∀x∈ball c 1,f x= -Vp x/2) ∧
      (∀x∉ball c 2,f x=0) ∧ (∀x,|f x|≤V (projection x)):=by
  obtain ⟨vp,hvp,he,_⟩:=exists_smooth_ball_extension (r:=2) (R:=3) (by norm_num) (by norm_num) hp
  let χ:=unitNewtonCutoff c
  let f:=unitNewtonSource c vp
  have hfs:ContDiff ℝ ∞ f:=χ.contDiff.mul (hvp.neg.div_const _)
  have hfc:HasCompactSupport f:=χ.hasCompactSupport.mul_right
  have hsupp:∀x∉ball c 2,f x=0:=by
    intro x hx
    change χ x*(-vp x/2)=0
    rw [χ.zero_of_le_dist (by exact le_of_not_gt (fun h=>hx (mem_ball.mpr h))),zero_mul]
  refine ⟨vp,hvp,he,hfs,hfc,?_,hsupp,?_⟩
  · intro x hx
    have hχ:χ x=1:=χ.one_of_mem_closedBall (ball_subset_closedBall hx)
    change χ x*(-vp x/2)= -Vp x/2
    rw [hχ,he (closedBall_subset_closedBall (by norm_num : (1:ℝ)≤2) (ball_subset_closedBall hx)),one_mul]
  · intro x
    by_cases hx:x∈ball c 2
    · change |χ x*(-vp x/2)|≤V (projection x)
      rw [abs_mul,abs_of_nonneg χ.nonneg,abs_div,abs_neg,abs_of_pos (by norm_num:0<(2:ℝ)),
        he (ball_subset_closedBall hx)]
      exact ((mul_le_of_le_one_left (by positivity : 0≤|Vp x|/2) χ.le_one).trans
        (by linarith only [abs_nonneg (Vp x)])).trans (hComp x hx)
    · change |f x|≤V (projection x)
      rw [hsupp x hx,abs_zero];exact hV0 _

theorem flatPotentialMomentFive_scale {G:Euclidean 2→ℝ}(hG:Measurable G)
    {a N:ℝ}(ha:0≤a)(_hN:0≤N)(hM:flatPotentialMomentFive G≤ENNReal.ofReal N):
    flatPotentialMomentFive (fun x=>a*G x)≤ENNReal.ofReal (a^5*N):=by
  unfold flatPotentialMomentFive at hM ⊢
  simp_rw [ENNReal.ofReal_mul ha,ENNReal.rpow_ofNat,mul_pow]
  rw [lintegral_const_mul _ (hG.ennreal_ofReal.pow_const 5)]
  simp only [ENNReal.rpow_ofNat] at hM
  exact (mul_le_mul_of_nonneg_left hM bot_le).trans_eq (by
    rw [ENNReal.ofReal_mul (pow_nonneg ha _),ENNReal.ofReal_pow ha])

private theorem real_grad_majorant {x y k:ℝ}(hy:0≤y)(hk:0≤k)
    (H:ENNReal.ofReal x≤ENNReal.ofReal k*ENNReal.ofReal y):x≤k*y:=by
  rw [←ENNReal.ofReal_mul hk] at H
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hk hy)).1 H

theorem projected_unit_cutoff_newton_split {p:ℕ}(hp:0<p)
    {projection:Euclidean (p+2)→Euclidean 2}(hproj:Measurable projection){C M:ℝ}(hC:0≤C)(hM:0≤M)
    (hker:HasFlatLiftKernelBounds projection p C):
    ∃W≥0,∃N≥0,∀(V:Euclidean 2→ℝ),Measurable V→(∀x,0≤V x)→
      (∃B≥0,∀x,V x≤B)→flatPotentialMomentThreeHalves V≤ENNReal.ofReal M→
      ∀(c:Euclidean (p+2))(Vp:Euclidean (p+2)→ℝ),
      ContDiffOn ℝ ∞ Vp (ball c 3)→(∀x∈ball c 2,|Vp x|≤V (projection x))→
      ∃VpExt:Euclidean (p+2)→ℝ,ContDiff ℝ ∞ VpExt ∧ EqOn VpExt Vp (closedBall c 2) ∧
        let f:=unitNewtonSource c VpExt
        let w₀:=euclideanConvolution f (gamma (p+2))
        let G:=fun z=>(euclideanSurfaceMass (p+2))⁻¹*C*flatNewtonInverseMajorant 3 V z
        ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ ContDiff ℝ ∞ w₀ ∧
          (∀x∈ball c 1,Δ w₀ x= -Vp x/2) ∧ (∀x∈ball c 1,|w₀ x|≤W) ∧
          Measurable G ∧ (∀z,0≤G z) ∧ flatPotentialMomentFive G≤ENNReal.ofReal N ∧
          (∀x∈ball c 1,‖fderiv ℝ w₀ x‖≤G (projection x)):=by
  obtain ⟨A,hA,L,hL,hMaj⟩:=flatNewton_majorants (r:=3) (by norm_num) hM
  have hS:0<euclideanSurfaceMass (p+2):=euclideanSurfaceMass_pos (by omega)
  let a:=valueConstant (p+2)*C
  let b:=(euclideanSurfaceMass (p+2))⁻¹*C
  have ha:0≤a:=mul_nonneg (abs_nonneg _) hC
  have hb:0≤b:=by dsimp[b];positivity
  refine ⟨a*A,by positivity,b^5*L,by positivity,?_⟩
  intro V hV hV0 hVB hV3 c Vp hVp hComp
  obtain ⟨vp,hvp,he,hfs,hfc,hfEq,hSupp,hfv⟩:=unitNewtonSource_properties c Vp hVp V hV0 hComp
  obtain ⟨hValue,hGm,hG0,hGConv,hG5⟩:=hMaj V hV hV0 hVB hV3
  have H:=projected_smooth_newton_bounds hp hproj hC hker V hV hV0 c
    (unitNewtonSource c vp) hfs hfc hSupp hfv
  refine ⟨vp,hvp,he,hfs,hfc,H.1,?_,?_,hGm.const_mul b,fun z=>mul_nonneg hb (hG0 z),?_,?_⟩
  · intro x hx
    exact (H.2.1 x).trans (hfEq x hx)
  · intro x hx
    exact real_grad_majorant hA ha ((H.2.2.1 x hx).trans (mul_le_mul_of_nonneg_left (hValue _) bot_le))
  · exact flatPotentialMomentFive_scale hGm hb hL hG5
  · intro x hx
    have H0:=H.2.2.2 x hx
    rw [hGConv] at H0
    exact real_grad_majorant (hG0 _) hb H0

theorem planar_unit_cutoff_newton_split {M:ℝ}(hM:0≤M):
    ∃W≥0,∃N≥0,∀(V:Plane→ℝ),Measurable V→(∀x,0≤V x)→
      (∃B≥0,∀x,V x≤B)→flatPotentialMomentThreeHalves V≤ENNReal.ofReal M→
      ∀(c:Plane)(Vp:Plane→ℝ),ContDiffOn ℝ ∞ Vp (ball c 3)→(∀x∈ball c 2,|Vp x|≤V x)→
      ∃VpExt:Plane→ℝ,ContDiff ℝ ∞ VpExt ∧ EqOn VpExt Vp (closedBall c 2) ∧
        let f:=unitNewtonSource c VpExt
        let w₀:=euclideanConvolution f (planarGamma 3)
        let G:=fun z=>2*surfaceMass⁻¹*flatNewtonInverseMajorant 3 V z
        ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ ContDiff ℝ ∞ w₀ ∧
          (∀x∈ball c 1,Δ w₀ x= -Vp x/2) ∧ (∀x∈ball c 1,|w₀ x|≤W) ∧
          Measurable G ∧ (∀z,0≤G z) ∧ flatPotentialMomentFive G≤ENNReal.ofReal N ∧
          (∀x∈ball c 1,‖fderiv ℝ w₀ x‖≤G x):=by
  obtain ⟨A,hA,L,hL,hMaj⟩:=flatNewton_majorants (r:=3) (by norm_num) hM
  let a:=surfaceMass⁻¹
  let b:=2*a
  have ha:0≤a:=inv_nonneg.mpr surfaceMass_pos.le
  have hb:0≤b:=by dsimp[b];positivity
  refine ⟨a*A,by positivity,b^5*L,by positivity,?_⟩
  intro V hV hV0 hVB hV3 c Vp hVp hComp
  obtain ⟨vp,hvp,he,hfs,hfc,hfEq,hSupp,hfv⟩:=
    unitNewtonSource_properties (projection:=id) c Vp hVp V hV0 hComp
  obtain ⟨hValue,hGm,hG0,hGConv,hG5⟩:=hMaj V hV hV0 hVB hV3
  have H:=planar_projected_smooth_newton_bounds V hV hV0 c (unitNewtonSource c vp) hfs hfc hSupp hfv
  let w₀:=euclideanConvolution (unitNewtonSource c vp) (planarGamma 3)
  refine ⟨vp,hvp,he,hfs,hfc,H.1,?_,?_,hGm.const_mul b,fun z=>mul_nonneg hb (hG0 z),?_,?_⟩
  · intro x hx
    exact (H.2.1 x).trans (hfEq x hx)
  · intro x hx
    exact real_grad_majorant hA ha ((H.2.2.1 x hx).trans (mul_le_mul_of_nonneg_left (hValue _) bot_le))
  · exact flatPotentialMomentFive_scale hGm hb hL hG5
  · intro x hx
    let P:=a*flatNewtonInverseMajorant 3 V x
    have hP:0≤P:=mul_nonneg ha (hG0 x)
    have Hpart(i:Fin 2):|partialDeriv i w₀ x|≤P:=by
      have H0:=H.2.2.2 x hx i
      rw [hGConv] at H0
      exact real_grad_majorant (hG0 x) ha H0
    have Hsq:‖fderiv ℝ w₀ x‖^2≤2*P^2:=by
      rw [euclidean_fderiv_norm_sq,Fin.sum_univ_two]
      have h0:=pow_le_pow_left₀ (abs_nonneg _) (Hpart 0) 2
      have h1:=pow_le_pow_left₀ (abs_nonneg _) (Hpart 1) 2
      rw [sq_abs] at h0 h1
      linarith only [h0,h1]
    change ‖fderiv ℝ w₀ x‖≤2*surfaceMass⁻¹*flatNewtonInverseMajorant 3 V x
    rw [mul_assoc]
    change ‖fderiv ℝ w₀ x‖≤2*P
    have HH:‖fderiv ℝ w₀ x‖^2≤(2*P)^2:=Hsq.trans (by nlinarith only [sq_nonneg P])
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) HH


/-- Combine the actual flat drift and the separated Newton-gradient
majorants. This is the L5 input of the coupled absorption, with no
smallness requirement on either of these prescribed moments. -/
theorem flatPotentialMomentFive_drift_majorant
    (B G:Euclidean 2→ℝ)(hB:Measurable B)(hG:Measurable G)
    (hB0:∀x,0≤B x)(hG0:∀x,0≤G x){NB NG:ℝ}(hNB:0≤NB)(hNG:0≤NG)
    (hMB:flatPotentialMomentFive B≤ENNReal.ofReal NB)
    (hMG:flatPotentialMomentFive G≤ENNReal.ofReal NG):
    Measurable (fun x=>B x+4*G x) ∧ (∀x,0≤B x+4*G x) ∧
      flatPotentialMomentFive (fun x=>B x+4*G x)≤ENNReal.ofReal (32*(NB+4^5*NG)):=by
  refine ⟨hB.add (hG.const_mul _),fun x=>add_nonneg (hB0 x) (mul_nonneg (by norm_num) (hG0 x)),?_⟩
  have H:=flatPotentialMomentFive_scale hG (a:=4) (by norm_num) hNG hMG
  let b:=fun x=>ENNReal.ofReal (B x)
  let g:=fun x=>ENNReal.ofReal (4*G x)
  have hb:Measurable b:=hB.ennreal_ofReal
  have hg:Measurable g:=(hG.const_mul _).ennreal_ofReal
  have hG4:∀x:Euclidean 2,0≤4*G x:=fun x=>mul_nonneg (by norm_num) (hG0 x)
  unfold flatPotentialMomentFive at hMB H ⊢
  simp_rw [ENNReal.ofReal_add (hB0 _) (hG4 _),ENNReal.rpow_ofNat]
  have E:(∫⁻ x,(b x+g x)^5)≤(2:ℝ≥0∞)^5*(∫⁻ x,b x^5+g x^5):=by
    have hsum:Measurable (fun x=>b x^5+g x^5):=(hb.pow_const 5).add (hg.pow_const 5)
    rw [←lintegral_const_mul _ hsum]
    exact lintegral_mono fun x=>ennreal_add_pow_five_le _ _
  refine E.trans ?_
  rw [lintegral_add_left (hb.pow_const 5)]
  simp only [ENNReal.rpow_ofNat] at hMB H
  have H0:=add_le_add hMB H
  have H1:(2:ℝ≥0∞)^5*((∫⁻ x,b x^5)+(∫⁻ x,g x^5))≤
      (2:ℝ≥0∞)^5*(ENNReal.ofReal NB+ENNReal.ofReal (4^5*NG)):=
    mul_le_mul_of_nonneg_left H0 bot_le
  refine H1.trans_eq ?_
  rw [←ENNReal.ofReal_add hNB (by positivity : 0≤4^5*NG),
    show (2:ℝ≥0∞)^5=ENNReal.ofReal 32 by norm_num,
    ←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤32)]

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
