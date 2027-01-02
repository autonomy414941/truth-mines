/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCoupledGradientAbsorption
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCoupledFlatKernelMoments
import all TruthMines.Results.KerrDeSitterUniqueness.NativeEuclideanLocalWeakSchauder
import Mathlib.Tactic

/-! # Local coupled gradient estimate with explicit flat source moments

For the signed Euclidean fields of Theorem D, the weighted maximum
of each true derivative is evaluated on its own admissible ball.
The potential contribution has already been split off; the required
Newton-gradient moment, drift moment and small oscillation are inputs.
Nothing about the physical existence of those inputs is asserted here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory
open scoped ENNReal ContDiff Topology Laplacian
open TruthMines.Core.Analysis.EllipticRegularity

namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

private theorem weighted_gradient_maximum {n:ℕ}(u:Euclidean n→ℝ)
    (hu:ContDiff ℝ ∞ u)(c:Euclidean n):
    ∃z∈closedBall c 1,∃ A≥0,
      A=(1-dist z c)*‖fderiv ℝ u z‖ ∧
      ∀x∈closedBall c 1,(1-dist x c)*‖fderiv ℝ u x‖≤A:=by
  let W:=fun x:Euclidean n=>(1-dist x c)*‖fderiv ℝ u x‖
  have hW:Continuous W:=
    (continuous_const.sub (continuous_id.dist continuous_const)).mul
      (hu.continuous_fderiv (by simp)).norm
  obtain ⟨z,hz,hmax⟩:=(isCompact_closedBall c 1).exists_isMaxOn
    ⟨c,mem_closedBall_self (by norm_num)⟩ hW.continuousOn
  exact ⟨z,hz,W z,mul_nonneg (sub_nonneg.mpr (mem_closedBall.mp hz)) (norm_nonneg _),rfl,hmax⟩

private theorem weighted_gradient_ball {n:ℕ}{u:Euclidean n→ℝ}{c z:Euclidean n}{A θ:ℝ}
    (_hA:0≤A)(hz:z∈ball c 1)(hθ:0<θ)(hθ':θ≤1/2)
    (hmax:∀x∈closedBall c 1,(1-dist x c)*‖fderiv ℝ u x‖≤A):
    let d:=1-dist z c
    let r:=θ*d
    0<d ∧ d≤1 ∧ 0<r ∧ r<d ∧ r≤θ ∧ ball z r⊆ball c 1 ∧
      ∀x∈ball z r,‖fderiv ℝ u x‖≤2*A/d:=by
  dsimp only
  let d:=1-dist z c
  have hd:0<d:=sub_pos.mpr (mem_ball.mp hz)
  have hd1:d≤1:=by dsimp[d];linarith [dist_nonneg (x:=z) (y:=c)]
  have hr:0<θ*d:=mul_pos hθ hd
  have hr':θ*d<d:=by nlinarith only [mul_le_mul_of_nonneg_right hθ' hd.le,hd]
  have hrθ:θ*d≤θ:=mul_le_of_le_one_right hθ.le hd1
  have hsub:ball z (θ*d)⊆ball c 1:=by
    intro x hx
    exact mem_ball.mpr (by
      have H:=mem_ball.mp hx
      dsimp[d] at hr'
      linarith [dist_triangle x z c])
  refine ⟨hd,hd1,hr,hr',hrθ,hsub,?_⟩
  intro x hx
  have hxd:d/2≤1-dist x c:=by
    have H:=mem_ball.mp hx
    have H2:=mul_le_mul_of_nonneg_right hθ' hd.le
    dsimp[d] at H H2 ⊢
    linarith [dist_triangle x z c]
  have H: (d/2)*‖fderiv ℝ u x‖≤A:=
    (mul_le_mul_of_nonneg_right hxd (norm_nonneg _)).trans (hmax x (ball_subset_closedBall (hsub hx)))
  apply (le_div_iff₀ hd).2
  linarith only [H]

private theorem center_source_bound {p:ℕ}{z:Euclidean (p+2)}{r:ℝ}(hr:0<r)
    {V f:Euclidean (p+2)→ℝ}(hf:Continuous f)(_hV:∀x,0≤V x)
    {a b c K1 K2:ℝ}(ha:0≤a)(hb:0≤b)(_hc:0≤c)
    (h1:IntegrableOn (fun x=>inverseGradientKernel z x*V x) (ball z r))
    (h2:IntegrableOn (fun x=>inverseGradientKernel z x*V x^2) (ball z r))
    (hM1:(∫ x in ball z r,inverseGradientKernel z x*V x)≤K1)
    (hM2:(∫ x in ball z r,inverseGradientKernel z x*V x^2)≤K2)
    (hbound:∀x∈ball z r, |f x|≤a*V x+b*V x^2+c):
    (∫ x in ball z r,inverseGradientKernel z x*|f x|)≤
      a*K1+b*K2+c*(euclideanSurfaceMass (p+2)*r):=by
  have hI:IntegrableOn (fun x=>inverseGradientKernel z x*|f x|) (ball z r):=by
    simpa [inverseGradientKernel,norm_sub_rev] using greenInvGradient_integrable hr hf.abs z
  have hs:=inverseGradientKernel_integral z hr
  have hJ:IntegrableOn (fun x=>a*(inverseGradientKernel z x*V x)+
    b*(inverseGradientKernel z x*V x^2)+c*inverseGradientKernel z x) (ball z r):=
    ((h1.const_mul a).add (h2.const_mul b)).add (hs.1.const_mul c)
  have H:=setIntegral_mono_on hI hJ measurableSet_ball (fun x hx=>by
    have E:=mul_le_mul_of_nonneg_left (hbound x hx) (inverseGradientKernel_nonneg z x)
    convert E using 1;ring)
  refine H.trans ?_
  have hV12:IntegrableOn (fun x=>a*(inverseGradientKernel z x*V x)+b*(inverseGradientKernel z x*V x^2)) (ball z r):=(h1.const_mul a).add (h2.const_mul b)
  rw [integral_add hV12 (hs.1.const_mul c),
    integral_add (h1.const_mul a) (h2.const_mul b),
    integral_const_mul,integral_const_mul,integral_const_mul,hs.2]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hM1 ha)
    (mul_le_mul_of_nonneg_left hM2 hb)) (le_refl _)

/-- The actual PDE absorption, with the already proved ball-center
gradient estimate as a separate input so that either planar or lifted
Euclidean estimates can be used without altering the proof. -/
theorem euclidean_coupled_gradient_bound_of_center {p:ℕ}{C₀ M K T:ℝ}
    (hC₀:0≤C₀)(hM:0≤M)(hK:0≤K)(hT:0≤T)
    (hcenter:∀(u:Euclidean (p+2)→ℝ)(z:Euclidean (p+2))(r:ℝ),0<r→
      ContDiff ℝ ∞ u→∀N≥0,(∀x∈ball z r,|u x-u z|≤N)→
      ‖fderiv ℝ u z‖≤C₀*(N/r+∫ x in ball z r,inverseGradientKernel z x*|Δ u x|)):
    ∃εcap>0,∃L≥0,∀(ε:ℝ)(c:Euclidean (p+2))(u ψ V:Euclidean (p+2)→ℝ),
      0≤ε→ε≤εcap→ContDiff ℝ ∞ u→ContDiff ℝ ∞ ψ→
      (∀x,0≤V x)→
      (∀x∈ball c 1,|u x|≤M)→(∀x∈ball c 1,|ψ x|≤ε)→
      (∀x∈ball c 1,|Δ u x|≤V x*‖fderiv ℝ u x‖+V x^2+T*‖fderiv ℝ ψ x‖^2)→
      (∀x∈ball c 1,|Δ ψ x|≤V x*‖fderiv ℝ ψ x‖+4*‖fderiv ℝ u x‖*‖fderiv ℝ ψ x‖)→
      (∀z∈ball c 1,∀r:ℝ,0 < r → r ≤ (1-dist z c)/2→
        (IntegrableOn (fun x=>inverseGradientKernel z x*V x) (ball z r) ∧
          (∫ x in ball z r,inverseGradientKernel z x*V x)≤K*r^(3/5:ℝ)) ∧
        (IntegrableOn (fun x=>inverseGradientKernel z x*V x^2) (ball z r) ∧
          (∫ x in ball z r,inverseGradientKernel z x*V x^2)≤K))→
      ∀x∈closedBall c (1/2),‖fderiv ℝ u x‖≤L ∧ ‖fderiv ℝ ψ x‖≤L*ε:=by
  let S:=euclideanSurfaceMass (p+2)
  have hS:0<S:=euclideanSurfaceMass_pos (by omega)
  let C:=C₀*(2*M+K+2*K+4*T*S+2+16*S)
  have hC:0≤C:=by dsimp[C];positivity
  obtain ⟨εcap,hεcap,J,hJ,habs⟩:=coupled_gradient_absorption hC
  refine ⟨εcap,hεcap,2*J,by positivity,?_⟩
  intro ε c u ψ V hε hε' hu hψ hV huB hψB huP hψP hmass
  obtain ⟨z,hz,A,hA,hAz,hAmax⟩:=weighted_gradient_maximum u hu c
  obtain ⟨w,hw,B,hB,hBw,hBmax⟩:=weighted_gradient_maximum ψ hψ c
  have HA:∀θ:ℝ,0<θ→θ≤1/2→ A≤C*(1/θ+θ^(3/5:ℝ)*A+θ*B^2):=by
    intro θ hθ hθhalf
    by_cases hA0:A=0
    · rw [hA0];positivity
    have hzI:z∈ball c 1:=by
      apply mem_ball.mpr
      have H:0<(1-dist z c)*‖fderiv ℝ u z‖:=by rw [←hAz];exact lt_of_le_of_ne hA (Ne.symm hA0)
      exact sub_pos.mp (pos_of_mul_pos_left H (norm_nonneg _))
    let d:=1-dist z c
    let r:=θ*d
    obtain ⟨hd,hd1,hr,hrd,hrθ,hsub,hgradU⟩:=weighted_gradient_ball hA hzI hθ hθhalf hAmax
    obtain ⟨_,_,_,_,_,_,hgradΨ⟩:=weighted_gradient_ball hB hzI hθ hθhalf hBmax
    have hrhalf:r≤d/2:=by dsimp[r];nlinarith only [mul_le_mul_of_nonneg_right hθhalf hd.le]
    obtain ⟨⟨hI1,hMass1⟩,⟨hI2,hMass2⟩⟩:=hmass z hzI r hr hrhalf
    have hsource:∀x∈ball z r,|Δ u x|≤(2*A/d)*V x+1*V x^2+T*(2*B/d)^2:=by
      intro x hx
      refine (huP x (hsub hx)).trans ?_
      have H1:=mul_le_mul_of_nonneg_left (hgradU x hx) (hV x)
      have H2:=mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hgradΨ x hx) 2) hT
      linarith only [H1,H2]
    have hLs:=center_source_bound hr (euclideanWeakSchauder_laplacian_continuous (hu.of_le (by simp))) hV
      (show 0≤2*A/d by positivity) zero_le_one (show 0≤T*(2*B/d)^2 by positivity)
      hI1 hI2 hMass1 hMass2 hsource
    have hcenterU:=hcenter u z r hr hu (2*M) (by positivity) (fun x hx=>
      (abs_sub _ _).trans ((add_le_add (huB x (hsub hx)) (huB z hzI)).trans_eq (by ring)))
    have H:=mul_le_mul_of_nonneg_left (hcenterU.trans
      (mul_le_mul_of_nonneg_left (add_le_add (le_refl _) hLs) hC₀)) hd.le
    have H':A≤C₀*(2*M/θ+2*A*(K*r^(3/5:ℝ))+K*d+4*T*B^2*S*θ):=by
      rw [show d*‖fderiv ℝ u z‖=A from hAz.symm] at H
      change A≤d*(C₀*(2*M/r+((2*A/d)*(K*r^(3/5:ℝ))+1*K+T*(2*B/d)^2*(S*r)))) at H
      have E:d*(C₀*(2*M/r+((2*A/d)*(K*r^(3/5:ℝ))+1*K+T*(2*B/d)^2*(S*r))))=
          C₀*(2*M/θ+2*A*(K*r^(3/5:ℝ))+K*d+4*T*B^2*S*θ):=by
        dsimp only [r]
        field_simp [hd.ne',hθ.ne']
        ring_nf
        field_simp [hd.ne']
        ring_nf
        have hdInv:d*d⁻¹=1:=mul_inv_cancel₀ hd.ne'
        linear_combination (C₀*M*2+C₀*θ*K*A*(d*θ)^(3/5:ℝ)*2+
          C₀*θ^2*T*B^2*S*4+d*C₀*θ*K)*hdInv
      rwa [E] at H
    have hRpow:r^(3/5:ℝ)≤θ^(3/5:ℝ):=Real.rpow_le_rpow hr.le hrθ (by norm_num)
    have hH1:2*A*(K*r^(3/5:ℝ))≤2*K*(θ^(3/5:ℝ)*A):=by
      calc
        _≤2*A*(K*θ^(3/5:ℝ)):=mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hRpow hK) (by positivity)
        _=_:=by ring
    have hθ1:θ≤1:=by linarith
    have hKd:K*d≤K/θ:= (mul_le_of_le_one_right hK hd1).trans
      (le_div_self hK hθ hθ1)
    have h1:2*M/θ+K/θ≤(2*M+K+2*K+4*T*S+2+16*S)*(1/θ):=by
      rw [show 2*M/θ+K/θ=(2*M+K)*(1/θ) by ring]
      exact mul_le_mul_of_nonneg_right (by linarith only [hK,show 0≤4*T*S by positivity,hS]) (by positivity)
    have h2:2*K*(θ^(3/5:ℝ)*A)≤(2*M+K+2*K+4*T*S+2+16*S)*(θ^(3/5:ℝ)*A):=
      mul_le_mul_of_nonneg_right (by linarith only [hM,hK,show 0≤4*T*S by positivity,hS]) (by positivity)
    have h3:4*T*B^2*S*θ≤(2*M+K+2*K+4*T*S+2+16*S)*(θ*B^2):=by
      rw [show 4*T*B^2*S*θ=(4*T*S)*(θ*B^2) by ring]
      exact mul_le_mul_of_nonneg_right (by linarith only [hM,hK,hS]) (by positivity)
    have hSum:2*M/θ+2*A*(K*r^(3/5:ℝ))+K*d+4*T*B^2*S*θ≤
        (2*M+K+2*K+4*T*S+2+16*S)*(1/θ+θ^(3/5:ℝ)*A+θ*B^2):=by
      rw [mul_add,mul_add]
      linarith only [hH1,hKd,h1,h2,h3]
    exact H'.trans ((mul_le_mul_of_nonneg_left hSum hC₀).trans_eq (by dsimp only [C];ring))
  have HB:∀θ:ℝ,0<θ→θ≤1/2→ B≤C*(ε/θ+θ^(3/5:ℝ)*B+θ*A*B):=by
    intro θ hθ hθhalf
    by_cases hB0:B=0
    · rw [hB0];positivity
    have hwI:w∈ball c 1:=by
      apply mem_ball.mpr
      have H:0<(1-dist w c)*‖fderiv ℝ ψ w‖:=by rw [←hBw];exact lt_of_le_of_ne hB (Ne.symm hB0)
      exact sub_pos.mp (pos_of_mul_pos_left H (norm_nonneg _))
    let d:=1-dist w c
    let r:=θ*d
    obtain ⟨hd,hd1,hr,hrd,hrθ,hsub,hgradΨ⟩:=weighted_gradient_ball hB hwI hθ hθhalf hBmax
    obtain ⟨_,_,_,_,_,_,hgradU⟩:=weighted_gradient_ball hA hwI hθ hθhalf hAmax
    have hrhalf:r≤d/2:=by dsimp[r];nlinarith only [mul_le_mul_of_nonneg_right hθhalf hd.le]
    obtain ⟨⟨hI1,hMass1⟩,⟨hI2,hMass2⟩⟩:=hmass w hwI r hr hrhalf
    have hsource:∀x∈ball w r,|Δ ψ x|≤(2*B/d)*V x+0*V x^2+4*(2*A/d)*(2*B/d):=by
      intro x hx
      refine (hψP x (hsub hx)).trans ?_
      have H1:=mul_le_mul_of_nonneg_left (hgradΨ x hx) (hV x)
      have H2:=mul_le_mul_of_nonneg_left
        (mul_le_mul (hgradU x hx) (hgradΨ x hx) (norm_nonneg _) (by positivity)) (by norm_num : (0:ℝ)≤4)
      linarith only [H1,H2]
    have hLs:=center_source_bound hr (euclideanWeakSchauder_laplacian_continuous (hψ.of_le (by simp))) hV
      (show 0≤2*B/d by positivity) (le_refl (0:ℝ)) (show 0≤4*(2*A/d)*(2*B/d) by positivity)
      hI1 hI2 hMass1 hMass2 hsource
    have hcenterΨ:=hcenter ψ w r hr hψ (2*ε) (by positivity) (fun x hx=>
      (abs_sub _ _).trans ((add_le_add (hψB x (hsub hx)) (hψB w hwI)).trans_eq (by ring)))
    have H:=mul_le_mul_of_nonneg_left (hcenterΨ.trans
      (mul_le_mul_of_nonneg_left (add_le_add (le_refl _) hLs) hC₀)) hd.le
    have H':B≤C₀*(2*ε/θ+2*B*(K*r^(3/5:ℝ))+16*S*θ*A*B):=by
      rw [show d*‖fderiv ℝ ψ w‖=B from hBw.symm] at H
      change B≤d*(C₀*(2*ε/r+((2*B/d)*(K*r^(3/5:ℝ))+0*K+4*(2*A/d)*(2*B/d)*(S*r)))) at H
      have E:d*(C₀*(2*ε/r+((2*B/d)*(K*r^(3/5:ℝ))+0*K+4*(2*A/d)*(2*B/d)*(S*r))))=
          C₀*(2*ε/θ+2*B*(K*r^(3/5:ℝ))+16*S*θ*A*B):=by
        dsimp only [r]
        field_simp [hd.ne',hθ.ne']
        ring_nf
        field_simp [hd.ne']
        ring_nf
        have hdInv:d*d⁻¹=1:=mul_inv_cancel₀ hd.ne'
        linear_combination (C₀*ε*2+C₀*θ*K*B*(d*θ)^(3/5:ℝ)*2+
          C₀*θ^2*B*A*S*16)*hdInv
      rwa [E] at H
    have hRpow:r^(3/5:ℝ)≤θ^(3/5:ℝ):=Real.rpow_le_rpow hr.le hrθ (by norm_num)
    have hH1:2*B*(K*r^(3/5:ℝ))≤2*K*(θ^(3/5:ℝ)*B):=by
      calc
        _≤2*B*(K*θ^(3/5:ℝ)):=mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hRpow hK) (by positivity)
        _=_:=by ring
    have h1:2*ε/θ≤(2*M+K+2*K+4*T*S+2+16*S)*(ε/θ):=by
      rw [show 2*ε/θ=2*(ε/θ) by ring]
      exact mul_le_mul_of_nonneg_right (by linarith only [hM,hK,show 0≤4*T*S by positivity,hS]) (by positivity)
    have h2:2*K*(θ^(3/5:ℝ)*B)≤(2*M+K+2*K+4*T*S+2+16*S)*(θ^(3/5:ℝ)*B):=
      mul_le_mul_of_nonneg_right (by linarith only [hM,hK,show 0≤4*T*S by positivity,hS]) (by positivity)
    have h3:16*S*θ*A*B≤(2*M+K+2*K+4*T*S+2+16*S)*(θ*A*B):=by
      rw [show 16*S*θ*A*B=(16*S)*(θ*A*B) by ring]
      exact mul_le_mul_of_nonneg_right (by linarith only [hM,hK,show 0≤4*T*S by positivity]) (by positivity)
    have hSum:2*ε/θ+2*B*(K*r^(3/5:ℝ))+16*S*θ*A*B≤
        (2*M+K+2*K+4*T*S+2+16*S)*(ε/θ+θ^(3/5:ℝ)*B+θ*A*B):=by
      rw [mul_add,mul_add]
      linarith only [hH1,h1,h2,h3]
    exact H'.trans ((mul_le_mul_of_nonneg_left hSum hC₀).trans_eq (by dsimp only [C];ring))
  have H:=habs ε A B hε hε' hA hB HA HB
  intro x hx
  have hx1:x∈closedBall c 1:=closedBall_subset_closedBall (by norm_num) hx
  have hxd:1/2≤1-dist x c:=by linarith [mem_closedBall.mp hx]
  have H1:1/2*‖fderiv ℝ u x‖≤J:=
    (mul_le_mul_of_nonneg_right hxd (norm_nonneg _)).trans ((hAmax x hx1).trans H.1)
  have H2:1/2*‖fderiv ℝ ψ x‖≤J*ε:=
    (mul_le_mul_of_nonneg_right hxd (norm_nonneg _)).trans ((hBmax x hx1).trans H.2)
  exact ⟨by linarith only [H1],by linarith only [H2]⟩

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
