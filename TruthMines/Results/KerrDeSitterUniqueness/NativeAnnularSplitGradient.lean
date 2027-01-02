/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeAnnularSectorGeometry
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCoupledNewtonSplitBound
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCoupledLocalGradientBound
import Mathlib.Tactic

/-! # One-equation annular absorption after a genuine Newton split

The first derivative of the potential and the bounded-scale
drift have separate flat L5 majorants. The remaining scalar
has the actual radius-to-the-three-fifths oscillation estimate.
The weighted gradient maximum is taken inside the annular
chart, and a fixed small relative radius absorbs its own
gradient. This chapter does not construct the potential.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory
open scoped ENNReal ContDiff Topology Laplacian
open TruthMines.Core.Analysis.EllipticRegularity

namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

private theorem annular_flat_max_moment {h G:Euclidean 2→ℝ}
    (hh:Measurable h)(_hG:Measurable G){N:ℝ}(hN:0≤N)
    (hMh:flatPotentialMomentFive h≤ENNReal.ofReal N)
    (hMG:flatPotentialMomentFive G≤ENNReal.ofReal N):
    flatPotentialMomentFive (fun x=>max (h x) (G x))≤ENNReal.ofReal (2*N):=by
  unfold flatPotentialMomentFive at *
  calc
    _≤∫⁻ x,(ENNReal.ofReal (h x))^(5:ℝ)+(ENNReal.ofReal (G x))^(5:ℝ):=by
      apply lintegral_mono
      intro x
      change (ENNReal.ofReal (max (h x) (G x)))^(5:ℝ)≤(ENNReal.ofReal (h x))^(5:ℝ)+(ENNReal.ofReal (G x))^(5:ℝ)
      rcases le_total (h x) (G x) with H|H
      · rw [max_eq_right H]
        exact le_add_of_nonneg_left bot_le
      · rw [max_eq_left H]
        exact le_add_of_nonneg_right bot_le
    _=(∫⁻ x,(ENNReal.ofReal (h x))^(5:ℝ))+(∫⁻ x,(ENNReal.ofReal (G x))^(5:ℝ)):=by
      rw [lintegral_add_left (hh.ennreal_ofReal.pow_const _)]
    _≤ENNReal.ofReal N+ENNReal.ofReal N:=add_le_add hMh hMG
    _=_:=by rw [←ENNReal.ofReal_add hN hN];congr 1;ring

private theorem annular_small_angle {C K B S:ℝ}
    (_hC:0≤C)(_hK:0≤K)(_hB:0≤B)(_hS:0≤S):
    ∃θ∈Ioc (0:ℝ) (1/2),C*(2*K*θ^(3/5:ℝ)+2*B*S*θ)≤1/2:=by
  let F(t:ℝ):ℝ:=C*(2*K*t^(3/5:ℝ)+2*B*S*t)
  have hF:Continuous F:=
    continuous_const.mul ((continuous_const.mul (continuous_id.rpow_const (fun _=>Or.inr (by norm_num)))).add
      (continuous_const.mul continuous_id))
  obtain ⟨δ,hδ,Hδ⟩:=Metric.continuousAt_iff.mp hF.continuousAt (1/2) (by norm_num)
  let θ:=min (δ/2) (1/2)
  have hθ:0<θ:=lt_min (by positivity) (by norm_num)
  have hθδ:dist θ (0:ℝ)<δ:=by
    rw [Real.dist_eq,sub_zero,abs_of_pos hθ]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have H:=Hδ hθδ
  have hF0:F 0=0:=by simp [F,Real.zero_rpow (by norm_num : (3/5:ℝ)≠0)]
  rw [hF0,Real.dist_eq,sub_zero] at H
  exact ⟨θ,⟨hθ,min_le_right _ _⟩,(le_abs_self _).trans H.le⟩

set_option maxHeartbeats 900000 in
/-- Actual one-equation annular split estimate. The two flat
L5 functions may be zero extensions of actual annular data.
Only the indicated local source and oscillation are assumed;
neither a global inverse radius moment nor the existence of
the Newton split is inferred. -/
theorem euclidean_annular_split_gradient_bound {p:ℕ}{projection:Euclidean (p+2)→Euclidean 2}
    (hproj:Measurable projection){C N B M:ℝ}(hC:0≤C)(hN:0≤N)(hB:0≤B)(hM:0≤M)
    (hker:∀(c:Euclidean (p+2))(s:ℝ)(f:Euclidean 2→ℝ≥0∞),Measurable f→
      (∫⁻ y in ball c s,ENNReal.ofReal (inverseGradientKernel c y)*f (projection y))≤
        ENNReal.ofReal C * positiveEuclideanConvolution f
          (fun y=>ENNReal.ofReal (radialPower (Ioo 0 s) (-1) y)) (projection c)):
    ∃L≥0,∀(r:ℝ),0 < r → r ≤ 1 →
      ∀(c:Euclidean (p+2))(f₁ f₀:Euclidean (p+2)→ℝ)(h G:Euclidean 2→ℝ),
      ContDiffOn ℝ ∞ f₁ (ball c (r/4))→
      (∀x∈ball c (r/4),∀y∈ball c (r/4),|f₁ x-f₁ y|≤M*r^(3/5:ℝ))→
      Measurable h→Measurable G→(∀z,0≤h z)→(∀z,0≤G z)→
      flatPotentialMomentFive h≤ENNReal.ofReal N→flatPotentialMomentFive G≤ENNReal.ofReal N→
      (∀x∈ball c (r/4),‖fderiv ℝ f₀ x‖≤G (projection x))→
      (∀x∈ball c (r/4),|Δ f₁ x|≤(B/r+h (projection x))*
        (‖fderiv ℝ f₁ x‖+‖fderiv ℝ f₀ x‖))→
      ‖fderiv ℝ f₁ c‖≤L*r^(-(2/5):ℝ):=by
  obtain ⟨K,hK,hMass⟩:=flatLift_coupled_masses hproj hC (show 0≤2*N by positivity) hker
  obtain ⟨C₀,hC₀,hcenter⟩:=euclidean_global_center_gradient p
  let S:=euclideanSurfaceMass (p+2)
  have hS:0≤S:=(euclideanSurfaceMass_pos (by omega)).le
  obtain ⟨θ,hθ,hsmall⟩:=annular_small_angle hC₀ hK hB hS
  have hθ0:0<θ:=hθ.1
  let J:=2*C₀*(M/θ+B*K+K)
  have hJ:0≤J:=by dsimp[J];positivity
  refine ⟨8*J,by positivity,?_⟩
  intro r hr hr1 c f₁ f₀ h G h₁ hosc hh hG hh0 hG0 hMh hMG hf₀ hpde
  let R:=r/8
  have hR:0<R:=by dsimp[R];positivity
  have hRr:R≤r:=by dsimp[R];linarith
  have hR1:R≤1:=hRr.trans hr1
  have hRbig:R<r/4:=by dsimp[R];linarith
  obtain ⟨u,hu,he,hLap⟩:=exists_smooth_ball_extension hR hRbig h₁
  have huD(x:Euclidean (p+2))(hx:x∈ball c R):fderiv ℝ u x=fderiv ℝ f₁ x:=by
    have E:u=ᶠ[𝓝 x]f₁:=by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      exact he (ball_subset_closedBall hy)
    exact E.fderiv_eq
  let F:Euclidean 2→ℝ:=fun z=>max (h z) (G z)
  let V:=F∘projection
  have hF:Measurable F:=hh.max hG
  have hF0(z:Euclidean 2):0≤F z:=(hh0 z).trans (le_max_left _ _)
  have hV0(z:Euclidean (p+2)):0≤V z:=hF0 _
  have hFm:flatPotentialMomentFive F≤ENNReal.ofReal (2*N):=
    annular_flat_max_moment hh hG hN hMh hMG
  have hvh(x:Euclidean (p+2)):h (projection x)≤V x:=le_max_left _ _
  have hvG(x:Euclidean (p+2)):G (projection x)≤V x:=le_max_right _ _
  let W(x:Euclidean (p+2)):ℝ:=(R-dist x c)*‖fderiv ℝ u x‖
  have hW:Continuous W:=
    (continuous_const.sub (continuous_id.dist continuous_const)).mul (hu.continuous_fderiv (by simp)).norm
  obtain ⟨z,hz,hmax⟩:=(isCompact_closedBall c R).exists_isMaxOn
    ⟨c,mem_closedBall_self hR.le⟩ hW.continuousOn
  let A:=W z
  have hA:0≤A:=mul_nonneg (sub_nonneg.mpr (mem_closedBall.mp hz)) (norm_nonneg _)
  have hAmax(x:Euclidean (p+2))(hx:x∈closedBall c R):W x≤A:=hmax hx
  have hAfinal:A≤J*r^(3/5:ℝ):=by
    by_cases hA0:A=0
    · rw [hA0];positivity
    have hzI:z∈ball c R:=by
      apply mem_ball.mpr
      exact sub_pos.mp (pos_of_mul_pos_left
        (show 0<(R-dist z c)*‖fderiv ℝ u z‖ from lt_of_le_of_ne hA (Ne.symm hA0)) (norm_nonneg _))
    let d:=R-dist z c
    let s:=θ*d
    have hd:0<d:=sub_pos.mpr (mem_ball.mp hzI)
    have hdR:d≤R:=by dsimp[d];linarith [dist_nonneg (x:=z) (y:=c)]
    have hdr:d≤r:=hdR.trans hRr
    have hd1:d≤1:=hdr.trans hr1
    have hs:0<s:=mul_pos hθ0 hd
    have hs':s<d:=by dsimp[s];nlinarith only [mul_le_mul_of_nonneg_right hθ.2 hd.le,hd]
    have hsθ:s≤θ:=mul_le_of_le_one_right hθ0.le hd1
    have hsr:s≤r:=hs'.le.trans hdr
    have hsub:ball z s⊆ball c R:=by
      intro x hx
      apply mem_ball.mpr
      have H:=mem_ball.mp hx
      dsimp[d] at hs'
      linarith [dist_triangle x z c]
    have hgrad(x:Euclidean (p+2))(hx:x∈ball z s):‖fderiv ℝ u x‖≤2*A/d:=by
      have hxd:d/2≤R-dist x c:=by
        have H:=mem_ball.mp hx
        have H2:=mul_le_mul_of_nonneg_right hθ.2 hd.le
        dsimp[s,d] at H H2 ⊢
        linarith [dist_triangle x z c]
      have E:(d/2)*‖fderiv ℝ u x‖≤A:=
        (mul_le_mul_of_nonneg_right hxd (norm_nonneg _)).trans (hAmax x (ball_subset_closedBall (hsub hx)))
      apply (le_div_iff₀ hd).mpr
      linarith only [E]
    obtain ⟨⟨hI1,hMass1⟩,⟨hI2,hMass2⟩⟩:=hMass F hF hF0 hFm z s hs (hsr.trans hr1)
    have hsource(x:Euclidean (p+2))(hx:x∈ball z s):
        |Δ u x|≤(2*A/d+B/r)*V x+1*(V x)^2+(2*A*B/(d*r)):=by
      have hxR:=hsub hx
      have hxBig:=ball_subset_ball hRbig.le hxR
      have H:=hpde x hxBig
      rw [←hLap hxR,←huD x hxR] at H
      refine H.trans ?_
      calc
        _≤(B/r+V x)*(2*A/d+V x):=
          mul_le_mul (add_le_add (le_refl (B/r)) (hvh x)) (add_le_add (hgrad x hx) ((hf₀ x hxBig).trans (hvG x)))
            (add_nonneg (norm_nonneg _) (norm_nonneg _)) (add_nonneg (div_nonneg hB hr.le) (hV0 x))
        _=_:=by field_simp [hd.ne',hr.ne'];ring
    have hLs:=center_source_bound hs (euclideanWeakSchauder_laplacian_continuous (hu.of_le (by simp))) hV0
      (show 0≤2*A/d+B/r by positivity) zero_le_one (show 0≤2*A*B/(d*r) by positivity)
      hI1 hI2 hMass1 hMass2 hsource
    have hcenterU:=hcenter u z s hs hu (M*r^(3/5:ℝ)) (by positivity) (fun x hx=>by
      rw [he (ball_subset_closedBall (hsub hx)),he hz]
      exact hosc x (ball_subset_ball hRbig.le (hsub hx)) z (ball_subset_ball hRbig.le hzI))
    have H:=mul_le_mul_of_nonneg_left (hcenterU.trans
      (mul_le_mul_of_nonneg_left (add_le_add (le_refl _) hLs) hC₀)) hd.le
    change d*‖fderiv ℝ u z‖≤d*(C₀*(M*r^(3/5:ℝ)/s+
      ((2*A/d+B/r)*(K*s^(3/5:ℝ))+1*K+(2*A*B/(d*r))*(S*s)))) at H
    have hE:d*(C₀*(M*r^(3/5:ℝ)/s+
      ((2*A/d+B/r)*(K*s^(3/5:ℝ))+1*K+(2*A*B/(d*r))*(S*s))))=
        C₀*(M*r^(3/5:ℝ)/θ+2*A*K*s^(3/5:ℝ)+(d*B/r)*K*s^(3/5:ℝ)+K*d+2*A*B*S*(s/r)):=by
      dsimp only [s]
      field_simp [hd.ne',hθ0.ne',hr.ne']
      ring
    rw [show d*‖fderiv ℝ u z‖=A from rfl,hE] at H
    have hsθpow:s^(3/5:ℝ)≤θ^(3/5:ℝ):=Real.rpow_le_rpow hs.le hsθ (by norm_num)
    have hsrpow:s^(3/5:ℝ)≤r^(3/5:ℝ):=Real.rpow_le_rpow hs.le hsr (by norm_num)
    have hrrpow:r≤r^(3/5:ℝ):=by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hr hr1 (by norm_num:(3/5:ℝ)≤1)
    have h1:2*A*K*s^(3/5:ℝ)≤(2*K*θ^(3/5:ℝ))*A:=by
      calc
        _≤(2*A*K)*θ^(3/5:ℝ):=mul_le_mul_of_nonneg_left hsθpow (by positivity)
        _=_:=by ring
    have h2: (d*B/r)*K*s^(3/5:ℝ)≤B*K*r^(3/5:ℝ):=by
      have E:d*B/r≤B:=(div_le_iff₀ hr).mpr (by
        rw [mul_comm B r]
        exact mul_le_mul_of_nonneg_right hdr hB)
      calc
        _≤B*K*s^(3/5:ℝ):=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right E hK) (by positivity)
        _≤B*K*r^(3/5:ℝ):=mul_le_mul_of_nonneg_left hsrpow (by positivity)
    have h3:K*d≤K*r^(3/5:ℝ):=mul_le_mul_of_nonneg_left (hdr.trans hrrpow) hK
    have h4:2*A*B*S*(s/r)≤(2*B*S*θ)*A:=by
      have E:s/r≤θ:=by
        apply (div_le_iff₀ hr).mpr
        exact mul_le_mul_of_nonneg_left hdr hθ0.le
      calc
        _≤2*A*B*S*θ:=mul_le_mul_of_nonneg_left E (by positivity)
        _=_:=by ring
    have H':A≤C₀*((M/θ+B*K+K)*r^(3/5:ℝ)+(2*K*θ^(3/5:ℝ)+2*B*S*θ)*A):=by
      refine H.trans (mul_le_mul_of_nonneg_left ?_ hC₀)
      calc
        _≤M*r^(3/5:ℝ)/θ+(2*K*θ^(3/5:ℝ))*A+B*K*r^(3/5:ℝ)+K*r^(3/5:ℝ)+(2*B*S*θ)*A:=by
          linarith only [h1,h2,h3,h4]
        _=_:=by ring
    have hterm:C₀*(2*K*θ^(3/5:ℝ)+2*B*S*θ)*A≤A/2:=by
      nlinarith [mul_le_mul_of_nonneg_right hsmall hA]
    dsimp[J]
    rw [mul_add,←mul_assoc] at H'
    nlinarith only [H',hterm]
  have hcenterBound:R*‖fderiv ℝ u c‖≤A:=by
    simpa only [W,dist_self,sub_zero] using hAmax c (mem_closedBall_self hR.le)
  have hcenterEq:=huD c (mem_ball_self hR)
  rw [hcenterEq] at hcenterBound
  have H:r*‖fderiv ℝ f₁ c‖≤8*J*r^(3/5:ℝ):=by
    dsimp[R] at hcenterBound
    nlinarith only [hcenterBound,hAfinal]
  calc
    ‖fderiv ℝ f₁ c‖≤(8*J*r^(3/5:ℝ))/r:=
      (le_div_iff₀ hr).mpr (by simpa [mul_comm] using H)
    _=8*J*(r^(3/5:ℝ)/r):=by ring
    _=_:=by rw [←Real.rpow_sub_one hr.ne',show (3/5:ℝ)-1= -(2/5) by norm_num]

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
end
