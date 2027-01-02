/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeAxialFlatKernelMasses
public import TruthMines.Results.KerrDeSitterUniqueness.NativeEuclideanAxialWeightedMax
import Mathlib.Tactic

/-! # Axial value estimate from unweighted flat moments

The Green and small drift masses in the weighted maximum estimate are
actual consequences of the projected flat moments. Pointwise drift and
almost-everywhere radial source comparisons remain explicit, so the
null radial axis does not acquire an artificial quotient value.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory
open scoped ENNReal ContDiff Topology Laplacian
open TruthMines.Core.Analysis.EllipticRegularity.Frequency

namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

theorem flatLift_axial_value_bound {p:ℕ}(hp:0<p){i:Fin 2}
    {C W M N a b β L Rmax:ℝ}(hC:0≤C)(hW:0≤W)(hM:0≤M)(hN:0≤N)
    (ha:0<a)(hb:0≤b)(hβ:0≤β)(hL:0≤L)(hRmax:0<Rmax)
    {projection:Euclidean (p+2)→Euclidean 2}(hproj:Measurable projection)
    (hcoord:∀x,0≤projection x i)
    (hker:HasFlatLiftKernelBounds projection p C)
    (hwei:HasFlatLiftWeightedNewtonBound projection p i W):
    ∃R>0,R≤Rmax∧∃K≥0,∀(V F:Euclidean 2→ℝ),Measurable V→Measurable F→
      (∀z,0≤V z)→(∀z,0≤F z)→
      flatPotentialMomentThreeHalves V≤ENNReal.ofReal M→
      flatPotentialMomentFive F≤ENNReal.ofReal N→
      ∀(c:Euclidean (p+2))(q v vp g:Euclidean (p+2)→ℝ)
        (U:Euclidean (p+2)→Euclidean (p+2)),
      ContDiff ℝ ∞ q→ContDiff ℝ ∞ v→ContDiff ℝ ∞ vp→ContDiff ℝ ∞ U→Continuous g→
      (∀x∈closedBall c R,a≤q x∧q x≤b)→
      (∀x∈closedBall c R,v x≤vp x∧vp x≤v x+β)→
      (∀x∈ball c R,coordDiv (fun y=>vp y • U y) x-g x≤Δ (fun y=>q y*vp y) x)→
      (∀x∈ball c R,coordDiv (fun y=> (-v y) • U y) x-g x≤Δ (fun y=> -(q y*v y)) x)→
      (∀x∈ball c R,‖U x‖≤b*F (projection x))→
      (∀x∈ball c R,0≤g x)→
      (∀ᵐ x : Euclidean (p+2),x∈ball c R→
        g x≤b*V (projection x)+2*b*(projection x i)⁻¹*F (projection x))→
      (∫ x in ball c R,|v x|)≤L→
      ∀x∈closedBall c (R/2),|v x|≤K:=by
  let η:=axialMaxSmallness p a
  have hS:0<euclideanSurfaceMass (p+2):=euclideanSurfaceMass_pos (by omega)
  have hη:0<η:=by dsimp[η,axialMaxSmallness];positivity
  let ε:=η/(b+1)
  have hε:0<ε:=by dsimp[ε];positivity
  have hεη:b*ε≤η:=by
    dsimp[ε]
    rw [←mul_div_assoc]
    apply (div_le_iff₀ (show 0<b+1 by linarith)).2
    nlinarith
  have hpR:0<(p:ℝ):=by exact_mod_cast hp
  let Gbound:ℝ:=(b/p+2*b/p)*ε
  have hGbound:0≤Gbound:=by dsimp[Gbound];positivity
  obtain ⟨ρ,hρ,Hmass⟩:=flatLift_threeHalves_five_source_mass_smallness
    hC hW hM hN hε hproj hcoord hker hwei
  let R:=min ρ Rmax
  have hR:0<R:=by dsimp[R];positivity
  have hRρ:R≤ρ:=min_le_left _ _
  obtain ⟨K,hK,Hmax⟩:=euclidean_axial_weighted_max hp ha hb hβ hGbound hL hR
  refine ⟨R,hR,min_le_right _ _,K,hK,?_⟩
  intro V F hVm hFm hV0 hF0 hV hF c q v vp g U hq hv hvp hU hg hqB hcor hup hlo hUbound hg0 hgb hL1
  apply Hmax c q v vp g U hq hv hvp hU hg hqB hcor hup hlo _ _ hL1
  · intro z hz s hs hsD
    have hsR:s≤R:=by linarith [dist_nonneg (x:=z) (y:=c)]
    have hsub:ball z s⊆ball c R:=by
      intro x hx
      exact mem_ball.mpr (by linarith [dist_triangle x z c,mem_ball.mp hx,mem_ball.mp hz])
    obtain ⟨⟨h0i,h0b⟩,_,⟨h2i,h2b⟩⟩:=Hmass V F hVm hFm hV0 hF0 hV hF z s hs (hsR.trans hRρ)
    have hgi:=continuous_mul_euclideanBallGreen_integrable_translate hp hs hg z
    have H0:(∫ x in ball z s,g x*euclideanBallGreen p s (x-z))≤
      ∫ x in ball z s,(b/p)*((‖z-x‖^p)⁻¹*V (projection x))+
        (2*b/p)*((‖z-x‖^p)⁻¹*(projection x i)⁻¹*F (projection x)):=by
      apply integral_mono_ae hgi ((h0i.const_mul _).add (h2i.const_mul _))
      filter_upwards [ae_restrict_mem measurableSet_ball,ae_restrict_of_ae hgb] with x hx hgbx
      have hxC:=hsub hx
      have hG0:=euclideanBallGreen_nonneg hp hs (x:=x-z) (by simpa [mem_ball,dist_eq_norm] using hx)
      have hG1:=euclideanBallGreen_le_inv hp hs (x-z)
      rw [norm_sub_rev] at hG1
      calc
        _≤g x*((‖z-x‖^p)⁻¹/(p:ℝ)):=mul_le_mul_of_nonneg_left hG1 (hg0 x hxC)
        _≤(b*V (projection x)+2*b*(projection x i)⁻¹*F (projection x))*
          ((‖z-x‖^p)⁻¹/(p:ℝ)):=mul_le_mul_of_nonneg_right (hgbx hxC)
            (div_nonneg (inv_nonneg.mpr (pow_nonneg (norm_nonneg _) _)) hpR.le)
        _=(b/(p:ℝ))*((‖z-x‖^p)⁻¹*V (projection x))+
          (2*b/(p:ℝ))*((‖z-x‖^p)⁻¹*(projection x i)⁻¹*F (projection x)):=by ring
    rw [integral_add (h0i.const_mul _) (h2i.const_mul _),integral_const_mul,integral_const_mul] at H0
    refine H0.trans ?_
    have H1:=mul_le_mul_of_nonneg_left h0b (div_nonneg hb hpR.le)
    have H2:=mul_le_mul_of_nonneg_left h2b (show 0≤2*b/(p:ℝ) by positivity)
    refine (add_le_add H1 H2).trans_eq ?_
    dsimp[Gbound];ring
  · intro z hz s hs hsD
    have hsR:s≤R:=by linarith [dist_nonneg (x:=z) (y:=c)]
    have hsub:ball z s⊆ball c R:=by
      intro x hx
      exact mem_ball.mpr (by linarith [dist_triangle x z c,mem_ball.mp hx,mem_ball.mp hz])
    obtain ⟨_,⟨h1i,h1b⟩,_⟩:=Hmass V F hVm hFm hV0 hF0 hV hF z s hs (hsR.trans hRρ)
    have hUi:=greenInvGradient_integrable hs hU.continuous.norm z
    have H0:(∫ x in ball z s,(‖x-z‖^(p+1))⁻¹*‖U x‖)≤
        b*∫ x in ball z s,(‖z-x‖^(p+1))⁻¹*F (projection x):=by
      rw [←integral_const_mul]
      apply setIntegral_mono_on hUi (h1i.const_mul _) measurableSet_ball
      intro x hx
      rw [norm_sub_rev]
      calc
        _≤(‖z-x‖^(p+1))⁻¹*(b*F (projection x)):=
          mul_le_mul_of_nonneg_left (hUbound x (hsub hx)) (inv_nonneg.mpr (pow_nonneg (norm_nonneg _) _))
        _=_:=by ring
    exact (H0.trans (mul_le_mul_of_nonneg_left h1b hb)).trans hεη

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
