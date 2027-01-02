/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeEuclideanLocalDriftGradient
public import TruthMines.Results.KerrDeSitterUniqueness.NativeQuantitativeWeakPoissonHolder
import all TruthMines.Results.KerrDeSitterUniqueness.NativeQuantitativeWeakPoissonHolder
import all TruthMines.Results.KerrDeSitterUniqueness.NativeEuclideanLocalWeakSchauder
import Mathlib.Tactic

/-! After the genuine local linear drift absorption, the actual
Laplacian has a uniform ordinary p-moment on a smaller ball.
Quantitative weak Poisson regularity then gives the sharp
C^{1,1-n/p} estimate on the actual smooth field; identification
with the weak representative is by continuity and full support. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff NNReal ENNReal Laplacian
open TruthMines.Core.Analysis.EllipticRegularity

namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

variable {n:ℕ}

private theorem nonnegative_sum_rpow_bound {x y p:ℝ}(hx:0≤x)(hy:0≤y)(hp:0≤p):
    (x+y)^p≤(2:ℝ)^p*(x^p+y^p):=by
  have h: x+y≤2*max x y:=by linarith [le_max_left x y,le_max_right x y]
  calc
    _≤(2*max x y)^p:=Real.rpow_le_rpow (add_nonneg hx hy) h hp
    _=(2:ℝ)^p*(max x y)^p:=Real.mul_rpow (by norm_num) (hx.trans (le_max_left _ _))
    _≤_:=mul_le_mul_of_nonneg_left (by
      by_cases hxy:x≤y
      · rw [max_eq_right hxy];exact le_add_of_nonneg_left (Real.rpow_nonneg hx _)
      · rw [max_eq_left (le_of_not_ge hxy)];exact le_add_of_nonneg_right (Real.rpow_nonneg hy _))
      (Real.rpow_nonneg (by norm_num) _)

private theorem nonnegative_self_le_one_add_rpow {x p:ℝ}(hx:0≤x)(hp:1≤p):
    x≤1+x^p:=by
  by_cases h:x≤1
  · exact h.trans (le_add_of_nonneg_right (Real.rpow_nonneg hx _))
  · exact (Real.self_le_rpow_of_one_le (le_of_not_ge h) hp).trans (le_add_of_nonneg_left zero_le_one)

/-- Uniform actual local C1 and Hölder gradient estimate for the
bounded linear drift inequality and ordinary Lp source, p>n.
The original smooth function and its genuine Fréchet derivative,
not just a representative, satisfy all estimates on CB_R/32. -/
theorem euclidean_linearDrift_C1_holder_bound (hn:3≤n){p q R M B P:ℝ}
    (hp:(n:ℝ)<p)(hpq:p.HolderConjugate q)(hR:0<R)(hM:0≤M)(hB:0≤B)(hP:0≤P):
    ∃C:ℝ≥0,∀(c:Euclidean n)(u f:Euclidean n→ℝ),
      ContDiff ℝ ∞ u→(∀z∈closedBall c R,|u z|≤M)→
      MemLp f (ENNReal.ofReal p) (volume.restrict (ball c R))→
      (∫y in ball c R,|f y|^p)≤P→
      (∀z∈ball c R,|Δ u z|≤B*‖fderiv ℝ u z‖+|f z|)→
      (∀z∈closedBall c (R/32),|u z|≤(C:ℝ)∧‖fderiv ℝ u z‖≤(C:ℝ))∧
      HolderOnWith C (Real.toNNReal (1-(n:ℝ)/p)) (fderiv ℝ u) (closedBall c (R/32)):=by
  obtain ⟨N,hN,HN⟩:=euclidean_linearDrift_gradient_bound hn hp hpq hR hM hB hP
  let r:=R/16
  have hr:0<r:=by dsimp[r];positivity
  have hRr:8*r=R/2:=by dsimp[r];ring
  let V:=volume.real (ball (0:Euclidean n) (8*r))
  have hV:0≤V:=measureReal_nonneg
  let L:ℝ:=(2:ℝ)^p*((B*N)^p*V+P)
  have hL:0≤L:=by dsimp[L];positivity
  have hpp:0<p:=hpq.pos
  have hpone:1≤p:=by
    have H:(3:ℝ)≤n:=by exact_mod_cast hn
    linarith
  obtain ⟨C,HC⟩:=weak_poisson_local_C1_holder_uniform hn hp hpq hr
    (show 0≤M*V by positivity) (show 0≤L^(1/p) by positivity) (show 0≤V+L by positivity)
  refine ⟨C,?_⟩
  intro c u f hu hU hf hF hEq
  let S:=ball c (8*r)
  have hsub:S⊆ball c R:=ball_subset_ball (by rw [hRr];linarith)
  have hsubC:S⊆closedBall c (R/2):=by rw [show S=ball c (8*r) from rfl,hRr];exact ball_subset_closedBall
  have hVeq:volume.real S=V:=euclidean_ball_volume_center c _
  have hgrad:=HN c u f hu hU hf hF hEq
  have hpow(z:Euclidean n)(hz:z∈S):
      |Δ u z|^p≤(2:ℝ)^p*((B*N)^p+|f z|^p):=by
    calc
      _≤(B*‖fderiv ℝ u z‖+|f z|)^p:=
        Real.rpow_le_rpow (abs_nonneg _) (hEq z (hsub hz)) hpp.le
      _≤(B*N+|f z|)^p:=
        Real.rpow_le_rpow (by positivity)
          (add_le_add (mul_le_mul_of_nonneg_left (hgrad z (hsubC hz)) hB) le_rfl) hpp.le
      _≤_:=nonnegative_sum_rpow_bound (mul_nonneg hB hN) (abs_nonneg _) hpp.le
  have hFp:IntegrableOn (fun z=>|f z|^p) (ball c R):=by
    have H:=(integrable_norm_rpow_iff hf.aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr hpp).ne' ENNReal.ofReal_ne_top).mpr hf
    change Integrable (fun z=>|f z|^p) (volume.restrict (ball c R))
    simpa only [ENNReal.toReal_ofReal hpp.le,Real.norm_eq_abs] using H
  have hFpS:IntegrableOn (fun z=>|f z|^p) S:=hFp.mono_set hsub
  have hFpM:(∫z in S,|f z|^p)≤P:=
    (setIntegral_mono_set hFp (Eventually.of_forall fun z=>Real.rpow_nonneg (abs_nonneg _) _)
      hsub.eventuallySubset).trans hF
  have hLap:Continuous (Δ u):=(euclidean_laplacian_smooth hu).continuous
  have hLpI:IntegrableOn (fun z=>|Δ u z|^p) S:=
    ((hLap.abs.rpow_const (fun _=>Or.inr hpp.le)).continuousOn.integrableOn_compact
      (isCompact_closedBall c (8*r))).mono_set ball_subset_closedBall
  have hLpM:(∫z in S,|Δ u z|^p)≤L:=by
    have hconst:IntegrableOn (fun _:Euclidean n=>(B*N)^p) S:=
      integrableOn_const (measure_ball_lt_top.ne)
    have H:=setIntegral_mono_on hLpI ((hconst.add hFpS).const_mul ((2:ℝ)^p)) measurableSet_ball hpow
    change (∫z in S,|Δ u z|^p)≤∫z in S,(2:ℝ)^p*((B*N)^p+|f z|^p) at H
    rw [integral_const_mul,integral_add hconst hFpS,setIntegral_const,smul_eq_mul,hVeq] at H
    refine H.trans ?_
    dsimp[L]
    exact mul_le_mul_of_nonneg_left (by rw [mul_comm V];exact add_le_add le_rfl hFpM)
      (Real.rpow_nonneg (by norm_num) _)
  have hLpMem:MemLp (Δ u) (ENNReal.ofReal p) (volume.restrict S):=by
    apply (integrable_norm_rpow_iff hLap.aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr hpp).ne' ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal hpp.le]
    exact hLpI
  have hLpL1:IntegrableOn (Δ u) S:=
    (hLap.continuousOn.integrableOn_compact (isCompact_closedBall c (8*r))).mono_set ball_subset_closedBall
  have hLpA:(∫z in S,|Δ u z|)≤V+L:=by
    have hc:IntegrableOn (fun _:Euclidean n=>(1:ℝ)) S:=integrableOn_const measure_ball_lt_top.ne
    have H:=setIntegral_mono_on hLpL1.abs (hc.add hLpI) measurableSet_ball
      (fun z _=>nonnegative_self_le_one_add_rpow (abs_nonneg _) hpone)
    change (∫z in S,|Δ u z|)≤∫z in S,1+|Δ u z|^p at H
    rw [integral_add hc hLpI,setIntegral_const,smul_eq_mul,hVeq,mul_one] at H
    exact H.trans (add_le_add le_rfl hLpM)
  have huI:IntegrableOn u S:=
    (hu.continuous.continuousOn.integrableOn_compact (isCompact_closedBall c (8*r))).mono_set ball_subset_closedBall
  have huM:(∫z in S,|u z|)≤M*V:=by
    have H:=setIntegral_mono_on huI.abs (integrableOn_const (measure_ball_lt_top.ne)) measurableSet_ball
      (fun z hz=>hU z (ball_subset_closedBall (hsub hz)))
    rw [setIntegral_const,smul_eq_mul,hVeq,mul_comm] at H
    exact H
  obtain ⟨v,hv,hAE,hvM,hvH⟩:=HC c u (Δ u) huI hLpL1 hLpMem huM
    (Real.rpow_le_rpow (setIntegral_nonneg measurableSet_ball
      (fun z _=>Real.rpow_nonneg (abs_nonneg _) _)) hLpM (by positivity)) hLpA
    (fun φ hφ=>euclideanWeakSchauder_integral_green_second (hu.of_le (by simp))
      (hφ.1.of_le (by simp)) hφ.2.1)
  have he:EqOn u v (ball c r):=Measure.eqOn_open_of_ae_eq hAE isOpen_ball
    hu.continuous.continuousOn hv.continuous.continuousOn
  have hrsmall:R/32<r:=by dsimp[r];linarith
  have hDe(z:Euclidean n)(hz:z∈closedBall c (R/32)):fderiv ℝ u z=fderiv ℝ v z:=by
    have E:u=ᶠ[𝓝 z]v:=by
      filter_upwards [isOpen_ball.mem_nhds (closedBall_subset_ball hrsmall hz)] with y hy
      exact he hy
    exact E.fderiv_eq
  have hsub₁:closedBall c (R/32)⊆closedBall c r:=closedBall_subset_closedBall hrsmall.le
  refine ⟨?_,?_⟩
  · intro z hz
    rw [he (closedBall_subset_ball hrsmall hz),hDe z hz,←Real.norm_eq_abs]
    exact hvM z (hsub₁ hz)
  · intro x hx y hy
    rw [hDe x hx,hDe y hy]
    exact hvH x (hsub₁ hx) y (hsub₁ hy)

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
end
