/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeEuclideanGreenGradientScale
public import TruthMines.Results.KerrDeSitterUniqueness.NativeSingularKernelHolder
import all TruthMines.Results.KerrDeSitterUniqueness.NativeSingularKernelHolder
import Mathlib.Tactic

/-! A quantitative local gradient estimate with a bounded linear
drift and a genuine ordinary Lp source, p>n. The proof uses the
actual center gradient estimate, unweighted Euclidean radial
kernel moments, and the distance-weighted maximum. This is the
linear absorption step in the unit-window regularity argument. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Function
open scoped Topology ContDiff ENNReal NNReal Laplacian
open TruthMines.Core.Analysis.EllipticRegularity

namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

variable {n:ℕ}

private theorem gradientKernel_indicator_eq {b r:ℝ}(hb:b≠0)(c:Euclidean n):
    (ball c r).indicator (fun y=>‖y-c‖^b)=fun y=>radialPower (Ioo 0 r) b (c-y):=by
  funext y
  unfold radialPower
  rw [norm_sub_rev c y]
  by_cases h:y∈ball c r
  · rw [indicator_of_mem h]
    by_cases hz:y=c
    · subst y
      simp [Real.zero_rpow hb]
    · rw [indicator_of_mem]
      exact ⟨norm_pos_iff.mpr (sub_ne_zero.mpr hz),by simpa [mem_ball,dist_eq_norm] using h⟩
  · rw [indicator_of_notMem h,indicator_of_notMem]
    intro H
    exact h (by simpa [mem_ball,dist_eq_norm] using H.2)

private theorem gradientKernel_eq_on {b r R:ℝ}(hb:b≠0)(hrR:r≤R)(c y:Euclidean n)
    (hy:y∈ball c r):
    radialPower (Ioo 0 R) b (c-y)=‖y-c‖^b:=by
  have H:=congrFun (gradientKernel_indicator_eq (n:=n) (r:=R) hb c) y
  rw [indicator_of_mem (ball_subset_ball hrR hy)] at H
  exact H.symm

/-- The true center-gradient kernel has ordinary integral exactly
surface mass times the radius. -/
theorem euclidean_gradientKernel_integral (hn:3≤n){r:ℝ}(hr:0<r)(c:Euclidean n):
    IntegrableOn (fun y=>‖y-c‖^((1:ℝ)-n)) (ball c r) ∧
    (∫ y in ball c r,‖y-c‖^((1:ℝ)-n))=euclideanSurfaceMass n*r:=by
  let b:ℝ:=1-n
  have hb:b≠0:=by
    have H:(3:ℝ)≤n:=by exact_mod_cast hn
    dsimp [b]
    linarith
  have hnb:0<(n:ℝ)+b:=by dsimp [b];linarith
  obtain ⟨hI,hE⟩:=radialPower_inner (n:=n) (by omega:0<n) hr hnb
  have hmp:MeasurePreserving (fun y:Euclidean n=>c-y) volume volume:=
    (volume:Measure (Euclidean n)).measurePreserving_sub_left c
  have hI':Integrable (fun y=>radialPower (Ioo 0 r) b (c-y)):=
    hmp.integrable_comp_of_integrable hI
  have he:=gradientKernel_indicator_eq (r:=r) hb c
  refine ⟨(integrable_indicator_iff measurableSet_ball).mp (he.symm ▸ hI'),?_⟩
  rw [←integral_indicator measurableSet_ball,he,
    hmp.integral_comp (Homeomorph.subLeft c).measurableEmbedding]
  rw [hE,show (n:ℝ)+b=1 by dsimp [b];ring,Real.rpow_one,div_one]

/-- Uniform pairing of the actual gradient kernel on a real smaller
ball with an ordinary Lp field on a larger containing ball. -/
theorem euclidean_gradientKernel_pair_bound (hn:3≤n){p q R P:ℝ}
    (hp:(n:ℝ)<p)(hpq:p.HolderConjugate q)(hR:0<R)(hP:0≤P):
    ∃K≥0,∀ (f:Euclidean n→ℝ) (c x:Euclidean n) (r:ℝ), 0<r → r≤R →
      ball x r⊆ball c R→MemLp f (ENNReal.ofReal p) (volume.restrict (ball c R))→
      (∫ y in ball c R,|f y|^p)≤P→
      IntegrableOn (fun y=>‖y-x‖^((1:ℝ)-n)*|f y|) (ball x r)∧
      (∫ y in ball x r,‖y-x‖^((1:ℝ)-n)*|f y|)≤K:=by
  let b:ℝ:=1-n
  have hb:b≠0:=by
    have H:(3:ℝ)≤n:=by exact_mod_cast hn
    dsimp [b]
    linarith
  have hn':0<n:=by omega
  have hq:=hpq.symm.pos
  have hp0:=hpq.pos
  have hExp:0<(n:ℝ)+b*q:=(newton_exponents hn' hp hpq).2.2.1
  obtain ⟨hI,hE⟩:=radialPower_inner (n:=n) hn' hR hExp
  let K:=P^(1/p)*(euclideanSurfaceMass n*(R^((n:ℝ)+b*q)/((n:ℝ)+b*q)))^(1/q)
  have hK:0≤K:=by dsimp [K];positivity [euclideanSurfaceMass_pos hn']
  refine ⟨K,hK,?_⟩
  intro f c x r hr hrR hsub hf hMoment
  let W:=fun y=>radialPower (Ioo 0 R) b (x-y)
  let μ:=volume.restrict (ball x r)
  obtain ⟨hW,HW⟩:=radialPower_translated_Lq measurableSet_Ioo hq hI x
  have hWs:MemLp W (ENNReal.ofReal q) μ:=hW.mono_measure Measure.restrict_le_self
  have hfs:MemLp f (ENNReal.ofReal p) μ:=hf.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hWi:∀ᵐ y ∂μ,W y=‖y-x‖^b:=by
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    exact gradientKernel_eq_on hb hrR x y hy
  have hW0:∀y,0≤W y:=fun y=>radialPower_nonneg _ _ _
  let :ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal q):=hpq.ennrealOfReal
  have hPair:Integrable (fun y=>|f y| *W y) μ:=by
    have H:=hfs.norm.integrable_mul hWs
    change Integrable (fun y=>‖f y‖*W y) μ at H
    simpa only [Real.norm_eq_abs] using H
  have hPair':IntegrableOn (fun y=>‖y-x‖^b*|f y|) (ball x r):=by
    refine hPair.congr ?_
    filter_upwards [hWi] with y hy
    rw [hy,mul_comm]
  have hFp:IntegrableOn (fun y=>|f y|^p) (ball c R):=by
    have H:=(integrable_norm_rpow_iff hf.aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top).mpr hf
    change Integrable (fun y=>|f y|^p) (volume.restrict (ball c R))
    simpa only [ENNReal.toReal_ofReal hp0.le,Real.norm_eq_abs] using H
  have hFmoment:(∫ y in ball x r,|f y|^p)≤P:=
    (setIntegral_mono_set hFp (Eventually.of_forall fun y=>Real.rpow_nonneg (abs_nonneg _) _)
      hsub.eventuallySubset).trans hMoment
  have hWpow:Integrable (fun y=>‖W y‖^q):=by
    have H:=(integrable_norm_rpow_iff hW.aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top).mpr hW
    simpa only [ENNReal.toReal_ofReal hq.le] using H
  have hWmoment:(∫y in ball x r,‖W y‖^q)≤
      euclideanSurfaceMass n*(R^((n:ℝ)+b*q)/((n:ℝ)+b*q)):=by
    exact (setIntegral_le_integral hWpow
      (Eventually.of_forall fun y=>Real.rpow_nonneg (norm_nonneg _) _)).trans_eq (HW.trans hE)
  have H:=integral_mul_norm_le_Lp_mul_Lq hpq hfs hWs
  have HE:(∫ y,‖f y‖*‖W y‖ ∂μ)=(∫y in ball x r,‖y-x‖^b*|f y|):=by
    apply integral_congr_ae
    filter_upwards [hWi] with y hy
    rw [Real.norm_eq_abs,Real.norm_of_nonneg (hW0 y),hy,mul_comm]
  refine ⟨hPair',?_⟩
  rw [HE] at H
  apply H.trans
  dsimp [K]
  have hFnonneg:0≤∫y in ball x r,|f y|^p:=
    setIntegral_nonneg measurableSet_ball (fun y _=>Real.rpow_nonneg (abs_nonneg _) _)
  have hWnonneg:0≤∫y in ball x r,|W y|^q:=
    setIntegral_nonneg measurableSet_ball (fun y _=>Real.rpow_nonneg (abs_nonneg _) _)
  have hWmoment':(∫y in ball x r,|W y|^q)≤
      euclideanSurfaceMass n*(R^((n:ℝ)+b*q)/((n:ℝ)+b*q)):=by
    simpa only [Real.norm_eq_abs] using hWmoment
  exact mul_le_mul (Real.rpow_le_rpow hFnonneg hFmoment (by positivity))
    (Real.rpow_le_rpow hWnonneg hWmoment' (by positivity))
    (Real.rpow_nonneg hWnonneg _) (Real.rpow_nonneg hP _)

/-- A uniform interior gradient bound for a real smooth function
whose Laplacian has a bounded linear drift and an ordinary Lp
source. The stated absolute source inequality is all that is
needed from a drift equation. No bound on the gradient is assumed. -/
theorem euclidean_linearDrift_gradient_bound (hn:3≤n){p q R M B P:ℝ}
    (hp:(n:ℝ)<p)(hpq:p.HolderConjugate q)(hR:0<R)(hM:0≤M)(hB:0≤B)(hP:0≤P):
    ∃N≥0,∀(c:Euclidean n)(u f:Euclidean n→ℝ),
      ContDiff ℝ ∞ u→(∀z∈closedBall c R,|u z|≤M)→
      MemLp f (ENNReal.ofReal p) (volume.restrict (ball c R))→
      (∫ y in ball c R,|f y|^p)≤P→
      (∀z∈ball c R,|Δ u z|≤B*‖fderiv ℝ u z‖+|f z|)→
      ∀z∈closedBall c (R/2),‖fderiv ℝ u z‖≤N:=by
  obtain ⟨G,hG,HG⟩:=euclidean_local_center_gradient_estimate hn
  obtain ⟨K,hK,HK⟩:=euclidean_gradientKernel_pair_bound hn hp hpq hR hP
  let σ:=euclideanSurfaceMass n
  have hσ:0<σ:=euclideanSurfaceMass_pos (by omega)
  let θ:ℝ:=min (1/4) (1/(4*(G+1)*(B+1)*(σ+1)*(R+1)))
  have hθ:0<θ:=lt_min (by norm_num) (by positivity)
  have hθ₄:θ≤1/4:=min_le_left _ _
  have hθsmall:2*G*B*σ*θ*R≤1/2:=by
    have h:=min_le_right (1/4:ℝ) (1/(4*(G+1)*(B+1)*(σ+1)*(R+1)))
    change θ≤_ at h
    have hD:0<4*(G+1)*(B+1)*(σ+1)*(R+1):=by positivity
    have H:θ*(4*(G+1)*(B+1)*(σ+1)*(R+1))≤1:=(le_div_iff₀ hD).1 h
    have hprod:G*B*σ*R≤(G+1)*(B+1)*(σ+1)*(R+1):=by gcongr <;> linarith
    nlinarith [mul_le_mul_of_nonneg_left hprod hθ.le]
  let L:=G*(2*M/θ+R*K)
  have hL:0≤L:=by dsimp[L];positivity
  refine ⟨4*L/R,by positivity,?_⟩
  intro c u f hu hValue hf hMom hSource
  let W:=fun z:Euclidean n=>(R-dist z c)*‖fderiv ℝ u z‖
  have hW:Continuous W:=(continuous_const.sub (continuous_id.dist continuous_const)).mul
    (hu.continuous_fderiv (by simp)).norm
  obtain ⟨x,hx,hmx⟩:=(isCompact_closedBall c R).exists_isMaxOn
    ⟨c,mem_closedBall_self hR.le⟩ hW.continuousOn
  let A:=W x
  have hA:0≤A:=mul_nonneg (sub_nonneg.mpr (mem_closedBall.mp hx)) (norm_nonneg _)
  have hAmax:∀z∈closedBall c R,W z≤A:=fun z hz=>hmx hz
  have hAbound:A≤2*L:=by
    by_cases hzero:A=0
    · rw [hzero];positivity
    have hAp:0<A:=lt_of_le_of_ne hA (Ne.symm hzero)
    let d:=R-dist x c
    have hd:0<d:=by
      have h:=mul_pos_iff.mp hAp
      rcases h with h|h
      · exact h.1
      · exact False.elim ((not_lt_of_ge (norm_nonneg (fderiv ℝ u x))) h.2)
    have hdR:d≤R:=sub_le_self _ dist_nonneg
    let s:=θ*d
    have hs:0<s:=mul_pos hθ hd
    have hsD:s≤d/2:=by
      change θ*d≤d/2
      nlinarith
    have hsR:s≤R:=by linarith
    have hsub:ball x s⊆ball c R:=by
      intro y hy
      have H:=dist_triangle y x c
      have hs':dist y x<s:=mem_ball.mp hy
      exact mem_ball.mpr (by dsimp[d] at hsD;linarith)
    have hfbd:∀y∈ball x s,‖fderiv ℝ u y‖≤2*A/d:=by
      intro y hy
      have hyc:=hsub hy
      have H: d/2≤R-dist y c:=by
        have h:=dist_triangle y x c
        have h':dist y x<s:=mem_ball.mp hy
        dsimp[d] at hsD ⊢
        linarith
      have HH:=hAmax y (ball_subset_closedBall hyc)
      apply (le_div_iff₀ hd).mpr
      have H' :=mul_le_mul_of_nonneg_right H (norm_nonneg (fderiv ℝ u y))
      dsimp[W] at HH
      nlinarith
    obtain ⟨hKi,hKe⟩:=euclidean_gradientKernel_integral hn hs x
    obtain ⟨hFi,hFe⟩:=HK f c x s hs hsR hsub hf hMom
    let k:=fun y:Euclidean n=>‖y-x‖^((1:ℝ)-n)
    have hk(y:Euclidean n):0≤k y:=Real.rpow_nonneg (norm_nonneg _) _
    have hInt:IntegrableOn (fun y=>k y*|Δ u y|) (ball x s):=by
      refine ((hKi.const_mul (B*(2*A/d))).add hFi).mono' ?_ ?_
      · exact ((continuous_norm.comp (continuous_id.sub continuous_const)).measurable.pow_const _).aestronglyMeasurable.mul
          (euclidean_laplacian_smooth hu).continuous.abs.aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
        rw [Real.norm_of_nonneg (mul_nonneg (hk y) (abs_nonneg _))]
        calc
          _≤k y*(B*‖fderiv ℝ u y‖+|f y|):=mul_le_mul_of_nonneg_left (hSource y (hsub hy)) (hk y)
          _≤k y*(B*(2*A/d)+|f y|):=mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul_of_nonneg_left (hfbd y hy) hB) le_rfl) (hk y)
          _=B*(2*A/d)*k y+k y*|f y|:=by ring
    have hMass:(∫y in ball x s,k y*|Δ u y|)≤B*(2*A/d)*(σ*s)+K:=by
      have H:=setIntegral_mono_on hInt ((hKi.const_mul (B*(2*A/d))).add hFi) measurableSet_ball
        (fun y hy=>by
          calc
            _≤k y*(B*‖fderiv ℝ u y‖+|f y|):=mul_le_mul_of_nonneg_left (hSource y (hsub hy)) (hk y)
            _≤k y*(B*(2*A/d)+|f y|):=mul_le_mul_of_nonneg_left
              (add_le_add (mul_le_mul_of_nonneg_left (hfbd y hy) hB) le_rfl) (hk y)
            _=B*(2*A/d)*k y+k y*|f y|:=by ring)
      change (∫y in ball x s,k y*|Δ u y|)≤
        ∫y in ball x s,B*(2*A/d)*k y+k y*|f y| at H
      rw [integral_add (hKi.const_mul _) hFi,integral_const_mul,hKe] at H
      exact H.trans (add_le_add le_rfl hFe)
    have hgrad:=HG u x s (2*s) hs (by linarith) hu.contDiffOn (2*M) (by positivity)
      (fun y hy=>(abs_sub (u y) (u x)).trans (by linarith [hValue y (ball_subset_closedBall (hsub hy)),hValue x hx]))
    have hMsum:2*M/s+(∫y in ball x s,‖y-x‖^((1:ℝ)-n)*|Δ u y|)≤
        2*M/s+B*(2*A/d)*(σ*s)+K:=by
      dsimp[k] at hMass
      linarith
    have H:‖fderiv ℝ u x‖≤G*(2*M/s+B*(2*A/d)*(σ*s)+K):=
      hgrad.trans (mul_le_mul_of_nonneg_left hMsum hG)
    have HE:d*‖fderiv ℝ u x‖=A:=rfl
    have Hd:=mul_le_mul_of_nonneg_left H hd.le
    rw [HE] at Hd
    have hsplit:d*(G*(2*M/s+B*(2*A/d)*(σ*s)+K))=
        G*(2*M/θ)+2*G*B*σ*s*A+G*d*K:=by
      dsimp[s]
      field_simp [hd.ne',hθ.ne']
    rw [hsplit] at Hd
    have hc:2*G*B*σ*s≤1/2:=by
      have h:θ*d≤θ*R:=mul_le_mul_of_nonneg_left hdR hθ.le
      exact (mul_le_mul_of_nonneg_left h (by positivity:0≤2*G*B*σ)).trans
        (by simpa [mul_assoc] using hθsmall)
    have h1:=mul_le_mul_of_nonneg_right hc hA
    have h2:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdR hG) hK
    dsimp[L]
    nlinarith
  intro z hz
  have hd:R/2≤R-dist z c:=by linarith [mem_closedBall.mp hz]
  have hzR: z∈closedBall c R:=closedBall_subset_closedBall (by linarith) hz
  have H:=hAmax z hzR
  dsimp[W] at H
  apply (le_div_iff₀ hR).mpr
  nlinarith [mul_le_mul_of_nonneg_right hd (norm_nonneg (fderiv ℝ u z))]

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
end
