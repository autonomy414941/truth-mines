/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeScalarWeakSchauderThree
import Mathlib.Tactic

/-! # Quantitative local scalar weak Schauder representative

The actual Hölder-gradient representative and its uniform bound
from the two Campanato improvements are transferred to the
existing C¹ function representative via the Hilbert inner-product
linear map. A smaller closed ball lies inside its genuine open
differentiability domain. The mean minimizes square error, so a
value ceiling follows from the true outer L² value energy and
the derivative bound, not from an a priori pointwise value. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory MeasureTheory.Measure Metric Function
open scoped Topology ContDiff BigOperators ENNReal NNReal
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.MeasureTheory.SphereMeasure
open TruthMines.Results.KerrDeSitterUniqueness.Campanato

namespace TruthMines.Results.KerrDeSitterUniqueness.FrozenComparison

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- The actual value bound on a closed Euclidean three-ball,
from ordinary squared-value energy and a bound for the genuine
derivative throughout that ball. -/
private theorem closedBall_value_bound {r W Ubar:ℝ}(hr:0<r)(hW:0≤W)(hUbar:0≤Ubar)
    (c:E3)(v:E3→ℝ)(hv:MemLp v 2 (volume.restrict (closedBall c r)))
    (hU:(∫z in closedBall c r,(v z)^2)≤Ubar)
    (hDiff:∀z∈closedBall c r,DifferentiableAt ℝ v z)
    (hD:∀z∈closedBall c r,‖fderiv ℝ v z‖≤W):
    ∀x∈closedBall c r,|v x|≤Real.sqrt (Ubar/((4*Real.pi/3)*r^3))+2*W*r:=by
  let μ:=volume.restrict (closedBall c r)
  let :IsFiniteMeasure μ:=isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  let m:=average μ v
  let V:ℝ:=(4*Real.pi/3)*r^3
  have hV:0<V:=by dsimp [V];positivity
  have hvol:μ.real univ=V:=by
    rw [measureReal_restrict_apply_univ,measureReal_def,EuclideanSpace.volume_closedBall_fin_three,
      ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal hr.le,ENNReal.toReal_ofReal (by positivity)]
    dsimp [V]
    ring
  have hm:|m|≤Real.sqrt (Ubar/V):=by
    have H:=l2Average_square_distance μ hv (0:ℝ)
    change μ.real univ*‖m-0‖^2≤∫z,‖v z-0‖^2 ∂μ at H
    rw [hvol] at H
    simp only [sub_zero,Real.norm_eq_abs,sq_abs] at H
    apply (Real.le_sqrt (abs_nonneg _) (div_nonneg hUbar hV.le)).2
    apply (le_div_iff₀ hV).2
    rw [sq_abs,mul_comm]
    exact H.trans hU
  intro x hx
  have hosc:∀y∈closedBall c r,|v y-v x|≤2*W*r:=by
    intro y hy
    have H:‖v y-v x‖≤W*‖y-x‖:=
      (convex_closedBall c r).norm_image_sub_le_of_norm_fderiv_le hDiff hD hx hy
    have hd:‖y-x‖≤2*r:=by
      rw [←dist_eq_norm]
      exact (dist_triangle_right y x c).trans (by
        have hx':=mem_closedBall.mp hx
        have hy':=mem_closedBall.mp hy
        linarith)
    rw [Real.norm_eq_abs] at H
    refine H.trans ?_
    nlinarith [mul_le_mul_of_nonneg_left hd hW]
  have hI:Integrable (fun z=>‖v z-v x‖^2) μ:=
    (hv.sub (memLp_const _)).norm.integrable_sq
  have H:(∫z,‖v z-v x‖^2 ∂μ)≤V*(2*W*r)^2:=by
    calc
      _≤∫_,(2*W*r)^2 ∂μ:=integral_mono_ae hI (integrable_const _) (by
        filter_upwards [ae_restrict_mem measurableSet_closedBall] with y hy
        rw [Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hosc y hy) 2)
      _=_:=by rw [integral_const,smul_eq_mul,hvol]
  have Hd:=l2Average_square_distance μ hv (v x)
  change μ.real univ*‖m-v x‖^2≤∫z,‖v z-v x‖^2 ∂μ at Hd
  rw [hvol,Real.norm_eq_abs] at Hd
  have hD2:|m-v x|^2≤(2*W*r)^2:=
    le_of_mul_le_mul_left (Hd.trans H) hV
  have hD1:|v x-m|≤2*W*r:=by
    rw [abs_sub_comm]
    exact (sq_le_sq₀ (abs_nonneg _) (by positivity : 0≤2*W*r)).mp hD2
  have Hx:=abs_sub_le (v x) m (0:ℝ)
  simp only [sub_zero] at Hx
  change |v x|≤Real.sqrt (Ubar/V)+2*W*r
  linarith

set_option maxHeartbeats 800000 in
/-- A quantitative local C¹,α representative on the actual
scalar divergence-form weak equation in dimension three.
The radius is chosen before energy upper bounds, and the value,
gradient and Hölder ceilings are chosen before all fields. -/
theorem scalar_divergence_C1_holder_local_three_uniform {R0 α lam M:ℝ}
    (hR0:0<R0)(hα:0<α)(hα1:α<1)(hlam:0<lam)(hM:0≤M)(c:E3)(A B:ℝ≥0):
    ∃r∈Ioo (0:ℝ) R0,∀(Ebar Ubar:ℝ),0≤Ebar→0≤Ubar→
      ∃W≥0,∃S≥0,∃H:ℝ≥0,∀(a u:E3→ℝ)(Du F:Fin 3→E3→ℝ),
      let U:=ball c R0
      AEStronglyMeasurable a (volume.restrict U)→
      (∀z∈U,|a z|≤M)→(∀z∈U,lam≤a z)→
      HolderOnWith A ⟨α,hα.le⟩ a U→
      HolderOnWith B ⟨α,hα.le⟩ (weakGradientVector3 F) U→
      HasH1GradOn U u Du→(∀i,MemLp (F i) 2 (volume.restrict U))→
      (∀φ:E3→ℝ,IsSmoothTestOn U φ→
        (∫z in U,∑i:Fin 3,a z*Du i z*partialDeriv i φ z)=
          ∫z in U,∑i:Fin 3,F i z*partialDeriv i φ z)→
      (∫z in U,‖weakGradientVector3 Du z‖^2)≤Ebar→
      (∫z in U,(u z)^2)≤Ubar→
      ∃v:E3→ℝ,
        v=ᵐ[volume.restrict (closedBall c (2*r))]u ∧
        ContDiffOn ℝ 1 v (ball c (2*r)) ∧
        (∀i,Du i=ᵐ[volume.restrict (ball c (2*r))]partialDeriv i v) ∧
        HolderOnWith H ⟨α,hα.le⟩ (fderiv ℝ v) (closedBall c r) ∧
        ∀z∈closedBall c r,‖fderiv ℝ v z‖≤W ∧ |v z|≤S:=by
  obtain ⟨τ,hτ,hmain⟩:=scalar_divergence_gradient_holder_local_three_uniform
    hR0 hα hα1 hlam hM c A B
  let r:=τ/4
  let R:=τ/2
  have hr:0<r:=by dsimp [r];linarith [hτ.1]
  have hr0:r<R0:=by dsimp [r];linarith [hτ.1,hτ.2]
  have hR:0<R:=by dsimp [R];linarith [hτ.1]
  have h2R:2*R=τ:=by dsimp [R];ring
  have h2r:2*r=R:=by dsimp [r,R];ring
  refine ⟨r,⟨hr,hr0⟩,?_⟩
  intro Ebar Ubar hEbar hUbar
  obtain ⟨W,hW,H,hdata⟩:=hmain Ebar hEbar
  let S:=Real.sqrt (Ubar/((4*Real.pi/3)*r^3))+2*W*r
  have hS:0≤S:=by dsimp [S];positivity
  refine ⟨W,hW,S,hS,H,?_⟩
  intro a u Du F U ha hab hla hA hFh hu hF hweak hE hU
  obtain ⟨g,hg,hH,hgW⟩:=hdata a u Du F ha hab hla hA hFh hu hF hweak hE
  have hBsub:ball c (2*R)⊆U:=ball_subset_ball (by rw [h2R];exact hτ.2.le)
  have hCBsub:ball c (2*R)⊆closedBall c τ:=by rw [h2R];exact ball_subset_closedBall
  have hRep(i:Fin 3):Du i=ᵐ[volume.restrict (ball c (2*R))]fun z=>g z i:=by
    have hg':g=ᵐ[volume.restrict (ball c (2*R))]weakGradientVector3 Du:=
      hg.filter_mono (ae_mono (Measure.restrict_mono hCBsub le_rfl))
    exact hg'.mono (fun z hz=>by
      change g z=weakGradientVector3 Du z at hz
      simpa [weakGradientVector3] using (congrArg (fun w:E3=>w i) hz).symm)
  have hHolder:HolderOnWith H ⟨α,hα.le⟩ g (closedBall c (2*R)):=by rw [h2R];exact hH
  have hgc:ContinuousOn g (closedBall c (2*R)):=
    hHolder.continuousOn (show 0<(⟨α,hα.le⟩:ℝ≥0) from hα)
  obtain ⟨v,hv,hvc,hder,hVH⟩:=continuous_weak_gradient_C1_representative hR c u Du
    (hu.mono hBsub) g hgc hRep
  have hDerAE:∀i,Du i=ᵐ[volume.restrict (ball c R)]partialDeriv i v:=by
    intro i
    have hsub:ball c R⊆ball c (2*R):=ball_subset_ball (by linarith)
    filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) (hRep i),
      ae_restrict_mem measurableSet_ball] with z hz hzU
    rw [partialDeriv,(hder z hzU).fderiv,hz]
    simp [stdBasis,EuclideanSpace.inner_single_right]
  have hsm:closedBall c r⊆ball c R:=closedBall_subset_ball (by linarith)
  have hsm2:closedBall c r⊆closedBall c τ:=closedBall_subset_closedBall (by linarith [hτ.1])
  have hD:∀x∈closedBall c r,‖fderiv ℝ v x‖≤W:=by
    intro x hx
    rw [(hder x (hsm hx)).fderiv,innerSL_apply_norm]
    exact hgW x (hsm2 hx)
  have hvs:v=ᵐ[volume.restrict (closedBall c r)]u:=
    hv.filter_mono (ae_mono (Measure.restrict_mono (closedBall_subset_closedBall (by linarith: r≤R)) le_rfl))
  have hsmU:closedBall c r⊆U:=by
    exact hsm.trans (ball_subset_ball (by linarith [hτ.2,hτ.1]))
  have hvm:MemLp v 2 (volume.restrict (closedBall c r)):=
    (hu.1.mono_measure (Measure.restrict_mono hsmU le_rfl)).ae_eq hvs.symm
  have hU':(∫z in closedBall c r,(v z)^2)≤Ubar:=by
    have he:(∫z in closedBall c r,(v z)^2)=∫z in closedBall c r,(u z)^2:=
      integral_congr_ae (hvs.mono fun z hz=>by change (v z)^2=(u z)^2;rw [hz])
    rw [he]
    exact (setIntegral_mono_set hu.1.integrable_sq (Eventually.of_forall fun _=>sq_nonneg _)
      hsmU.eventuallySubset).trans hU
  have hVal:=closedBall_value_bound hr hW hUbar c v hvm hU'
    (fun z hz=>(hder z (hsm hz)).differentiableAt) hD
  refine ⟨v,?_,?_,?_,(hVH H ⟨α,hα.le⟩ hHolder).mono hsm,?_⟩
  · rw [h2r];exact hv
  · rw [h2r];exact hvc
  · rw [h2r];exact hDerAE
  · intro z hz
    exact ⟨hD z hz,hVal z hz⟩

end TruthMines.Results.KerrDeSitterUniqueness.FrozenComparison
end
