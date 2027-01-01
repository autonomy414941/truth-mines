/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeMicroscopicQPeriodizationGeometry
public import TruthMines.Results.KerrDeSitterUniqueness.NativeRescaledLapseStripBound
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic

/-! # Local mass of the actual reflected normalized lapse

The exact cosine projection on the physical strip, the true normal
derivative at the oriented first horizon, and the odd reflections give
an eventual uniform Lebesgue L¹ bound on every fixed Euclidean disk.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter MeasureTheory Function InnerProductSpace
open scoped Topology ContDiff Interval BigOperators Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

theorem orientedMicroscopicLapse_smooth (S:Space)(T:GlobalTwist S)(c:ℝ):
    ContDiff ℝ ∞ (orientedMicroscopicLapse S T c):=
  (microscopicLapse_smooth S T c).comp (microscopicOrient_smooth S)

theorem orientedMicroscopicPotential_smooth (S:Space)(T:GlobalTwist S)(c:ℝ):
    ContDiff ℝ ∞ (orientedMicroscopicPotential S T c):=
  (microscopicLapsePotential_smooth S T c).comp (microscopicOrient_smooth S)

private theorem packed_partial {f:E₂→ℝ}(hs:ContDiff ℝ ∞ f)(i:Fin 2):
    partialDeriv i f=orbD i (f∘microscopicEuclidean)∘euclideanPlane:=by
  let g:=f∘microscopicEuclidean
  have gs:ContDiff ℝ ∞ g:=hs.comp microscopicEuclidean_smooth
  have E:f=g∘euclideanPlane:=funext fun z=>by
    change f z=f (microscopicEuclidean (euclideanPlane z))
    rw [microscopicEuclidean_leftInv]
  funext z
  change partialDeriv i f z=orbD i g (euclideanPlane z)
  conv_lhs => rw [E]
  exact plane_partial (gs.differentiable (by simp) _) i

theorem microscopicEuclidean_conformalLaplacian {f:E₂→ℝ}(hs:ContDiff ℝ ∞ f)(p:OrbitPlane):
    conformalLaplacian 1 (f∘microscopicEuclidean) p=Δ f (microscopicEuclidean p):=by
  let g:=f∘microscopicEuclidean
  have gs:ContDiff ℝ ∞ g:=hs.comp microscopicEuclidean_smooth
  have PP(i:Fin 2):partialDeriv i (partialDeriv i f) (microscopicEuclidean p)=
      orbD i (orbD i g) p:=by
    rw [packed_partial hs i,plane_partial ((orbD_smooth gs i).differentiable (by simp) _) i,
      microscopicEuclidean_plane]
  rw [euclidean_laplacian_eq_partial_sum hs.contDiffAt,Fin.sum_univ_two,PP 0,PP 1]
  change 1⁻¹^2*orbD 0 (orbD 0 g) p+orbD 1 (orbD 1 g) p=_
  norm_num

theorem orientedMicroscopicLapse_packed_inward (S:Space)(T:GlobalTwist S)(c y:ℝ)
    (hy:c+(S.μ*Real.pi)*y∈Ioo (0:ℝ) Real.pi):
    orbD 0 (orientedMicroscopicLapse S T c∘microscopicEuclidean) (0,y)=
      Real.exp (orientedMicroscopicQ S T c (microscopicEuclidean (0,y))):=by
  have H:=(orientedMicroscopicLapse_inward_derivatives S T c y hy).1
  rw [packed_partial (orientedMicroscopicLapse_smooth S T c) 0,
    Function.comp_apply,microscopicEuclidean_plane] at H
  exact H

private theorem reflected_rectangle_integral {f:OrbitPlane→ℝ}{r:ℝ}
    (hf:Continuous f)(hre:∀ x y,f (2-x,y)=f (x,y)):
    (∫p in Icc (0:ℝ) 2×ˢIcc (-r) r,f p)=2*(∫p in Icc (0:ℝ) 1×ˢIcc (-r) r,f p):=by
  let G:=fun x:ℝ=>∫y in Icc (-r) r,f (x,y)
  have F(x y:ℝ):(∫p in Icc x y×ˢIcc (-r) r,f p)=∫u in Icc x y,G u:=by
    have H:IntegrableOn f (Icc x y×ˢIcc (-r) r):=
      hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    rw [Measure.volume_eq_prod ℝ ℝ] at H ⊢
    exact setIntegral_prod f H
  have gc:Continuous G:=
    continuous_parametric_integral_of_continuous (f:=fun x y=>f (x,y)) hf isCompact_Icc
  have Gr(x:ℝ):G (2-x)=G x:=by
    unfold G
    congr 1
    exact funext fun y=>hre x y
  rw [F 0 2,F 0 1,integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ←intervalIntegral.integral_of_le (by norm_num: (0:ℝ)≤2),
    ←intervalIntegral.integral_of_le zero_le_one]
  have H:=intervalIntegral.integral_comp_sub_left (f:=G) (a:=0) (b:=1) (2:ℝ)
  simp only [Gr] at H
  norm_num at H
  rw [←intervalIntegral.integral_add_adjacent_intervals (gc.intervalIntegrable 0 1)
    (gc.intervalIntegrable 1 2),←H]
  ring

/-- Local mass is controlled solely by the true left exponential trace.
The constant is uniform along the sequence; the physical transverse
strip condition holds eventually by the positive interior centre margin. -/
theorem orientedMicroscopicLapse_disk_L1
    (S:ℕ→Space)(T:∀n,GlobalTwist (S n))(c:ℕ→ℝ)
    {a b:ℝ}(ha:0<a)(hb:b<Real.pi)(hc:∀n,c n∈Icc a b)
    (hlim:Tendsto (fun n=>(S n).μ*Real.pi) atTop (𝓝 0))
    (htrace:∀r>0,∃ M≥0,∀ᶠ n in atTop,
      (∫y in Icc (-r) r,Real.exp (orientedMicroscopicQ (S n) (T n) (c n)
        (microscopicEuclidean (0,y))))≤M)
    {R:ℝ}(hR:0<R):
    ∃M≥0,∀ᶠ n in atTop,(∫z in ball (0:E₂) R,|orientedMicroscopicLapse (S n) (T n) (c n) z|)≤M:=by
  let r:ℝ:=2*R
  have hr:0<r:=by dsimp [r];positivity
  obtain ⟨B,hB,hTrace⟩:=htrace r hr
  obtain ⟨N,hN⟩:=exists_nat_gt R
  have hN':R<2*(N:ℝ):=by linarith
  let K:=B*Real.sinh (stripCosFrequency r)/(stripCosFrequency r*Real.cos (Real.pi/4))
  have hK:0≤K:=by
    dsimp [K]
    have k:0<stripCosFrequency r:=stripCosFrequency_pos hr
    exact div_nonneg (mul_nonneg hB (Real.sinh_nonneg_iff.mpr k.le))
      (mul_nonneg k.le (by rw [Real.cos_pi_div_four]; positivity))
  refine ⟨(2*(N:ℝ))*(2*K),by positivity,?_⟩
  have hδ:0<min a (Real.pi-b):=lt_min ha (sub_pos.mpr hb)
  have hs:Tendsto (fun n=>(S n).μ*Real.pi*r) atTop (𝓝 0):=by simpa using hlim.mul_const r
  filter_upwards [hs.eventually (gt_mem_nhds hδ),hTrace] with n hn hTraceN
  let Sn:=S n
  let Tn:=T n
  let cn:=c n
  let ell:=Sn.μ*Real.pi
  have ep:0<ell:=mul_pos Sn.μ_pos Real.pi_pos
  have hyBand(y:ℝ)(hy:y∈Icc (-r) r):cn+ell*y∈Ioo (0:ℝ) Real.pi:=by
    have A:=mul_le_mul_of_nonneg_left hy.1 ep.le
    have B':=mul_le_mul_of_nonneg_left hy.2 ep.le
    have D:=hn.trans_le (min_le_left _ _)
    have E:=hn.trans_le (min_le_right _ _)
    change ell*r<a at D
    change ell*r<Real.pi-b at E
    constructor <;> linarith [(hc n).1,(hc n).2]
  let uE:=orientedMicroscopicLapse Sn Tn cn
  let VE:=orientedMicroscopicPotential Sn Tn cn
  let u:OrbitPlane→ℝ:=uE∘microscopicEuclidean
  let V:OrbitPlane→ℝ:=VE∘microscopicEuclidean
  have uEs:ContDiff ℝ ∞ uE:=orientedMicroscopicLapse_smooth Sn Tn cn
  have VEs:ContDiff ℝ ∞ VE:=orientedMicroscopicPotential_smooth Sn Tn cn
  have us:ContDiff ℝ ∞ u:=uEs.comp microscopicEuclidean_smooth
  have Vs:ContDiff ℝ ∞ V:=VEs.comp microscopicEuclidean_smooth
  have un(p:OrbitPlane)(hp:p∈rescaledStrip r):0≤u p:=
    orientedMicroscopicLapse_nonneg Sn Tn cn
      (by rw [microscopicEuclidean_plane]; exact hp.1)
      (by change cn+ell*(microscopicEuclidean p) 1∈Ioo 0 Real.pi; exact hyBand p.2 hp.2)
  have vn(p:OrbitPlane):0≤V p:=
    (microscopicLapsePotential_pos Sn Tn cn (microscopicOrient Sn (microscopicEuclidean p))).le
  have u0(y:ℝ):u (0,y)=0:=(orientedMicroscopicLapse_boundary Sn Tn cn y).1
  have eqn(p:OrbitPlane):conformalLaplacian 1 u p= -V p*u p:=by
    rw [show u=uE∘microscopicEuclidean by rfl,microscopicEuclidean_conformalLaplacian uEs]
    have H:=orientedMicroscopicLapse_equation Sn Tn cn (microscopicEuclidean p)
    change Δ uE (microscopicEuclidean p)+V p*u p=0 at H
    linarith
  have traceD:deriv (stripCosProjection u r) 0≤B:=by
    refine (stripCosProjection_left_deriv_le_abs us hr).trans ?_
    rw [intervalIntegral.integral_of_le (by linarith:-r≤r),←integral_Icc_eq_integral_Ioc]
    refine le_trans (le_of_eq ?_) hTraceN
    apply setIntegral_congr_fun measurableSet_Icc
    intro y hy
    change |orbD 0 u (0,y)|=Real.exp (orientedMicroscopicQ Sn Tn cn (microscopicEuclidean (0,y)))
    rw [show orbD 0 u (0,y)=Real.exp (orientedMicroscopicQ Sn Tn cn (microscopicEuclidean (0,y))) from
      orientedMicroscopicLapse_packed_inward Sn Tn cn y (hyBand y hy),abs_of_nonneg (Real.exp_pos _).le]
  have halfBound:(∫p in Icc (0:ℝ) 1×ˢIcc (-R) R,|u p|)≤K:=by
    have H:=rescaledLapse_inner_L1_bound us Vs hr un (fun p _=>vn p) u0 (fun p _=>eqn p) traceD
    simpa only [r,show -(2*R)/2= -R by ring,show 2*R/2=R by ring,K] using H
  have refl(x y:ℝ):|u (2-x,y)|=|u (x,y)|:=by
    change |orientedMicroscopicLapse Sn Tn cn (microscopicEuclidean (2-x,y))|=
      |orientedMicroscopicLapse Sn Tn cn (microscopicEuclidean (x,y))|
    rw [(orientedMicroscopicLapse_odd Sn Tn cn x y).2,abs_neg]
  have per(x y:ℝ):|u (x+2,y)|=|u (x,y)|:=by
    rw [←show 2-(-x)=x+2 by ring,refl (-x) y]
    change |orientedMicroscopicLapse Sn Tn cn (microscopicEuclidean (-x,y))|=
      |orientedMicroscopicLapse Sn Tn cn (microscopicEuclidean (x,y))|
    rw [(orientedMicroscopicLapse_odd Sn Tn cn x y).1,abs_neg]
  let box:Set OrbitPlane:=Icc (-2*(N:ℝ)) (2*(N:ℝ))×ˢIcc (-R) R
  have boxMass:(∫p in box,|u p|)≤(2*(N:ℝ))*(2*K):=by
    change (∫p in Icc (-2*(N:ℝ)) (2*(N:ℝ))×ˢIcc (-R) R,|u p|)≤_
    rw [microscopic_period_rectangle (by linarith:-R≤R) us.continuous.abs.continuousOn
      (fun x y _=>per x y),reflected_rectangle_integral us.continuous.abs refl]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left halfBound (by norm_num)) (by positivity)
  have preSub:microscopicEuclidean ⁻¹' ball (0:E₂) R⊆box:=by
    intro p hp
    have hp':‖microscopicEuclidean p‖<R:=by simpa only [mem_preimage,mem_ball,dist_zero_right] using hp
    have H0:|p.1|≤‖microscopicEuclidean p‖:=microscopic_coordinate_abs_le (microscopicEuclidean p) 0
    have H1:|p.2|≤‖microscopicEuclidean p‖:=microscopic_coordinate_abs_le (microscopicEuclidean p) 1
    obtain ⟨lo,hi⟩:=abs_le.mp (H0.trans (hp'.le.trans hN'.le))
    exact ⟨⟨by linarith only [lo],hi⟩,abs_le.mp (H1.trans hp'.le)⟩
  have boxInt:IntegrableOn (fun p=>|u p|) box:=
    us.continuous.abs.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [microscopicEuclidean_integral]
  exact (setIntegral_mono_set boxInt (Eventually.of_forall fun _=>abs_nonneg _) preSub.eventuallySubset).trans boxMass

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
