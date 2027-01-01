/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeAwayAxisFirstJet
public import TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisWindowFiniteness
public import TruthMines.Results.KerrDeSitterUniqueness.NativeInteriorDensityBounds
import all TruthMines.Results.KerrDeSitterUniqueness.NativeAwayAxisFirstJet
import all TruthMines.Results.KerrDeSitterUniqueness.NativeAxisSuperharmonic
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerOverlapComparison
import Mathlib.Tactic

/-! # The actual open-axis square source away from all edges

The physical logarithmic density derivative, not its amplitude,
controls the logarithmic lapse derivative after subtracting the
actual axial logarithm. The genuine square-completion inequality
then bounds its negative Laplacian when the relative twist value
is bounded. Both physical horizon margins and both angular margins
are fixed and explicit.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Function
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem awayAxis_physical_margin_exterior (S:Space){δ:ℝ}(hδ:0<δ){z:E₂}
    (hx:z 0∈Icc δ (S.μ*Real.pi-δ))(hy:z 1∈Icc δ (Real.pi-δ)):
    physicalTargetPoint S z∈Exterior:=by
  apply physicalTargetPoint_mem_exterior
  change z 0∈Ioo 0 (S.μ*Real.pi)∧z 1∈Ioo 0 Real.pi
  exact ⟨⟨hδ.trans_le hx.1,by linarith [hx.2]⟩,⟨hδ.trans_le hy.1,by linarith [hy.2]⟩⟩

/-- At actual points away from all four edges, the logarithmic lapse
has uniformly bounded true physical gradient energy. No uniform
lapse or density amplitude is involved. -/
theorem fixedSpin_awayAxis_physical_logU_gradient_bound {Λ J A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδ':δ<Real.pi/2):
    ∃ C≥0,∀ (S:Space)(T:GlobalTwist S),S.Λ=Λ→T.J=J→
      S.horizonAreaLeft≤A→S.horizonAreaRight≤A→
      ∀z:E₂,z 0∈Icc δ (S.μ*Real.pi-δ)→z 1∈Icc δ (Real.pi-δ)→
      let p:=physicalTargetPoint S z
      (∑i:Fin 2,(d S.μ i (nativeAxisLogLapse S) p)^2)≤C ∧
      ‖fderiv ℝ (physicalTargetScalar S (nativeAxisLogLapse S)) z‖^2≤C:=by
  obtain ⟨K,hK,HK⟩:=nativeInterior_density_harnack_gradient hΛ hJ hδ hδ'
    (R:=δ/16) (by positivity) (by linarith)
  obtain ⟨N,hN,HN⟩:=fixedSpin_awayAxis_firstJet_bounds (A:=A) hΛ hJ hδ hδ'
  let C:=2*K^2+2*N
  refine ⟨C,by dsimp [C];positivity,?_⟩
  intro S T hS hT hLe hRi z hx hy
  let p:=physicalTargetPoint S z
  let A₀:=actualTargetBackground S T
  let f:=fun q:OrbitPlane=>Real.log (A₀.ρ q)
  let a:=nativeAxisLogLapse S
  have he:p∈Exterior:=awayAxis_physical_margin_exterior S hδ hx hy
  have hp:p∈Icc 0 Real.pi×ˢ Icc δ (Real.pi-δ):=⟨Ioo_subset_Icc_self he.1,hy⟩
  have hneigh:Exterior∈𝓝 p:=(isOpen_Ioo.prod isOpen_Ioo:IsOpen Exterior).mem_nhds he
  have hf:DifferentiableAt ℝ f p:=
    ((nativeRegularFields S T).rho_smooth.contDiffAt.log
      (native_axis_rho_pos S T he).ne').differentiableAt (by simp)
  have ha:DifferentiableAt ℝ a p:=((U_smooth S).contDiffAt.log (U_pos S he).ne').differentiableAt (by simp)
  have hP:DifferentiableAt ℝ A₀.p p:=
    ((nativeRegularFields S T).logAxial_smoothOn.contDiffAt hneigh).differentiableAt (by simp)
  have hρ:=((HK S T z hS hT hx hy).2 z (mem_closedBall_self (by positivity))).2.2
  change ‖fderiv ℝ (physicalTargetScalar S f) z‖≤K at hρ
  have hρsq:=pow_le_pow_left₀ (norm_nonneg _) hρ 2
  rw [show ‖fderiv ℝ (physicalTargetScalar S f) z‖^2=gradSq (physicalTargetScalar S f) z from
    gradientMagnitude_sq_eq_gradSq _ _,physical_scalar_gradSq_eq S hf,dot_eq_dsum] at hρsq
  have hD:(∑i:Fin 2,(d S.μ i f p)^2)≤K^2:=by
    simpa only [←pow_two] using hρsq
  have hPjet:conformalDot S.μ A₀.p A₀.p p+
      (∑i:Fin 2,(targetB S.μ A₀ i p)^2)≤N:=by
    rw [show A₀.p=fun w=>Real.log (S.V w) from nativeOpenHorizon_target_p_eq S T]
    exact (HN S T hS hT hLe hRi p hp).1
  rw [dot_eq_dsum] at hPjet
  have hPsum:(∑i:Fin 2,(d S.μ i A₀.p p)^2)≤N:=by
    have hn:0≤∑i:Fin 2,(targetB S.μ A₀ i p)^2:=Finset.sum_nonneg fun _ _=>sq_nonneg _
    simp only [←pow_two] at hPjet
    linarith
  have hDiff(i:Fin 2):d S.μ i f p=d S.μ i a p+d S.μ i A₀.p p:=by
    rw [d_local_eq S.μ i (native_axis_f_germ S T he),d_sumTwo S.μ i ha hP]
  have hA:(∑i:Fin 2,(d S.μ i a p)^2)≤C:=by
    calc
      _≤∑i:Fin 2,(2*(d S.μ i f p)^2+2*(d S.μ i A₀.p p)^2):=by
        apply Finset.sum_le_sum
        intro i _
        rw [show d S.μ i a p=d S.μ i f p-d S.μ i A₀.p p by linarith [hDiff i]]
        exact corner_square_add_bound _ _
      _=2*(∑i:Fin 2,(d S.μ i f p)^2)+2*(∑i:Fin 2,(d S.μ i A₀.p p)^2):=by
        rw [Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum]
      _≤C:=by dsimp [C];linarith
  refine ⟨hA,?_⟩
  change ‖fderiv ℝ (physicalTargetScalar S a) z‖^2≤C
  rw [show ‖fderiv ℝ (physicalTargetScalar S a) z‖^2=gradSq (physicalTargetScalar S a) z from
    gradientMagnitude_sq_eq_gradSq _ _,physical_scalar_gradSq_eq S ha,dot_eq_dsum]
  simpa only [←pow_two] using hA

/-- Uniform bound for the actual coercive open-axis square density
at a point a positive physical distance from all four edges. The
relative twist bound is a literal pointwise input. -/
theorem fixedSpin_awayAxis_openAxis_source_bound {Λ J A δ B:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδ':δ<Real.pi/2)(hB:0≤B):
    ∃ C≥0,∀ (S:Space)(T:GlobalTwist S),S.Λ=Λ→T.J=J→
      S.horizonAreaLeft≤A→S.horizonAreaRight≤A→
      ∀ (north:Bool)(z:E₂),z 0∈Icc δ (S.μ*Real.pi-δ)→z 1∈Icc δ (Real.pi-δ)→
      |nativeAxisNormalizedTwist S T north (physicalTargetPoint S z)|≤B→
      0≤nativeOpenAxisSquareDensity S T north B (physicalTargetPoint S z)∧
      nativeOpenAxisSquareDensity S T north B (physicalTargetPoint S z)≤C:=by
  obtain ⟨L,hL,HL⟩:=fixedSpin_awayAxis_physical_logU_gradient_bound (A:=A) hΛ hJ hδ hδ'
  obtain ⟨N,hN,HN⟩:=fixedSpin_awayAxis_firstJet_bounds (A:=A) hΛ hJ hδ hδ'
  obtain ⟨K,hK,HK⟩:=fixedSpin_awayAxis_sigma_bounds (A:=A) hΛ hJ hδ hδ'
  let C:=40*(2*Λ*Real.exp (2*K)+L+N+8*N+8*B^2*N)
  refine ⟨C,by dsimp [C];positivity,?_⟩
  intro S T hS hT hLe hRi north z hx hy hb
  let p:=physicalTargetPoint S z
  let A₀:=actualTargetBackground S T
  let b:=nativeAxisNormalizedTwist S T north
  let AA:=∑i:Fin 2,(d S.μ i (nativeAxisLogLapse S) p)^2
  let PP:=∑i:Fin 2,(d S.μ i A₀.p p)^2
  let TT:=∑i:Fin 2,(targetB S.μ A₀ i p)^2
  let BB:=∑i:Fin 2,(d S.μ i b p)^2
  let Q:=2*targetPotential A₀ p
  have he:p∈Exterior:=awayAxis_physical_margin_exterior S hδ hx hy
  have hp:p∈Icc 0 Real.pi×ˢ Icc δ (Real.pi-δ):=⟨Ioo_subset_Icc_self he.1,hy⟩
  have hAA:0≤AA:=Finset.sum_nonneg fun _ _=>sq_nonneg _
  have hPP:0≤PP:=Finset.sum_nonneg fun _ _=>sq_nonneg _
  have hTT:0≤TT:=Finset.sum_nonneg fun _ _=>sq_nonneg _
  have hBB:0≤BB:=Finset.sum_nonneg fun _ _=>sq_nonneg _
  have hAAle:AA≤L:=(HL S T hS hT hLe hRi z hx hy).1
  have hPT:PP+TT≤N:=by
    have H:conformalDot S.μ A₀.p A₀.p p+TT≤N:=by
      rw [show A₀.p=fun w=>Real.log (S.V w) from nativeOpenHorizon_target_p_eq S T]
      exact (HN S T hS hT hLe hRi p hp).1
    rw [dot_eq_dsum] at H
    simpa only [←pow_two] using H
  have hPle:PP≤N:=by linarith
  have hTle:TT≤N:=by linarith
  have hBcomp:BB≤8*TT+8*B^2*PP:=by
    calc
      _≤∑i:Fin 2,(8*(targetB S.μ A₀ i p)^2+8*B^2*(d S.μ i A₀.p p)^2):=by
        apply Finset.sum_le_sum
        intro i _
        rw [nativeAxisNormalizedTwist_gradient S T north he i]
        exact corner_twist_square_bound B (b p) (d S.μ i A₀.p p) (targetB S.μ A₀ i p) hb
      _=_:=by unfold TT PP;rw [Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum]
  have hBle:BB≤8*N+8*B^2*N:=hBcomp.trans (add_le_add
    (mul_le_mul_of_nonneg_left hTle (by norm_num))
    (mul_le_mul_of_nonneg_left hPle (by positivity)))
  have hQ:0≤Q:=by
    dsimp [Q,A₀]
    rw [actualTargetPotential_eq,hS]
    positivity
  have hQle:Q≤2*Λ*Real.exp (2*K):=by
    dsimp [Q,A₀]
    rw [actualTargetPotential_eq,hS,←mul_assoc]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      have H: S.a p≤K:=(le_abs_self _).trans (HK S T hS hT hLe hRi p hp)
      linarith)) (by positivity)
  have hCo:axisSquareEta B/10*(Q+AA+TT+BB)≤nativeOpenAxisSquareDensity S T north B p∧
      nativeOpenAxisSquareDensity S T north B p≤40*(Q+AA+TT+BB):=
    nativeAxisSquare_coercive S T north hB he hb
  refine ⟨(mul_nonneg (div_nonneg (axisSquareEta_pos B).le (by norm_num))
    (by positivity)).trans hCo.1,hCo.2.trans ?_⟩
  dsimp only [C]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  linarith only [hQle,hAAle,hTle,hBle]

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
