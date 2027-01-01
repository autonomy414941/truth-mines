/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisRawDiskMoments
import all TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisReflectedPotentials
import all TruthMines.Results.KerrDeSitterUniqueness.NativeRelativeTwistAxis
import all TruthMines.Results.KerrDeSitterUniqueness.NativeAxisSuperharmonic
import all TruthMines.Results.KerrDeSitterUniqueness.NativeAwayAxisFirstJet
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerEscapingLocalInputs
import all TruthMines.Results.KerrDeSitterUniqueness.NativeMicroscopicStripEquations

/-! # Ordinary-axis regular energy on a signed physical disk

The genuine square-potential coercivity controls both regular
gradients and the actual target twist energy. Its positive-side
identity extends by the native reflection and continuity at the
axis. The established raw disk source mass gives a uniform bound
under the explicit individual polar normalization ceiling.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter MeasureTheory Function
open scoped Topology ContDiff Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- The genuine target twist energy equals the original regular
twist energy on the entire reflected chart. At zero axial radius
both actual twist derivatives vanish by the regular rates. -/
private theorem native_regular_target_twist_energy (S:Space)(T:GlobalTwist S)(p:OrbitPlane):
    targetTwistEnergy S.μ (actualTargetBackground S T) p=twistEnergy S T p:=by
  have hB(i:Fin 2):targetB S.μ (actualTargetBackground S T) i p=d S.μ i T.Y p/(2*S.V p^2):=by
    unfold targetB
    rw [actual_target_p_eq_logV]
    change d S.μ i T.Y p/(2*Real.exp (2*Real.log (S.V p)))=_
    by_cases hv:S.V p=0
    · have hzero:d S.μ i T.Y p=0:=by
        fin_cases i
        · change d S.μ 0 T.Y p=0
          rw [d0]
          change S.μ⁻¹*orbD 0 T.Y p=0
          rw [(compactness_twist_rates S T p).1,hv]
          simp
        · change d S.μ 1 T.Y p=0
          rw [d1]
          change orbD 1 T.Y p=0
          rw [(compactness_twist_rates S T p).2,hv]
          simp
      rw [hzero]
      simp
    · have H:Real.exp (2*Real.log (S.V p))=(S.V p)^2:=by
        rw [←Real.log_abs (S.V p),
          show 2*Real.log |S.V p|=Real.log |S.V p|+Real.log |S.V p| by ring,
          Real.exp_add,Real.exp_log (abs_pos.mpr hv),←pow_two,sq_abs]
      rw [H]
  rw [targetTwistEnergy_eq_sum_B,twistEnergy,dot_eq_dsum,Fin.sum_univ_two,Fin.sum_univ_two,hB,hB]
  by_cases hv:S.V p=0
  · simp [hv]
  · field_simp [hv]
    ring

private theorem native_regular_target_twist_smooth (S:Space)(T:GlobalTwist S):
    ContDiff ℝ ∞ (targetTwistEnergy S.μ (actualTargetBackground S T)):=by
  rw [funext (native_regular_target_twist_energy S T),funext (compactness_twist_energy S T)]
  exact ((compactnessTwistX_smooth S T).pow 2).add ((compactnessTwistY_smooth S T).pow 2)

private theorem signed_squared_Y_reflection {F:OrbitPlane→ℝ}{sx sy:ℝ}
    (h:SignedPeriodic F sx sy)(hsy:sy^2=1)(x y:ℝ):
    F (x,-y)^2=F (x,y)^2∧F (x,2*Real.pi-y)^2=F (x,y)^2:=by
  have H:F (x,-y)^2=F (x,y)^2:=by rw [h.signY,mul_pow,hsy,one_mul]
  have E:F (x,2*Real.pi-y)=F (x,-y):=by
    have Hper:=h.py (x,-y)
    change F (x+0,-y+2*Real.pi)=F (x,-y) at Hper
    simpa only [add_zero,show -y+2*Real.pi=2*Real.pi-y by ring] using Hper
  exact ⟨H,by rw [E,H]⟩

private theorem native_regular_target_twist_Y_reflected (S:Space)(T:GlobalTwist S)(x y:ℝ):
    targetTwistEnergy S.μ (actualTargetBackground S T) (x,-y)=
      targetTwistEnergy S.μ (actualTargetBackground S T) (x,y)∧
    targetTwistEnergy S.μ (actualTargetBackground S T) (x,2*Real.pi-y)=
      targetTwistEnergy S.μ (actualTargetBackground S T) (x,y):=by
  have X:=signed_squared_Y_reflection (twistX_signed S T) (by norm_num) x y
  have Y:=signed_squared_Y_reflection (twistY_signed S T) (by norm_num) x y
  simp only [native_regular_target_twist_energy,compactness_twist_energy,X.1,X.2,Y.1,Y.2,and_self]

private theorem native_axis_regular_chart_smoothAt (S:Space)(T:GlobalTwist S)
    (north:Bool)(c:ℝ){z:E₂}(hz:z∈nativeOpenAxisChartDomain S c Real.pi):
    ContDiffAt ℝ ∞ (nativeAxisLogLapse S∘nativeOpenAxisChart S north c) z∧
      ContDiffAt ℝ ∞ (nativeAxisNormalizedTwist S T north∘nativeOpenAxisChart S north c) z:=by
  let p:=nativeOpenAxisChart S north c z
  have hx:p.1∈Ioo (0:ℝ) Real.pi:=by
    rw [show p.1=(c+z 0)/S.μ by dsimp [p]; rw [nativeOpenAxisChart_coords]]
    exact ⟨div_pos hz.1 S.μ_pos,(div_lt_iff₀ S.μ_pos).mpr (by linarith [hz.2.1])⟩
  have hcos:=Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg (z 1)) (le_refl Real.pi) hz.2.2
  rw [Real.cos_pi,Real.cos_abs] at hcos
  have hden:1+relativeAxisSign north*Real.cos p.2≠0:=by
    rw [show p.2=(if north then z 1 else Real.pi-z 1) by dsimp [p];rw [nativeOpenAxisChart_coords]]
    cases north <;> simp [relativeAxisSign,Real.cos_pi_sub] <;> linarith
  have hu:0<S.U p:=mul_pos (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2) (uProfile_pos S p)
  have hchart:ContDiffAt ℝ ∞ (nativeOpenAxisChart S north c) z:=
    (nativeOpenAxisChart_smooth S north c).contDiffAt
  exact ⟨((U_smooth S).contDiffAt.log hu.ne').comp z hchart,
    (nativeAxisNormalizedTwist_smoothAt S T north (vProfile_pos S p).ne' hden).comp z hchart⟩

private theorem native_axis_regular_gradient_sq (S:Space)(north:Bool)(c:ℝ)
    {f:OrbitPlane→ℝ}{z:E₂}(hf:DifferentiableAt ℝ f (nativeOpenAxisChart S north c z)):
    ‖planarGradient (f∘nativeOpenAxisChart S north c) z‖^2=
      ∑i:Fin 2,(d S.μ i f (nativeOpenAxisChart S north c z))^2:=by
  rw [planarGradient_norm_fderiv,show ‖fderiv ℝ (f∘nativeOpenAxisChart S north c) z‖^2=
    gradSq (f∘nativeOpenAxisChart S north c) z from gradientMagnitude_sq_eq_gradSq _ _]
  change gradSq (physicalTargetScalar S f∘nativeOpenAxisAffine north c) z=_
  have hf':DifferentiableAt ℝ f (physicalTargetPoint S (nativeOpenAxisAffine north c z)):=hf
  have hg:DifferentiableAt ℝ (physicalTargetScalar S f) (nativeOpenAxisAffine north c z):=
    hf'.comp _ ((physicalTargetPoint_smooth S).differentiable (by simp) _)
  rw [show nativeOpenAxisAffine north c=polarAffine c (if north then 0 else Real.pi) (!north) from rfl]
  rw [polarAffine_gradSq _ _ _ hg]
  change gradSq (physicalTargetScalar S f) (nativeOpenAxisAffine north c z)=_
  rw [physical_scalar_gradSq_eq S hf',dot_eq_dsum]
  simp only [pow_two,nativeOpenAxisChart,Function.comp_apply]

private theorem native_regular_chart_positive_geometry (S:Space)(north:Bool)(c:ℝ)
    {δ:ℝ}(hδπ:δ<Real.pi){z:E₂}(hz:z∈nativeOpenAxisChartDomain S c δ)(hy:0<z 1):
    nativeOpenAxisChart S north c z∈Exterior∧
      nativeOpenAxisChart S north c z∈relativeAxisCollar north δ:=by
  have hx:(c+z 0)/S.μ∈Ioo (0:ℝ) Real.pi:=
    ⟨div_pos hz.1 S.μ_pos,(div_lt_iff₀ S.μ_pos).mpr (by linarith [hz.2.1])⟩
  have hyδ:z 1<δ:=(le_abs_self _).trans_lt hz.2.2
  constructor
  · rw [nativeOpenAxisChart_coords]
    refine ⟨hx,?_⟩
    cases north <;> simp <;> constructor <;> linarith
  · rw [nativeOpenAxisChart_coords]
    refine ⟨Ioo_subset_Icc_self hx,?_⟩
    cases north <;> simp [relativeAxisCollarLower,relativeAxisCollarUpper] <;> constructor <;> linarith

private theorem native_axis_regular_coercive_reflected (S:Space)(T:GlobalTwist S)
    (north:Bool)(c:ℝ){δ B:ℝ}(hδπ:δ<Real.pi)(hB:0≤B)
    (hb:∀p∈relativeAxisCollar north δ,|nativeAxisNormalizedTwist S T north p|≤B)
    {z:E₂}(hz:z∈nativeOpenAxisChartDomain S c δ):
    let a:=nativeAxisLogLapse S∘nativeOpenAxisChart S north c
    let b:=nativeAxisNormalizedTwist S T north∘nativeOpenAxisChart S north c
    let V:=targetTwistEnergy S.μ (actualTargetBackground S T)∘nativeOpenAxisChart S north c
    axisSquareEta B/10*(‖planarGradient a z‖^2+‖planarGradient b z‖^2+V z)≤
      -Δ (nativeOpenAxisReflectedW S T north c B) z:=by
  let a:=nativeAxisLogLapse S∘nativeOpenAxisChart S north c
  let b:=nativeAxisNormalizedTwist S T north∘nativeOpenAxisChart S north c
  let V:=targetTwistEnergy S.μ (actualTargetBackground S T)∘nativeOpenAxisChart S north c
  let W:=nativeOpenAxisReflectedW S T north c B
  let E:=fun z=>‖planarGradient a z‖^2+‖planarGradient b z‖^2+V z
  let η:=axisSquareEta B
  have hη:0<η:=axisSquareEta_pos B
  have hDom(z:E₂)(hz:z∈nativeOpenAxisChartDomain S c δ):
      z∈nativeOpenAxisChartDomain S c Real.pi:=⟨hz.1,hz.2.1,hz.2.2.trans hδπ⟩
  have hPos(z:E₂)(hz:z∈nativeOpenAxisChartDomain S c δ)(hy:0<z 1):
      η/10*E z≤ -Δ W z:=by
    let p:=nativeOpenAxisChart S north c z
    obtain ⟨hExt,hColl⟩:=native_regular_chart_positive_geometry S north c hδπ hz hy
    have ha:ContDiffAt ℝ ∞ (nativeAxisLogLapse S) p:=
      (U_smooth S).contDiffAt.log (U_pos S hExt).ne'
    have hbₛ:ContDiffAt ℝ ∞ (nativeAxisNormalizedTwist S T north) p:=
      native_b_data S T north hExt
    have hco:=nativeAxisSquare_coercive S T north hB hExt (hb p hColl)
    have hga:=native_axis_regular_gradient_sq S north c (ha.differentiableAt (by simp))
    have hgb:=native_axis_regular_gradient_sq S north c (hbₛ.differentiableAt (by simp))
    have hT:=targetTwistEnergy_eq_sum_B S.μ (actualTargetBackground S T) p
    have hQ:0≤2*targetPotential (actualTargetBackground S T) p:=by
      unfold targetPotential
      exact mul_nonneg (by norm_num) (mul_nonneg S.Λ_pos.le (Real.exp_pos _).le)
    have hH:=nativeOpenAxisReflected_W_laplacian S T north c B (hDom z hz)
    change -Δ W z=nativeOpenAxisSquareDensity S T north B p at hH
    change η/10*E z≤-Δ W z
    rw [hH]
    change η/10*E z≤-conformalLaplacian S.μ (nativeAxisSquarePotential S T north η) p
    have hEq:E z=(∑i:Fin 2,(d S.μ i (nativeAxisLogLapse S) p)^2)+
        (∑i:Fin 2,(d S.μ i (nativeAxisNormalizedTwist S T north) p)^2)+
        (∑i:Fin 2,(targetB S.μ (actualTargetBackground S T) i p)^2):=by
      change ‖planarGradient a z‖^2+‖planarGradient b z‖^2+V z=_
      rw [hga,hgb,show V z=targetTwistEnergy S.μ (actualTargetBackground S T) p from rfl,hT]
    have H:=hco.1
    change η/10*(2*targetPotential (actualTargetBackground S T) p+
      (∑i:Fin 2,(d S.μ i (nativeAxisLogLapse S) p)^2)+
      (∑i:Fin 2,(targetB S.μ (actualTargetBackground S T) i p)^2)+
      (∑i:Fin 2,(d S.μ i (nativeAxisNormalizedTwist S T north) p)^2))≤_ at H
    rw [hEq]
    nlinarith only [H,mul_nonneg (show 0≤η/10 by positivity) hQ]
  have haEven:a∘polarAffine 0 0 true=a:=
    axis_native_even S north c (nativeAxisLogLapse S) (fun x y=>by
      have U:=S.u₀_reflected x y
      unfold nativeAxisLogLapse TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.U
      exact ⟨by rw [U.2.2.1],by rw [U.2.2.2]⟩)
  have hbEven:b∘polarAffine 0 0 true=b:=
    axis_native_even S north c (nativeAxisNormalizedTwist S T north)
      (fun x y=>(nativeAxisNormalizedTwist_reflected S T north x y).2.2)
  have hVEven:V∘polarAffine 0 0 true=V:=
    axis_native_even S north c (targetTwistEnergy S.μ (actualTargetBackground S T))
      (native_regular_target_twist_Y_reflected S T)
  have hCont(z:E₂)(hz:z∈nativeOpenAxisChartDomain S c Real.pi):ContinuousAt E z:=by
    have hs:=native_axis_regular_chart_smoothAt S T north c hz
    have haG:ContinuousAt (fun w=>‖planarGradient a w‖^2) z:=by
      simp_rw [planarGradient_norm_fderiv]
      exact ((hs.1.fderiv_right (m:=∞) (by simp)).continuousAt.norm.pow 2)
    have hbG:ContinuousAt (fun w=>‖planarGradient b w‖^2) z:=by
      simp_rw [planarGradient_norm_fderiv]
      exact ((hs.2.fderiv_right (m:=∞) (by simp)).continuousAt.norm.pow 2)
    exact (haG.add hbG).add
      (((native_regular_target_twist_smooth S T).comp (nativeOpenAxisChart_smooth S north c)).continuous.continuousAt)
  change η/10*E z≤ -Δ W z
  by_cases hy:0<z 1
  · exact hPos z hz hy
  by_cases hn:z 1<0
  · let z':=polarAffine 0 0 true z
    have hz':z'∈nativeOpenAxisChartDomain S c δ:=nativeOpenAxisChartDomain_reflected S c δ hz
    have hy':0<z' 1:=by dsimp [z']; rw [(polarAffine_coords 0 0 true z).2]; simpa using neg_pos.mpr hn
    have hE:E z'=E z:=by
      obtain ⟨ha,hb⟩:=native_axis_regular_chart_smoothAt S T north c (hDom z' hz')
      change ‖planarGradient a z'‖^2+‖planarGradient b z'‖^2+V z'=
        ‖planarGradient a z‖^2+‖planarGradient b z‖^2+V z
      simp_rw [planarGradient_norm_fderiv]
      rw [←polarAffine_fderiv_norm 0 0 true (ha.differentiableAt (by simp)),
        ←polarAffine_fderiv_norm 0 0 true (hb.differentiableAt (by simp)),haEven,hbEven]
      exact congrArg _ (congrFun hVEven z)
    have H:=hPos z' hz' hy'
    rw [hE,nativeOpenAxisReflected_laplacian_even S T north c B (hDom z hz)] at H
    exact H
  have hy0:z 1=0:=le_antisymm (le_of_not_gt hy) (le_of_not_gt hn)
  let γ:ℝ→E₂:=fun t=>z+t • stdBasis 1
  have hγ:Continuous γ:=continuous_const.add (continuous_id.smul continuous_const)
  have hγ0:γ 0=z:=by simp [γ]
  have hlim:Tendsto γ (𝓝[>] (0:ℝ)) (𝓝 z):=by
    rw [←hγ0]
    exact hγ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlo:=((hCont z (hDom z hz)).tendsto.comp hlim).const_mul (η/10)
  have hup:=((nativeOpenAxisReflected_laplacian_continuousAt S T north c B (hDom z hz)).tendsto.comp hlim).neg
  apply le_of_tendsto_of_tendsto hlo hup
  filter_upwards [hlim.eventually ((nativeOpenAxisChartDomain_open S c δ).mem_nhds hz),
    (self_mem_nhdsWithin : Ioi (0:ℝ)∈𝓝[>] (0:ℝ))] with t ht htp
  exact hPos (γ t) ht (by simpa [γ,stdBasis,hy0] using htp)

/-- True regular gradients and the exact target twist energy on
the signed physical disk. Uniformity is conditional only on the
explicit raw normalization ceiling and geometric collar inputs. -/
theorem nativeOpenAxis_regular_disk_energy_bounds {r0 δ B Mmax:ℝ}
    (hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)(hδ:0<δ)(hδπ:δ<Real.pi)
    (hB:0≤B)(hMmax:0≤Mmax):
    ∃N≥0,∀(S:Space)(T:GlobalTwist S)(north:Bool)(c:ℝ),
      r0≤S.μ*Real.pi/2→
      r0/4≤c→c≤S.μ*Real.pi-r0/4→
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist S T north p|≤B)→
      nativePolarNormalization S T r0 δ B (r0/4)≤Mmax→
      let R:=r0/128
      let a:=nativeAxisLogLapse S∘nativeOpenAxisChart S north c
      let b:=nativeAxisNormalizedTwist S T north∘nativeOpenAxisChart S north c
      let V:=targetTwistEnergy S.μ (actualTargetBackground S T)∘nativeOpenAxisChart S north c
      let K:=ball (0:E₂) (3*R)
      ContDiffOn ℝ ∞ a (ball 0 (4*R))∧ContDiffOn ℝ ∞ b (ball 0 (4*R))∧ContDiff ℝ ∞ V∧
      IntegrableOn (fun z=>‖planarGradient a z‖^2) K∧
      IntegrableOn (fun z=>‖planarGradient b z‖^2) K∧IntegrableOn V K∧
      (∫z in K,‖planarGradient a z‖^2+‖planarGradient b z‖^2+V z)≤N∧
      (∫z in K,‖planarGradient a z‖^2)≤N∧
      (∫z in K,‖planarGradient b z‖^2)≤N∧
      (∫z in K,V z)≤N:=by
  obtain ⟨N₀,hN₀,Hraw⟩:=nativeOpenAxis_raw_disk_moments hr hry hrδ hδ hδπ hB hMmax
  let η:=axisSquareEta B
  have hη:0<η:=axisSquareEta_pos B
  let N:=10/η*N₀
  have hN:0≤N:=by dsimp [N]; positivity
  refine ⟨N,hN,?_⟩
  intro S T north c hrx hc hc' hb hMM
  let R:=r0/128
  have hR:0<R:=by dsimp [R]; positivity
  let chart:=nativeOpenAxisChart S north c
  let W:=nativeOpenAxisReflectedW S T north c B
  let a:=nativeAxisLogLapse S∘chart
  let b:=nativeAxisNormalizedTwist S T north∘chart
  let V:=targetTwistEnergy S.μ (actualTargetBackground S T)∘chart
  let K:=ball (0:E₂) (3*R)
  let Kc:=closedBall (0:E₂) (4*R)
  let Ea:=fun z=>‖planarGradient a z‖^2
  let Eb:=fun z=>‖planarGradient b z‖^2
  let E:=fun z=>Ea z+Eb z+V z
  have hDom(z:E₂)(hz:z∈Kc):z∈nativeOpenAxisChartDomain S c δ:=by
    have hzN:‖z‖≤4*R:=by simpa only [Kc,mem_closedBall,dist_zero_right] using hz
    have H(i:Fin 2):|z i|≤4*R:=
      (show |z i|≤‖z‖ by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z i).trans hzN
    obtain ⟨hx,hx'⟩:=abs_le.mp (H 0)
    change 0<c+z 0∧c+z 0<S.μ*Real.pi∧|z 1|<δ
    dsimp [R] at hx hx'
    have hY:=H 1
    dsimp [R] at hY
    exact ⟨by linarith [hc,hr],by linarith [hc',hr],by linarith [hrδ,hr]⟩
  have hs(z:E₂)(hz:z∈Kc):ContDiffAt ℝ ∞ a z∧ContDiffAt ℝ ∞ b z:=
    native_axis_regular_chart_smoothAt S T north c
      ⟨(hDom z hz).1,(hDom z hz).2.1,(hDom z hz).2.2.trans hδπ⟩
  have ha:ContDiffOn ℝ ∞ a (ball 0 (4*R)):=fun z hz=>(hs z (ball_subset_closedBall hz)).1.contDiffWithinAt
  have hbₛ:ContDiffOn ℝ ∞ b (ball 0 (4*R)):=fun z hz=>(hs z (ball_subset_closedBall hz)).2.contDiffWithinAt
  have hV:ContDiff ℝ ∞ V:=(native_regular_target_twist_smooth S T).comp (nativeOpenAxisChart_smooth S north c)
  have hEa:ContinuousOn Ea Kc:=by
    intro z hz
    dsimp [Ea]
    simp_rw [planarGradient_norm_fderiv]
    exact (((hs z hz).1.fderiv_right (m:=∞) (by simp)).continuousAt.norm.pow 2).continuousWithinAt
  have hEb:ContinuousOn Eb Kc:=by
    intro z hz
    dsimp [Eb]
    simp_rw [planarGradient_norm_fderiv]
    exact (((hs z hz).2.fderiv_right (m:=∞) (by simp)).continuousAt.norm.pow 2).continuousWithinAt
  have hKsub:K⊆Kc:=fun z hz=>ball_subset_closedBall ((ball_subset_ball (by linarith) : ball (0:E₂) (3*R)⊆ball 0 (4*R)) hz)
  have hKc:IsCompact Kc:=isCompact_closedBall _ _
  have ia:IntegrableOn Ea K:=(hEa.integrableOn_compact hKc).mono_set hKsub
  have ib:IntegrableOn Eb K:=(hEb.integrableOn_compact hKc).mono_set hKsub
  have iV:IntegrableOn V K:=(hV.continuous.continuousOn.integrableOn_compact hKc).mono_set hKsub
  have iE:IntegrableOn E K:=(ia.add ib).add iV
  have hV0(z:E₂):0≤V z:=by
    change 0≤targetTwistEnergy S.μ (actualTargetBackground S T) (chart z)
    rw [targetTwistEnergy_eq_sum_B]
    exact Finset.sum_nonneg fun _ _=>sq_nonneg _
  have hraw:=Hraw S T north c hrx hc hc' hb hMM
  have hLap:=hraw.2.2.1
  change IntegrableOn (fun z=>|Δ W z|) K volume∧(∫z in K,|Δ W z|)≤N₀ at hLap
  have hPoint(z:E₂)(hz:z∈K):E z≤(10/η)*|Δ W z|:=by
    have H:=native_axis_regular_coercive_reflected S T north c hδπ hB (hb north)
      (hDom z (hKsub hz))
    change η/10*E z≤ -Δ W z at H
    calc
      _≤(-Δ W z)/(η/10):=(le_div_iff₀ (by positivity)).mpr (by simpa only [mul_comm] using H)
      _=(10/η)*(-Δ W z):=by field_simp [hη.ne']
      _≤(10/η)*|Δ W z|:=mul_le_mul_of_nonneg_left (neg_le_abs _) (by positivity)
  have hEB:(∫z in K,E z)≤N:=by
    calc
      _≤∫z in K,(10/η)*|Δ W z|:=
        setIntegral_mono_on iE (hLap.1.const_mul _) measurableSet_ball hPoint
      _=(10/η)*(∫z in K,|Δ W z|):=integral_const_mul _ _
      _≤N:=mul_le_mul_of_nonneg_left hLap.2 (by positivity)
  have hAa:(∫z in K,Ea z)≤N:=
    (setIntegral_mono_on ia iE measurableSet_ball (fun z _=>by
      dsimp [E,Ea,Eb]; linarith [sq_nonneg ‖planarGradient b z‖,hV0 z])).trans hEB
  have hAb:(∫z in K,Eb z)≤N:=
    (setIntegral_mono_on ib iE measurableSet_ball (fun z _=>by
      dsimp [E,Ea,Eb]; linarith [sq_nonneg ‖planarGradient a z‖,hV0 z])).trans hEB
  have hAV:(∫z in K,V z)≤N:=
    (setIntegral_mono_on iV iE measurableSet_ball (fun z _=>by dsimp [E,Ea,Eb]; linarith [sq_nonneg ‖planarGradient a z‖,sq_nonneg ‖planarGradient b z‖])).trans hEB
  exact ⟨ha,hbₛ,hV,ia,ib,iV,hEB,hAa,hAb,hAV⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
