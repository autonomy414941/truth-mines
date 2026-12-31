module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.RadialReflection
import Mathlib.Tactic

/-! # Genuine normal distance at reflected regular boundaries -/
@[expose] public noncomputable section
open Filter Set Metric
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
local notation "Plane" => (ℝ × ℝ)
namespace ConformalNormalChart
variable {μ:ℝ} {a:Plane→ℝ} {p:Plane} {hm:μ≠0} {ha:ContDiff ℝ ∞ a}
variable (N:ConformalNormalChart hm a ha p)

/-- Uniformly small velocity on all short radial geodesics follows from
the smooth native exponential map, not an independent velocity
assumption on a geodesic. -/
theorem small_radial_velocity {C:ℝ} (C0:0<C) :
    ∃r:ℝ,0<r ∧ ∀v:Plane,‖v‖<r →
      v∈N.exp.source ∧ (2:ℝ)•v∈N.exp.source ∧
      (∀t∈Icc (0:ℝ) 1,‖deriv (fun s:ℝ=>N.exp (s•v)) t‖≤C) := by
  have zs:(0:Plane)∈N.exp.source:=by rw [N.source];exact mem_ball_self N.positive
  let K:=‖fderiv ℝ N.exp (0:Plane)‖+1
  have K0:0<K:=by dsimp [K];positivity
  have C1:ContinuousAt (fun z=>‖fderiv ℝ N.exp z‖) (0:Plane):=
    ((N.smooth.contDiffAt (N.exp.open_source.mem_nhds zs)).continuousAt_fderiv (by simp)).norm
  have E:∀ᶠ z in 𝓝 (0:Plane),‖fderiv ℝ N.exp z‖<K :=
    C1.tendsto.eventually (eventually_lt_nhds (lt_add_one _))
  obtain ⟨b,b0,bb⟩:=Metric.mem_nhds_iff.mp E
  let r:=min (N.r/2) (min b (C/K))
  have r0:0<r:=lt_min (half_pos N.positive) (lt_min b0 (div_pos C0 K0))
  refine ⟨r,r0,fun v hv=>?_⟩
  have vr:‖v‖<N.r/2:=hv.trans_le (min_le_left _ _)
  refine ⟨?_,?_,?_⟩
  · rw [N.source,mem_ball,dist_zero_right]
    linarith only [vr,N.positive]
  · rw [N.source,mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num:(0:ℝ)<2)]
    linarith only [vr]
  · intro t ht
    have tv:‖t•v‖≤‖v‖:=by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    have ts:t•v∈N.exp.source:=by
      rw [N.source,mem_ball,dist_zero_right]
      exact tv.trans_lt (vr.trans (half_lt_self N.positive))
    have B:‖fderiv ℝ N.exp (t•v)‖<K:=bb (by
      rw [mem_ball,dist_zero_right]
      exact tv.trans_lt (hv.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
    have D:HasDerivAt (fun s:ℝ=>N.exp (s•v)) (fderiv ℝ N.exp (t•v) v) t:=
      ((N.smooth.contDiffAt (N.exp.open_source.mem_nhds ts)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
        (by simpa using (hasDerivAt_id t).smul_const v)
    rw [D.deriv]
    calc _ ≤ ‖fderiv ℝ N.exp (t•v)‖*‖v‖:=(fderiv ℝ N.exp (t•v)).le_opNorm v
         _ ≤ K*‖v‖:=mul_le_mul_of_nonneg_right B.le (norm_nonneg _)
         _ ≤ C:=by
           have H:‖v‖<C/K:=hv.trans_le ((min_le_right _ _).trans (min_le_right _ _))
           have L:‖v‖*K<C:=(lt_div_iff₀ K0).1 H
           linarith only [L, mul_comm K ‖v‖]

/-- Near a regular reflected edge, the actual intrinsic distance is
exactly the normal radial distance. All curves in the entire closed
domain, even those leaving the local chart, enter its lower bound. -/
theorem exact_reflected_normal_distance_near (hμ:0<μ) {F:Fields} {D O:Set Plane}
    (hD:Convex ℝ D) (hK:IsCompact D) (hF:ContinuousOn (completionDensity F) D)
    (hO:IsOpen O) (hpO:p∈O) (hpD:p∈D)
    (positive:∀z∈O∩D,0<F.axial z) (same:EqOn a F.k (O∩D))
    {edge L B:ℝ} (L0:0≤L) (B0:0≤B)
    {left:Bool} (half:∀z∈O,z∈D↔if left then edge≤z.1 else z.1≤edge)
    (derivBound:∀z∈O,‖fderiv ℝ a z‖≤L)
    (normalBound:∀z∈O,|orbitD 0 a z|≤B*|z.1-edge|) :
    ∀ᶠ q in 𝓝[D] p, q∈O∩D ∧ q∈N.exp.target ∧
      (∀t∈Icc (0:ℝ) 1,N.exp (t•N.exp.symm q)∈O∩D) ∧
      finiteAreaDistance μ F D p q=radialNorm μ a p (N.exp.symm q) := by
  let M:=2*L+(1+μ⁻¹^2)*B+1
  have M0:1≤M:=by
    dsimp [M]
    linarith only [show 0≤2*L+(1+μ⁻¹^2)*B by positivity]
  let C:=1/(4*M)
  have C0:0<C:=by dsimp [C];positivity
  have C1:C≤1:=by
    dsimp [C]
    exact (div_le_iff₀ (by positivity)).2 (by nlinarith only [M0])
  have tiny:2*(2*L*C+(1+μ⁻¹^2)*C ^ 2*B)<1:=by
    have Q:0≤(1+μ⁻¹^2)*B:=by positivity
    have H:0≤C-C ^ 2:=by nlinarith only [mul_nonneg C0.le (sub_nonneg.mpr C1)]
    have b:=mul_nonneg Q H
    have CM:C*M=1/4:=by dsimp [C];field_simp [(show M≠0 by positivity)]
    dsimp only [M] at CM
    nlinarith only [b,CM,C0]
  obtain ⟨r,r0,vel⟩:=N.small_radial_velocity C0
  obtain ⟨R,hR,h⟩:=N.exact_radial_distance_relative hμ hD hK hF hO hpO hpD positive same
  have zS:(0:Plane)∈N.exp.source:=by rw [N.source];exact mem_ball_self N.positive
  have pT:p∈N.exp.target:=Eq.mp (congrArg (fun x=>x∈N.exp.target) N.base) (N.exp.map_source zS)
  have log0:N.exp.symm p=0:=(congrArg N.exp.symm N.base.symm).trans (N.exp.left_inv zS)
  have hlog:ContinuousAt N.exp.symm p:=N.exp.continuousAt_symm pT
  have H1:∀ᶠ q in 𝓝[D] p,‖N.exp.symm q‖<r :=
    (hlog.norm.tendsto.eventually (eventually_lt_nhds (by rwa [log0,norm_zero]))).filter_mono nhdsWithin_le_nhds
  have cf:ContinuousAt (fun q=>radialNorm μ a p (N.exp.symm q)) p :=
    (((conformalAreaPair μ a p).continuous.continuousAt.comp hlog).clm_apply hlog).sqrt
  have h0:radialNorm μ a p (N.exp.symm p)=0:=by rw [log0];simp [radialNorm]
  have H2:∀ᶠ q in 𝓝[D] p,radialNorm μ a p (N.exp.symm q)<R :=
    (cf.tendsto.eventually (eventually_lt_nhds (by rwa [h0]))).filter_mono nhdsWithin_le_nhds
  have H3:∀ᶠ q in 𝓝[D] p,q∈O∩D :=
    inter_mem (Filter.Eventually.filter_mono nhdsWithin_le_nhds (hO.mem_nhds hpO : ∀ᶠ z in 𝓝 p,z∈O)) self_mem_nhdsWithin
  have H4:∀ᶠ q in 𝓝[D] p,q∈N.exp.target :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (N.exp.open_target.mem_nhds pT : ∀ᶠ z in 𝓝 p,z∈N.exp.target)
  filter_upwards [H1,H2,H3,H4] with q qr qR qOD qT
  let v:=N.exp.symm q
  obtain ⟨vS,v2,V⟩:=vel v qr
  obtain ⟨path,dist⟩:=h v vS qR.le
  have qeq:N.exp v=q:=N.exp.right_inv qT
  have side:=N.radial_arc_halfplane vS v2 L0 B0 C0.le (left:=left)
    ((half p hpO).1 hpD) (qeq.symm ▸ (half q qOD.1).1 qOD.2) tiny
    (fun t ht=>derivBound _ (path t ht)) (fun t ht=>normalBound _ (path t ht)) V
  have pD(t:ℝ)(ht:t∈Icc 0 1):N.exp (t•v)∈D:=(half _ (path t ht)).2 (side t ht)
  exact ⟨qOD,qT,fun t ht=>⟨path t ht,pD t ht⟩,by simpa only [qeq] using dist pD⟩

end ConformalNormalChart
end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
