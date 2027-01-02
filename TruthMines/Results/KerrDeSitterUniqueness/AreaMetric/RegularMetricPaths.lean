module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.DistanceRealizingArcs
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Tactic

/-! # Regular distance-realizing paths in the orbit domain

A length-pseudometric isometry is continuous in the original chart at
each point of positive area density. To determine its incoming or
outgoing geodesic direction, compare neighboring points through the
actual local Gauss charts. The equality case on the short intermediate
smooth arc determines the normal coordinate direction without assuming
differentiability of the original distance-realizing parametrization. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Set Metric
open scoped ENNReal Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
local notation "Plane" => (ℝ × ℝ)

theorem regular_isometry_continuousAt {μ:ℝ} (hm:0<μ) {F:Fields} {D:Set Plane}
    (hD:Convex ℝ D) (hK:IsCompact D) (hF:ContinuousOn (completionDensity F) D)
    {I:Set ℝ} (hI:IsOpen I) {γ:ℝ→Plane}
    (image:MapsTo γ I D)
    (isom:∀s∈I,∀t∈I,finiteAreaDistance μ F D (γ s) (γ t)=|s-t|)
    {t:ℝ} (ht:t∈I) (positive:completionDensity F (γ t)≠0) :
    ContinuousAt γ t := by
  obtain ⟨δ,K,d0,k0,H⟩:=regular_areaDistance_controls_coordinates hm hD hK hF (image ht) positive
  apply Metric.continuousAt_iff.2
  intro ε e0
  obtain ⟨r,r0,rI⟩:=Metric.mem_nhds_iff.mp (hI.mem_nhds ht)
  refine ⟨min r (min δ (ε/K)),lt_min r0 (lt_min d0 (div_pos e0 k0)),fun s hs=>?_⟩
  have hsr:dist s t<r:=hs.trans_le (min_le_left _ _)
  have hsi:s∈I:=rI hsr
  have hsd:dist s t<δ:=hs.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hse:dist s t<ε/K:=hs.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have eq:finiteAreaDistance μ F D (γ t) (γ s)=dist s t := by
    rw [isom t ht s hsi,Real.dist_eq,abs_sub_comm]
  have S:=H (γ s) (image hsi) (by rwa [eq])
  rw [eq,dist_comm (γ t)] at S
  exact S.trans_lt (by rw [mul_comm];exact (lt_div_iff₀ k0).1 hse)

/-- Local exactness of native radial arcs in the original domain. This
follows from Gauss calibration in a regular interior neighborhood, or
from the proved short reflection theorem at a regular boundary. -/
def HasLocalRadialDistance {μ:ℝ} {a:Plane→ℝ} (hm:μ≠0) (ha:ContDiff ℝ ∞ a)
    (F:Fields) (D:Set Plane) (q:Plane) : Prop :=
  ∀ M:ConformalNormalChart hm a ha q,
    ∀ᶠ z in 𝓝[D] q, z∈D ∧ z∈M.exp.target ∧
      (∀t∈Icc (0:ℝ) 1,M.exp (t•M.exp.symm z)∈D) ∧
      finiteAreaDistance μ F D q z=radialNorm μ a q (M.exp.symm z)

namespace ConformalNormalChart
variable {μ : ℝ} {a : Plane→ℝ} {p : Plane} {hm : μ≠0} {ha : ContDiff ℝ ∞ a}
variable (N : ConformalNormalChart hm a ha p)

/-- Shrink the genuine local radial formula into any open chart
neighborhood, including if the center lies on a reflected edge. -/
theorem relative_exact_in_open {F:Fields} {D O:Set Plane}
    (hO:IsOpen O) (hpO:p∈O)
    (near:∀ᶠ q in 𝓝[D] p, q∈D ∧ q∈N.exp.target ∧
      (∀t∈Icc (0:ℝ) 1,N.exp (t•N.exp.symm q)∈D) ∧
      finiteAreaDistance μ F D p q=radialNorm μ a p (N.exp.symm q)) :
    ∀ᶠ q in 𝓝[D] p,q∈O∩D ∧ q∈N.exp.target ∧
      (∀t∈Icc (0:ℝ) 1,N.exp (t•N.exp.symm q)∈O∩D) ∧
      finiteAreaDistance μ F D p q=radialNorm μ a p (N.exp.symm q) := by
  have zS:(0:Plane)∈N.exp.source:=by rw [N.source];exact mem_ball_self N.positive
  have pT:p∈N.exp.target:=Eq.mp (congrArg (fun x=>x∈N.exp.target) N.base) (N.exp.map_source zS)
  have log0:N.exp.symm p=0:=(congrArg N.exp.symm N.base.symm).trans (N.exp.left_inv zS)
  have pre:∀ᶠ v in 𝓝 (0:Plane),N.exp v∈O :=
    (N.exp.continuousAt zS).tendsto.eventually (by simpa only [N.base] using (show ∀ᶠ q in 𝓝 p,q∈O from hO.mem_nhds hpO))
  obtain ⟨r,r0,br⟩:=Metric.mem_nhds_iff.mp pre
  have P:∀ᶠ q in 𝓝[D] p,‖N.exp.symm q‖<r :=
    ((N.exp.continuousAt_symm pT).norm.tendsto.eventually
      (eventually_lt_nhds (by rwa [log0,norm_zero]))).filter_mono nhdsWithin_le_nhds
  filter_upwards [near,P] with q ⟨qD,qT,path,dist⟩ qr
  have Opath(t:ℝ)(ht:t∈Icc 0 1):N.exp (t•N.exp.symm q)∈O:=by
    apply br
    rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt qr
  have qO:q∈O:=by simpa only [one_smul,N.exp.right_inv qT] using Opath 1 (right_mem_Icc.2 zero_le_one)
  exact ⟨⟨qO,qD⟩,qT,fun t ht=>⟨Opath t ht,path t ht⟩,dist⟩

/-- Once the center and radial distance are fixed, an isometric path
in a genuine normal neighborhood has locally constant direction,
even before regularity of that path has been established. -/
theorem isometry_direction_eventually_eq (hμ:0<μ) {F:Fields} {D O:Set Plane}
    (hD:Convex ℝ D) (hK:IsCompact D) (hF:ContinuousOn (completionDensity F) D)
    (hp:p∈D) (hO:IsOpen O) (OT:O∩D⊆N.exp.target)
    (positive:∀z∈O∩D,0<F.axial z) (same:EqOn a F.k (O∩D))
    (localDist:∀q∈O∩D,HasLocalRadialDistance hm ha F D q)
    (radial:∀z∈O∩D,finiteAreaDistance μ F D p z=radialNorm μ a p (N.exp.symm z))
    {I:Set ℝ} (hI:IsOpen I) {γ:ℝ→Plane} (image:MapsTo γ I (O∩D))
    (isom:∀s∈I,∀t∈I,finiteAreaDistance μ F D (γ s) (γ t)=|s-t|)
    {t0:ℝ} (after:∀t∈I,t0<t)
    (distCenter:∀t∈I,finiteAreaDistance μ F D p (γ t)=t-t0)
    {s:ℝ}(hs:s∈I) :
    ∀ᶠ t in 𝓝 s, (t-t0)⁻¹•N.exp.symm (γ t)=(s-t0)⁻¹•N.exp.symm (γ s) := by
  let q:=γ s
  have qO:q∈O∩D:=image hs
  have qD:=qO.2
  have qPos:completionDensity F q≠0:=by
    unfold completionDensity
    exact mul_ne_zero (positive q qO).ne' (Real.exp_pos _).ne'
  have c:ContinuousAt γ s:=regular_isometry_continuousAt hμ hD hK hF hI
    (fun t ht=>(image ht).2) isom hs qPos
  obtain ⟨M⟩:=exists_conformalNormalChart hm a ha q
  have near:=M.relative_exact_in_open hO qO.1 (localDist q qO M)
  have ct: Tendsto γ (𝓝 s) (𝓝[D] q):=tendsto_nhdsWithin_iff.2
    ⟨c.tendsto,Filter.Eventually.mono (show ∀ᶠ t in 𝓝 s,t∈I from hI.mem_nhds hs) (fun t ht=>(image ht).2)⟩
  have H:∀ᶠ t in 𝓝 s,γ t∈O∩D ∧ γ t∈M.exp.target ∧
      (∀u∈Icc (0:ℝ) 1,M.exp (u•M.exp.symm (γ t))∈O∩D) ∧
      finiteAreaDistance μ F D q (γ t)=radialNorm μ a q (M.exp.symm (γ t)):=
    ct.eventually near
  filter_upwards [hI.mem_nhds hs,H] with t ht ⟨tO,tT,path,dist⟩
  let v:=M.exp.symm (γ t)
  let β:=fun u:ℝ=>M.exp (u•v)
  have hv:v∈M.exp.source:=M.exp.map_target tT
  have b0:β 0=q:=by simp [β,M.base]
  have b1:β 1=γ t:=by simp [β,v,M.exp.right_inv tT]
  obtain ⟨reg,energy⟩:=M.radial_arc_regular_energy hv
  have speed(u:ℝ)(hu:u∈Icc (0:ℝ) 1):areaSpeed μ F (β u) (deriv β u)=|t-s| := by
    have E:=energy u hu
    rw [pair_eval,same (path u hu)] at E
    change areaMetric μ F (β u) (deriv β u) (deriv β u)=_ at E
    rw [←areaSpeed_sq μ F (positive _ (path u hu))] at E
    have Q:Real.sqrt (conformalAreaPair μ a q v v)=|t-s| := by
      change radialNorm μ a q v=_
      rw [←dist,isom s hs t ht,abs_sub_comm]
    rw [←E,Real.sqrt_sq (areaSpeed_nonneg μ F _ _)] at Q
    exact Q
  have d0:finiteAreaDistance μ F D p (β 0)=s-t0:=by rw [b0];exact distCenter s hs
  have d1:finiteAreaDistance μ F D p (β 1)=(s-t0)+(t-s):=by rw [b1,distCenter t ht];ring
  have short:finiteAreaDistance μ F D (β 0) (β 1)=|t-s| := by rw [b0,b1,isom s hs t ht,abs_sub_comm]
  have ray:=N.minimizing_arc_same_ray hD hK hF hp reg
    (fun u hu=>(path u hu).2) (fun u hu=>OT (path u hu))
    (fun u hu=>positive _ (path u hu)) (fun u hu=>same (path u hu))
    (fun u hu=>radial _ (path u hu))
    (sub_pos.mpr (after s hs)) (show 0<(s-t0)+(t-s) by linarith only [after t ht])
    d0 d1 short speed
  change N.exp.symm (β 1)=((s-t0+(t-s))/(s-t0))•N.exp.symm (β 0) at ray
  rw [b0,b1] at ray
  rw [ray,smul_smul]
  congr 1
  field_simp [(sub_pos.mpr (after s hs)).ne',(sub_pos.mpr (after t ht)).ne']
  ring

/-- The same direction persists on an entire connected open interval
of regular points, including the case of a merely metric isometry. -/
theorem isometry_direction_constant (hμ:0<μ) {F:Fields} {D O:Set Plane}
    (hD:Convex ℝ D) (hK:IsCompact D) (hF:ContinuousOn (completionDensity F) D)
    (hp:p∈D) (hO:IsOpen O) (OT:O∩D⊆N.exp.target)
    (positive:∀z∈O∩D,0<F.axial z) (same:EqOn a F.k (O∩D))
    (localDist:∀q∈O∩D,HasLocalRadialDistance hm ha F D q)
    (radial:∀z∈O∩D,finiteAreaDistance μ F D p z=radialNorm μ a p (N.exp.symm z))
    {I:Set ℝ} (hI:IsOpen I) (conn:IsPreconnected I) {γ:ℝ→Plane} (image:MapsTo γ I (O∩D))
    (isom:∀s∈I,∀t∈I,finiteAreaDistance μ F D (γ s) (γ t)=|s-t|)
    {t0:ℝ} (after:∀t∈I,t0<t)
    (distCenter:∀t∈I,finiteAreaDistance μ F D p (γ t)=t-t0)
    {s:ℝ}(hs:s∈I) :
    ∀t∈I,γ t=N.exp ((t-t0)•((s-t0)⁻¹•N.exp.symm (γ s))) := by
  let u:ℝ→Plane:=fun t=>(t-t0)⁻¹•N.exp.symm (γ t)
  let f:I→Plane:=fun t=>u t.val
  let _ : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp conn
  have locally:IsLocallyConstant f := (IsLocallyConstant.iff_eventually_eq f).2 fun t=>by
    have E:=N.isometry_direction_eventually_eq hμ hD hK hF hp hO OT positive same localDist radial hI image
      isom after distCenter t.property
    exact continuous_subtype_val.continuousAt.tendsto.eventually E
  intro t ht
  have e:u t=u s := locally.apply_eq_of_preconnectedSpace ⟨t,ht⟩ ⟨s,hs⟩
  have P:=congrArg (fun x:Plane=>(t-t0)•x) e
  change (t-t0)•((t-t0)⁻¹•N.exp.symm (γ t))=_ at P
  rw [smul_smul,mul_inv_cancel₀ (sub_pos.mpr (after t ht)).ne',one_smul] at P
  rw [←P,N.exp.right_inv (OT (image ht))]


/-- A regular point of any distance-isometric parametrization has genuine
unit normal rays on both sides. The no-corner argument joins these rays
in the next module; at this stage no differentiability at the joining
point is assumed. -/
theorem isometry_two_normal_rays (hμ:0<μ) {F:Fields} {D O:Set Plane}
    (hD:Convex ℝ D) (hK:IsCompact D) (hF:ContinuousOn (completionDensity F) D)
    (hO:IsOpen O) (hpO:p∈O∩D)
    (positive:∀z∈O∩D,0<F.axial z) (same:EqOn a F.k (O∩D))
    (localDist:∀q∈O∩D,HasLocalRadialDistance hm ha F D q)
    {I:Set ℝ} (hI:IsOpen I) {γ:ℝ→Plane} (image:MapsTo γ I D)
    (isom:∀s∈I,∀t∈I,finiteAreaDistance μ F D (γ s) (γ t)=|s-t|)
    {t:ℝ}(ht:t∈I) (center:γ t=p) :
    ∃δ:ℝ,0<δ ∧ ∃u v:Plane,
      conformalAreaPair μ a p u u=1 ∧ conformalAreaPair μ a p v v=1 ∧
      (∀s∈Ioo (0:ℝ) δ,γ (t+s)=N.exp (s•u) ∧ γ (t-s)=N.exp (s•v)) := by
  have qp:completionDensity F (γ t)≠0 := by
    rw [center]
    exact mul_ne_zero (positive _ hpO).ne' (Real.exp_pos _).ne'
  have ct:=regular_isometry_continuousAt hμ hD hK hF hI image isom ht qp
  have near:=N.relative_exact_in_open hO hpO.1 (localDist p hpO N)
  obtain ⟨U,U0,hU⟩:=mem_nhdsWithin_iff_exists_mem_nhds_inter.mp near
  obtain ⟨W,wW,hW,wp⟩:=_root_.mem_nhds_iff.1 U0
  have Wp(z:Plane)(hz:z∈W∩D):z∈O∩D ∧ z∈N.exp.target ∧
      finiteAreaDistance μ F D p z=radialNorm μ a p (N.exp.symm z) := by
    have H:=hU ⟨wW hz.1,hz.2⟩
    exact ⟨H.1,H.2.1,H.2.2.2⟩
  have E : {s | γ s∈W ∧ s∈I}∈𝓝 t := by
    exact inter_mem (ct.preimage_mem_nhds (hW.mem_nhds (center.symm ▸ wp))) (hI.mem_nhds ht)
  obtain ⟨δ,d0,bδ⟩:=Metric.mem_nhds_iff.1 E
  let J:=Ioo (0:ℝ) δ
  let s0:=δ/2
  have hS:s0∈J:=⟨half_pos d0,half_lt_self d0⟩
  have rays (σ:ℝ)(hσ:|σ|=1):
      ∃u:Plane,conformalAreaPair μ a p u u=1 ∧ ∀s∈J,γ (t+σ*s)=N.exp (s•u) := by
    let β:=fun s:ℝ=>γ (t+σ*s)
    have H(s:ℝ)(hs:s∈J):β s∈W ∧ t+σ*s∈I := by
      apply bδ
      rw [mem_ball,Real.dist_eq]
      have zz:|(t+σ*s)-t|=s:=by rw [show (t+σ*s)-t=σ*s by ring,abs_mul,hσ,one_mul,abs_of_pos hs.1]
      rw [zz];exact hs.2
    have im:MapsTo β J (W∩D):=fun s hs=>⟨(H s hs).1,image ((H s hs).2)⟩
    have iso(s:ℝ)(hs:s∈J)(r:ℝ)(hr:r∈J):
        finiteAreaDistance μ F D (β s) (β r)=|s-r| := by
      rw [show β s=γ (t+σ*s) from rfl,show β r=γ (t+σ*r) from rfl,
        isom _ (H s hs).2 _ (H r hr).2,
        show t+σ*s-(t+σ*r)=σ*(s-r) by ring,abs_mul,hσ,one_mul]
    have centerDist(s:ℝ)(hs:s∈J):finiteAreaDistance μ F D p (β s)=s-0 := by
      rw [←center,show β s=γ (t+σ*s) from rfl,isom t ht _ (H s hs).2,
        show t-(t+σ*s)= -(σ*s) by ring,abs_neg,abs_mul,hσ,one_mul,abs_of_pos hs.1,sub_zero]
    let u:Plane:=s0⁻¹•N.exp.symm (β s0)
    have r := N.isometry_direction_constant hμ hD hK hF hpO.2 hW
      (fun z hz=>(Wp z hz).2.1)
      (fun z hz=>positive z (Wp z hz).1) (fun z hz=>same (Wp z hz).1)
      (fun z hz=>localDist z (Wp z hz).1) (fun z hz=>(Wp z hz).2.2) isOpen_Ioo (convex_Ioo (0:ℝ) δ).isPreconnected
      im iso (t0:=0) (fun s hs=>hs.1) centerDist hS
    have R:radialNorm μ a p (N.exp.symm (β s0))=s0 := by
      rw [←(Wp _ (im hS)).2.2,centerDist s0 hS,sub_zero]
    have R2:=Real.sq_sqrt (pair_nonneg μ a p (N.exp.symm (β s0)))
    change (radialNorm μ a p (N.exp.symm (β s0)))^2=_ at R2
    rw [R] at R2
    have un:conformalAreaPair μ a p u u=1 := by
      change conformalAreaPair μ a p (s0⁻¹•N.exp.symm (β s0)) (s0⁻¹•N.exp.symm (β s0))=1
      simp only [map_smul,smul_apply,smul_eq_mul]
      rw [←R2]
      have nz:s0≠0:=(half_pos d0).ne'
      field_simp [nz]
    exact ⟨u,un,fun s hs=>by simpa only [sub_zero] using r s hs⟩
  obtain ⟨u,hu,ru⟩:=rays 1 (by norm_num)
  obtain ⟨v,hv,rv⟩:=rays (-1) (by norm_num)
  refine ⟨δ,d0,u,v,hu,hv,fun s hs=>?_⟩
  exact ⟨by simpa using ru s hs,by simpa only [neg_mul,one_mul,←sub_eq_add_neg] using rv s hs⟩

end ConformalNormalChart
end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
