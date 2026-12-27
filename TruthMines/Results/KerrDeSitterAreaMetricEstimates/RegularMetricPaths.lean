module

public import TruthMines.Results.KerrDeSitterAreaMetricEstimates.DistanceRealizingArcs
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
namespace TruthMines.Results.KerrDeSitterAreaMetricEstimates.Comparison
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

namespace ConformalNormalChart
variable {μ : ℝ} {a : Plane→ℝ} {p : Plane} {hm : μ≠0} {ha : ContDiff ℝ ∞ a}
variable (N : ConformalNormalChart hm a ha p)

/-- Once the center and radial distance are fixed, an isometric path
in a genuine normal neighborhood has locally constant direction,
even before regularity of that path has been established. -/
theorem isometry_direction_eventually_eq (hμ:0<μ) {F:Fields} {D O:Set Plane}
    (hD:Convex ℝ D) (hK:IsCompact D) (hF:ContinuousOn (completionDensity F) D)
    (hp:p∈D) (hO:IsOpen O) (OD:O⊆D) (OT:O⊆N.exp.target)
    (positive:∀z∈O,0<F.axial z) (same:EqOn a F.k O)
    (radial:∀z∈O,finiteAreaDistance μ F D p z=radialNorm μ a p (N.exp.symm z))
    {I:Set ℝ} (hI:IsOpen I) {γ:ℝ→Plane} (image:MapsTo γ I O)
    (isom:∀s∈I,∀t∈I,finiteAreaDistance μ F D (γ s) (γ t)=|s-t|)
    {t0:ℝ} (after:∀t∈I,t0<t)
    (distCenter:∀t∈I,finiteAreaDistance μ F D p (γ t)=t-t0)
    {s:ℝ}(hs:s∈I) :
    ∀ᶠ t in 𝓝 s, (t-t0)⁻¹•N.exp.symm (γ t)=(s-t0)⁻¹•N.exp.symm (γ s) := by
  let q:=γ s
  have qO:q∈O:=image hs
  have qD:=OD qO
  have qPos:completionDensity F q≠0:=by
    unfold completionDensity
    exact mul_ne_zero (positive q qO).ne' (Real.exp_pos _).ne'
  have c:ContinuousAt γ s:=regular_isometry_continuousAt hμ hD hK hF hI
    (fun t ht=>OD (image ht)) isom hs qPos
  obtain ⟨M⟩:=exists_conformalNormalChart hm a ha q
  have near:=M.exact_normal_distance_near hμ hD hK hF hO qO OD positive same
  have H:∀ᶠ t in 𝓝 s,γ t∈O ∧ γ t∈M.exp.target ∧
      (∀u∈Icc (0:ℝ) 1,M.exp (u•M.exp.symm (γ t))∈O) ∧
      finiteAreaDistance μ F D q (γ t)=radialNorm μ a q (M.exp.symm (γ t)):=
    c.tendsto.eventually near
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
    (fun u hu=>OD (path u hu)) (fun u hu=>OT (path u hu))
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
    (hp:p∈D) (hO:IsOpen O) (OD:O⊆D) (OT:O⊆N.exp.target)
    (positive:∀z∈O,0<F.axial z) (same:EqOn a F.k O)
    (radial:∀z∈O,finiteAreaDistance μ F D p z=radialNorm μ a p (N.exp.symm z))
    {I:Set ℝ} (hI:IsOpen I) (conn:IsPreconnected I) {γ:ℝ→Plane} (image:MapsTo γ I O)
    (isom:∀s∈I,∀t∈I,finiteAreaDistance μ F D (γ s) (γ t)=|s-t|)
    {t0:ℝ} (after:∀t∈I,t0<t)
    (distCenter:∀t∈I,finiteAreaDistance μ F D p (γ t)=t-t0)
    {s:ℝ}(hs:s∈I) :
    ∀t∈I,γ t=N.exp ((t-t0)•((s-t0)⁻¹•N.exp.symm (γ s))) := by
  let u:ℝ→Plane:=fun t=>(t-t0)⁻¹•N.exp.symm (γ t)
  let f:I→Plane:=fun t=>u t.val
  let _ : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp conn
  have locally:IsLocallyConstant f := (IsLocallyConstant.iff_eventually_eq f).2 fun t=>by
    have E:=N.isometry_direction_eventually_eq hμ hD hK hF hp hO OD OT positive same radial hI image
      isom after distCenter t.property
    exact continuous_subtype_val.continuousAt.tendsto.eventually E
  intro t ht
  have e:u t=u s := locally.apply_eq_of_preconnectedSpace ⟨t,ht⟩ ⟨s,hs⟩
  have P:=congrArg (fun x:Plane=>(t-t0)•x) e
  change (t-t0)•((t-t0)⁻¹•N.exp.symm (γ t))=_ at P
  rw [smul_smul,mul_inv_cancel₀ (sub_pos.mpr (after t ht)).ne',one_smul] at P
  rw [←P,N.exp.right_inv (OT (image ht))]

end ConformalNormalChart
end TruthMines.Results.KerrDeSitterAreaMetricEstimates.Comparison
