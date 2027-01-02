module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.ReflectedNormalDistance
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.RegularPathSmooth
import Mathlib.Tactic

/-! # Genuine local radial charts from reflection-even coefficients

At a regular horizon the smooth continuation of the conformal metric
coefficient is even across the edge. The vanishing first derivative
there and a locally bounded second derivative give the normal
coefficient estimate of the short reflected geodesic theorem. -/
@[expose] public noncomputable section
open Filter Set Metric
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
local notation "Plane" => (ℝ × ℝ)

theorem reflected_normal_derivative_zero {a:Plane→ℝ} {edge y:ℝ}
    (ha:DifferentiableAt ℝ a (edge,y))
    (even:(fun x:ℝ=>a (x,y))=ᶠ[𝓝 edge] fun x=>a (2*edge-x,y)) :
    orbitD 0 a (edge,y)=0 := by
  let q:Plane:=(edge,y)
  let v:Plane:=planarBasis 0
  let a':ℝ:=orbitD 0 a q
  have X:HasDerivAt (fun x:ℝ=>(x,y)) v edge:=by
    have H:HasDerivAt (fun x:ℝ=>(x,y)) ((1:ℝ),(0:ℝ)) edge :=
      (hasDerivAt_id edge).prodMk (hasDerivAt_const edge y)
    exact H
  have A:HasDerivAt (fun x:ℝ=>a (x,y)) a' edge:=
    ha.hasFDerivAt.comp_hasDerivAt edge X
  have refl:HasDerivAt (fun x:ℝ=>2*edge-x) (-1) edge:=by
    simpa using (hasDerivAt_id edge).const_sub (2*edge)
  have eq:2*edge-edge=edge:=by ring
  have B:HasDerivAt (fun x:ℝ=>a (2*edge-x,y)) (-a') edge:=by
    have H:=A.comp_of_eq edge refl eq.symm
    change HasDerivAt (fun x:ℝ=>a (2*edge-x,y)) (a'*(-1)) edge at H
    convert H using 1
    ring
  have h:=A.unique (B.congr_of_eventuallyEq even)
  change a' = -a' at h
  linarith only [h]

/-- On a small rectangular (max-norm ball) chart the linear normal
bound is an actual derivative consequence of evenness. -/
theorem reflection_derivative_bound {a:Plane→ℝ} (ha:ContDiff ℝ ∞ a)
    {p:Plane} {r B:ℝ} (r0:0<r) (B0:0≤B)
    (zero:∀y:ℝ,(p.1,y)∈ball p r → orbitD 0 a (p.1,y)=0)
    (second:∀z∈ball p r,‖fderiv ℝ (orbitD 0 a) z‖≤B) :
    ∀z∈ball p r,|orbitD 0 a z|≤B*|z.1-p.1| := by
  intro z hz
  let q:Plane:=(p.1,z.2)
  have qball:q∈ball p r:=by
    rw [mem_ball,dist_eq_norm,Prod.norm_def,Prod.fst_sub,Prod.snd_sub] at hz ⊢
    dsimp [q]
    rw [sub_self,abs_zero,max_lt_iff]
    rw [Real.norm_eq_abs,Real.norm_eq_abs] at hz
    exact ⟨r0,(max_lt_iff.mp hz).2⟩
  have G:ContDiff ℝ ∞ (orbitD 0 a):=
    (ha.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const
  have H:=Convex.norm_image_sub_le_of_norm_fderiv_le (s:=ball p r) (f:=orbitD 0 a) (C:=B)
    (fun z _=>G.differentiable (by simp) z) second (convex_ball p r) qball hz
  rw [zero z.2 qball,sub_zero,Real.norm_eq_abs,Prod.norm_def,Prod.fst_sub,Prod.snd_sub] at H
  simpa [q,Real.norm_eq_abs] using H

/-- The exact radial property for interior points of a regular chart. -/
theorem local_radial_interior {μ:ℝ} (hμ:0<μ) {a:Plane→ℝ} (ha:ContDiff ℝ ∞ a)
    {F:Fields} {D O:Set Plane} {p:Plane}
    (hD:Convex ℝ D) (hK:IsCompact D) (hF:ContinuousOn (completionDensity F) D)
    (hO:IsOpen O) (hpO:p∈O) (OD:O⊆D)
    (positive:∀z∈O,0<F.axial z) (same:EqOn a F.k O) :
    HasLocalRadialDistance hμ.ne' ha F D p := by
  intro N
  have H:=N.exact_normal_distance_near hμ hD hK hF hO hpO OD positive same
  filter_upwards [H.filter_mono nhdsWithin_le_nhds] with q ⟨qO,qT,arc,dist⟩
  exact ⟨OD qO,qT,fun t ht=>OD (arc t ht),dist⟩

/-- Genuine local radial property at a regular left horizon of the
original domain. Only the geometric reflection and local positive
radius enter; no boundary regularity of minimizers is assumed. -/
theorem local_radial_reflected_boundary {μ:ℝ} (hμ:0<μ) {a:Plane→ℝ} (ha:ContDiff ℝ ∞ a)
    {F:Fields} {D O:Set Plane} {p:Plane}
    (hD:Convex ℝ D) (hK:IsCompact D) (hF:ContinuousOn (completionDensity F) D)
    (hO:IsOpen O) (hpO:p∈O) (hpD:p∈D)
    (positive:∀z∈O∩D,0<F.axial z) (same:EqOn a F.k (O∩D))
    {left:Bool} (half:∀z∈O,z∈D↔if left then p.1≤z.1 else z.1≤p.1)
    (even:∀y:ℝ,(p.1,y)∈O →
      (fun x:ℝ=>a (x,y))=ᶠ[𝓝 p.1] fun x=>a (2*p.1-x,y)) :
    HasLocalRadialDistance hμ.ne' ha F D p := by
  intro N
  let A:=‖fderiv ℝ a p‖+1
  let B:=‖fderiv ℝ (orbitD 0 a) p‖+1
  have A0:0≤A:=by dsimp [A];positivity
  have B0:0≤B:=by dsimp [B];positivity
  have G:ContDiff ℝ ∞ (orbitD 0 a):=
    (ha.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const
  have E1:∀ᶠ z in 𝓝 p,‖fderiv ℝ a z‖<A :=
    (ha.contDiffAt.continuousAt_fderiv (by simp)).norm.tendsto.eventually (eventually_lt_nhds (lt_add_one _))
  have E2:∀ᶠ z in 𝓝 p,‖fderiv ℝ (orbitD 0 a) z‖<B :=
    (G.contDiffAt.continuousAt_fderiv (by simp)).norm.tendsto.eventually (eventually_lt_nhds (lt_add_one _))
  obtain ⟨r,r0,hr⟩:=Metric.mem_nhds_iff.mp (inter_mem (hO.mem_nhds hpO) (inter_mem E1 E2))
  have zD:∀y:ℝ,(p.1,y)∈ball p r → orbitD 0 a (p.1,y)=0 :=
    fun y hy=>reflected_normal_derivative_zero (ha.differentiable (by simp) _) (even y (hr hy).1)
  have b:=reflection_derivative_bound ha r0 B0 zD (fun z hz=>(hr hz).2.2.le)
  have n:=N.exact_reflected_normal_distance_near hμ hD hK hF isOpen_ball (mem_ball_self r0) hpD
    (fun z hz=>positive z ⟨(hr hz.1).1,hz.2⟩) (fun z hz=>same ⟨(hr hz.1).1,hz.2⟩)
    A0 B0 (left:=left) (fun z hz=>half z (hr hz).1) (fun z hz=>(hr hz).2.1.le) b
  filter_upwards [n] with q ⟨qO,qT,arc,dist⟩
  exact ⟨qO.2,qT,fun t ht=>(arc t ht).2,dist⟩

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
