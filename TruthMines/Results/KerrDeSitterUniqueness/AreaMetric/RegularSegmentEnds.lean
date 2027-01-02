module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.RectangularGeodesic
import Mathlib.Tactic

/-! # Smooth endpoint extension of a true distance-isometric segment.

A closed minimizing segment need not remain globally minimizing
past either endpoint. Only a **local one-sided** normal-ray
identification is needed. Its signed native exponential gives
the smooth extension at the endpoint, including a reflected
horizon, without assuming cut-locus differentiability. -/
@[expose] public noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
local notation "Plane" => (ℝ × ℝ)

namespace ConformalNormalChart
variable {μ:ℝ}{a:Plane→ℝ}{p:Plane}{hm:μ≠0}{ha:ContDiff ℝ ∞ a}
variable (N:ConformalNormalChart hm a ha p)

theorem isometry_one_normal_ray (hμ:0<μ){F:Fields}{D O:Set Plane}
    (hD:Convex ℝ D)(hK:IsCompact D)(hF:ContinuousOn (completionDensity F) D)
    (Oo:IsOpen O)(hpO:p∈O∩D)
    (positive:∀z∈O∩D,0<F.axial z)(same:EqOn a F.k (O∩D))
    (localDist:∀q∈O∩D,HasLocalRadialDistance hm ha F D q)
    {r:ℝ}(r0:0<r){γ:ℝ→Plane}(center:γ 0=p)
    (image:MapsTo γ (Icc 0 r) D)
    (iso:∀s∈Icc 0 r,∀t∈Icc 0 r,finiteAreaDistance μ F D (γ s) (γ t)=|s-t|) :
    ∃u:Plane,conformalAreaPair μ a p u u=1 ∧
      (∀ᶠ s in 𝓝[>] (0:ℝ),γ s=N.exp (s•u)) := by
  have qp:completionDensity F p≠0:=mul_ne_zero (positive _ hpO).ne' (Real.exp_pos _).ne'
  have near:=N.relative_exact_in_open Oo hpO.1 (localDist p hpO N)
  obtain ⟨U,U0,hU⟩:=mem_nhdsWithin_iff_exists_mem_nhds_inter.mp near
  obtain ⟨W,wW,hW,wp⟩:=_root_.mem_nhds_iff.1 U0
  have Wp(z:Plane)(hz:z∈W∩D):z∈O∩D∧z∈N.exp.target∧finiteAreaDistance μ F D p z=radialNorm μ a p (N.exp.symm z):=by
    have H:=hU ⟨wW hz.1,hz.2⟩
    exact ⟨H.1,H.2.1,H.2.2.2⟩
  obtain ⟨δ,K,d0,k0,H⟩:=regular_areaDistance_controls_coordinates hμ hD hK hF hpO.2 qp
  obtain ⟨ε,ε0,ballW⟩:=Metric.mem_nhds_iff.mp (hW.mem_nhds wp)
  let d:=min r (min δ (ε/K))
  have d0':0<d:=lt_min r0 (lt_min d0 (div_pos ε0 k0))
  let J:=Ioo (0:ℝ) d
  have sub(t:ℝ)(ht:t∈J):t∈Icc 0 r:=⟨ht.1.le,ht.2.le.trans (min_le_left _ _)⟩
  have Hdist(t:ℝ)(ht:t∈J):finiteAreaDistance μ F D p (γ t)=t:=by
    rw [←center,iso 0 ⟨le_rfl,r0.le⟩ t (sub t ht),zero_sub,abs_neg,abs_of_pos ht.1]
  have Himg(t:ℝ)(ht:t∈J):γ t∈W:=by
    have td:t<δ:=ht.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have te:t<ε/K:=ht.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have h:=H (γ t) (image (sub t ht)) (by rwa [Hdist t ht])
    rw [Hdist t ht] at h
    apply ballW
    rw [mem_ball,dist_comm]
    exact h.trans_lt (by rw [mul_comm];exact (lt_div_iff₀ k0).1 te)
  have im:MapsTo γ J (W∩D):=fun s hs=>⟨Himg s hs,image (sub s hs)⟩
  let s0:=d/2
  have hS:s0∈J:=⟨half_pos d0',half_lt_self d0'⟩
  let u:Plane:=s0⁻¹•N.exp.symm (γ s0)
  have ray:=N.isometry_direction_constant hμ hD hK hF hpO.2 hW
    (fun z hz=>(Wp z hz).2.1)
    (fun z hz=>positive z (Wp z hz).1)
    (fun z hz=>same (Wp z hz).1)
    (fun z hz=>localDist z (Wp z hz).1)
    (fun z hz=>(Wp z hz).2.2) isOpen_Ioo (convex_Ioo (0:ℝ) d).isPreconnected
    im (fun s hs t ht=>iso s (sub s hs) t (sub t ht))
    (t0:=0) (fun s hs=>hs.1) (fun s hs=>by rw [Hdist s hs,sub_zero]) hS
  have R:radialNorm μ a p (N.exp.symm (γ s0))=s0:=by rw [←(Wp _ (im hS)).2.2,Hdist s0 hS]
  have R2:=Real.sq_sqrt (pair_nonneg μ a p (N.exp.symm (γ s0)))
  change (radialNorm μ a p (N.exp.symm (γ s0)))^2=_ at R2
  rw [R] at R2
  have un:conformalAreaPair μ a p u u=1:=by
    change conformalAreaPair μ a p (s0⁻¹•N.exp.symm (γ s0)) (s0⁻¹•N.exp.symm (γ s0))=1
    simp only [map_smul,smul_apply,smul_eq_mul];rw [←R2]
    have sn:s0≠0:=(half_pos d0').ne'
    field_simp [sn]
  refine ⟨u,un,?_⟩
  have E:∀ᶠ s in 𝓝[>] (0:ℝ),s∈J:=
    inter_mem self_mem_nhdsWithin ((eventually_lt_nhds d0').filter_mono nhdsWithin_le_nhds)
  exact E.mono fun s hs=>by simpa only [sub_zero] using ray s hs

end ConformalNormalChart

theorem rectangular_segment_start_extension {μ a b c d:ℝ}(hm:0<μ)(ab:a<b)(cd:c<d)
    {F:Fields}{γ:ℝ→Plane}{r:ℝ}(r0:0<r)
    (hF:ContinuousOn (completionDensity F) (Icc a b×ˢIcc c d))
    (kreg:ContDiffOn ℝ ∞ F.k ((univ:Set ℝ)×ˢIoo c d))
    (pos:∀z∈Icc a b×ˢIoo c d,0<F.axial z)
    (left:∀x y:ℝ,y∈Ioo c d→F.k (2*a-x,y)=F.k (x,y))
    (right:∀x y:ℝ,y∈Ioo c d→F.k (2*b-x,y)=F.k (x,y))
    (img:MapsTo γ (Icc 0 r) (Icc a b×ˢIcc c d))
    (iso:∀s∈Icc 0 r,∀t∈Icc 0 r,finiteAreaDistance μ F (Icc a b×ˢIcc c d) (γ s) (γ t)=|s-t|)
    (yreg:(γ 0).2∈Ioo c d):
    ∃(β:ℝ→Plane)(δ:ℝ),0<δ∧ContDiffOn ℝ ∞ β (Ioo (-δ) δ)∧β 0=γ 0∧β=ᶠ[𝓝[>] (0:ℝ)] γ := by
  have pD:=img ⟨le_rfl,r0.le⟩
  obtain ⟨k,hk,O,Oo,pO,eq,positive,localDist⟩:=rectangular_local_radial_data hm ab cd hF kreg pos left right pD yreg
  obtain ⟨N⟩:=exists_conformalNormalChart hm.ne' k hk (γ 0)
  obtain ⟨u,un,R⟩:=N.isometry_one_normal_ray hm ((convex_Icc a b).prod (convex_Icc c d))
    (isCompact_Icc.prod isCompact_Icc) hF Oo ⟨pO,pD⟩ positive (fun x hx=>eq hx.1) localDist r0 rfl img iso
  let β:=fun s:ℝ=>N.exp (s•u)
  have zS:(0:Plane)∈N.exp.source:=by rw [N.source];exact mem_ball_self N.positive
  have C:Continuous (fun s:ℝ=>s•u):=continuous_id.smul continuous_const
  have W:IsOpen ((fun s:ℝ=>s•u)⁻¹' N.exp.source):=N.exp.open_source.preimage C
  have z:(0:ℝ)∈(fun s:ℝ=>s•u)⁻¹' N.exp.source:=by change (0:ℝ)•u∈N.exp.source;simpa using zS
  obtain ⟨δ,δ0,hδ⟩:=Metric.mem_nhds_iff.mp (W.mem_nhds z)
  have βs:ContDiffOn ℝ ∞ β (Ioo (-δ) δ):=
    N.smooth.comp (contDiffOn_id.smul contDiffOn_const) (fun t ht=>hδ (by rw [mem_ball,Real.dist_eq,sub_zero,abs_lt];exact ht))
  exact ⟨β,δ,δ0,βs,by simp [β,N.base],Filter.EventuallyEq.symm R⟩

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
