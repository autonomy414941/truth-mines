/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeAxisHorizonEndpoint
import Mathlib.Tactic

/-! A fully interior portion of an intrinsic minimizing ray from
a collapsed pole cannot arrive at a regular horizon of a rotating
solution. All endpoint regularity is proved from that isometry. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Optical
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

local notation "Dπ" => (Set.prod (Icc (0:ℝ) Real.pi) (Icc 0 Real.pi))

theorem native_interior_rod_horizon_arc_impossible
    (S:Space)(T:GlobalTwist S)(hJ:T.J≠0)
    {L c:ℝ}(hL:0<L)(hc:c=0∨c=Real.pi){γ:ℝ→OrbitPlane}
    (img:MapsTo γ (Icc 0 L) Dπ)
    (inside:MapsTo γ (Ioo 0 L) Exterior)
    (hx:(γ L).1=Real.pi)(hy:(γ L).2∈Ioo (0:ℝ) Real.pi)
    (limY:Tendsto (fun t=>(γ t).2) (𝓝[>] (0:ℝ)) (𝓝 c))
    (distance:∀t∈Ioo 0 L,finiteAreaDistance S.μ (nativeAreaFields S T) Dπ (0,c) (γ t)=t)
    (iso:∀s∈Icc 0 L,∀t∈Icc 0 L,
      finiteAreaDistance S.μ (nativeAreaFields S T) Dπ (γ s) (γ t)=|s-t|):False:=by
  let F:=nativeAreaFields S T
  have CF:ContinuousOn (completionDensity F) Dπ:=
    ((V_smooth S).continuous.mul S.a_smooth.exp.continuous).continuousOn
  have kreg:=native_area_k_regular S T
  have left:∀x y:ℝ,y∈Ioo (0:ℝ) Real.pi→F.k (2*0-x,y)=F.k (x,y):=
    fun x y _=>native_area_k_left S T x y
  have right:∀x y:ℝ,y∈Ioo (0:ℝ) Real.pi→F.k (2*Real.pi-x,y)=F.k (x,y):=
    fun x y _=>native_area_k_right S T x y
  have pos:∀z∈Icc (0:ℝ) Real.pi×ˢIoo 0 Real.pi,0<F.axial z:=fun z hz=>
    mul_pos (Real.sin_pos_of_pos_of_lt_pi hz.2.1 hz.2.2) (vProfile_pos S z)
  have jets(t:ℝ)(ht:t∈Ioo 0 L):ContDiffAt ℝ ∞ γ t∧
      areaMetric S.μ F (γ t) (deriv γ t) (deriv γ t)=1∧
      HasDerivAt (deriv γ) (conformalAcceleration S.μ F.k (γ t) (deriv γ t)) t:=
    rectangular_regular_geodesic S.μ_pos Real.pi_pos Real.pi_pos isOpen_Ioo CF
      kreg pos left right (fun t ht=>img (Ioo_subset_Icc_self ht))
      (fun s hs t ht=>iso s (Ioo_subset_Icc_self hs) t (Ioo_subset_Icc_self ht)) ht (inside ht).2
  obtain ⟨x,hxAxis,lim⟩:=native_axis_coordinate_limit S T hL hc
    (fun t ht=>(jets t ht).1) inside limY distance (fun t ht=>(jets t ht).2.1) (fun t ht=>(jets t ht).2.2)
  let d:=L/2
  have dp:0<d:=half_pos hL
  have dL:d+d=L:=by dsimp [d];ring
  let seg:=fun t:ℝ=>γ (t+d)
  have shift(t:ℝ)(ht:t∈Icc 0 d):t+d∈Icc 0 L:=
    ⟨by linarith only [ht.1,dp],by linarith only [ht.2,dL]⟩
  have shiftY(t:ℝ)(ht:t∈Icc 0 d):(seg t).2∈Ioo 0 Real.pi:=by
    rcases lt_or_eq_of_le ht.2 with h|h
    · exact (inside (show t+d∈Ioo 0 L from ⟨by linarith only [ht.1,dp],by linarith only [h,dL]⟩)).2
    · simpa [seg,h,dL] using hy
  obtain ⟨Q,J,Jo,Jinc,Qreg,Qeq,_,Qacc⟩:=
    rectangular_closed_segment_extension (γ:=seg) S.μ_pos Real.pi_pos Real.pi_pos dp CF
      kreg pos left right (fun t ht=>img (shift t ht))
      (fun s hs t ht=>by change finiteAreaDistance S.μ F Dπ (γ (s+d)) (γ (t+d))=|s-t|;rw [iso _ (shift s hs) _ (shift t ht),show s+d-(t+d)=s-t by ring]) shiftY
  have Qend:Q d=γ L:=by rw [Qeq ⟨dp.le,le_rfl⟩];exact congrArg γ dL
  have trans:0<(deriv Q d).1:=by
    have H:=reflected_horizon_terminal_nonzero kreg right Jo dp Jinc Qreg Qacc
      (show (Q d).2∈Ioo 0 Real.pi by rw [Qend];exact hy)
      (show (Q d).1=Real.pi by rw [Qend];exact hx)
    apply H.2
    intro t ht
    rw [Qeq ⟨ht.1,ht.2.le⟩]
    exact (inside (show t+d∈Ioo 0 L from ⟨by linarith only [ht.1,dp],by linarith only [ht.2,dL]⟩)).1.2
  let rev:=fun t:ℝ=>γ (L-t)
  let q:=fun t:ℝ=>if t≤0 then Q (d-t) else if L≤t then (x,c) else rev t
  have q0:q 0=γ L:=by simp [q,Qend]
  have qr:q L=(x,c):=by simp [q,hL.not_ge]
  have eq0:q=ᶠ[𝓝 (0:ℝ)] fun t=>Q (d-t):=by
    filter_upwards [eventually_lt_nhds dp] with t ht
    by_cases h:t≤0
    · simp [q,h]
    · have tp:0<t:=lt_of_not_ge h
      have dt:d-t∈Icc 0 d:=⟨sub_nonneg.mpr ht.le,sub_le_self _ tp.le⟩
      have nt:¬ L≤t:=by linarith only [ht,dL,dp]
      simp [q,h,nt,rev,Qeq dt]
      congr 1
      linarith only [dL]
  have qs:ContDiffAt ℝ ∞ q 0:=by
    have H:ContDiffAt ℝ ∞ Q ((fun t:ℝ=>d-t) 0):=by
      change ContDiffAt ℝ ∞ Q (d-0)
      rw [sub_zero];exact Qreg.contDiffAt (Jo.mem_nhds (Jinc ⟨dp.le,le_rfl⟩))
    exact (H.comp 0 (contDiffAt_const.sub contDiffAt_id)).congr_of_eventuallyEq eq0
  have qtrans:(deriv q 0).1≠0:=by
    rw [eq0.deriv_eq,deriv_comp_const_sub,sub_zero,Prod.fst_neg]
    exact neg_ne_zero.mpr trans.ne'
  have win(t:ℝ)(ht:t∈Ioo 0 L):q=ᶠ[𝓝 t] rev:=
    (show ∀ᶠ s in 𝓝 t,s∈Ioo 0 L from isOpen_Ioo.mem_nhds ht).mono fun s hs=>by simp [q,hs.1.not_ge,hs.2.not_ge]
  have eql(t:ℝ)(ht:t∈Ioo 0 L):q t=rev t:=(win t ht).eq_of_nhds
  have vel(t:ℝ)(ht:t∈Ioo 0 L):deriv q t=deriv rev t:=(win t ht).deriv_eq
  have revjets:=reverse_nearest_geodesic (F:=F) (fun t ht=>(jets t ht).1)
    (fun t ht=>(jets t ht).2.1) (fun t ht=>(jets t ht).2.2)
  have jetq(t:ℝ)(ht:t∈Ioo 0 L):ContDiffAt ℝ ∞ q t∧
      areaMetric S.μ F (q t) (deriv q t) (deriv q t)=1∧
      HasDerivAt (deriv q) (conformalAcceleration S.μ F.k (q t) (deriv q t)) t:=by
    refine ⟨(revjets t ht).1.congr_of_eventuallyEq (win t ht),?_,?_⟩
    · rw [eql t ht,vel t ht];exact (revjets t ht).2.1
    · rw [eql t ht,vel t ht]
      exact (revjets t ht).2.2.congr_of_eventuallyEq ((show ∀ᶠ s in 𝓝 t,s∈Ioo 0 L from isOpen_Ioo.mem_nhds ht).mono fun s hs=>vel s hs)
  have qlim:Tendsto q (𝓝[<] L) (𝓝 (x,c)):=by
    have R:Tendsto (fun t:ℝ=>L-t) (𝓝[<] L) (𝓝[>] (0:ℝ)):=by
      apply tendsto_nhdsWithin_iff.mpr
      have E:∀ᶠ t in 𝓝[<] L,t<L:=self_mem_nhdsWithin
      refine ⟨?_,E.mono fun t ht=>sub_pos.mpr ht⟩
      have H:ContinuousAt (fun t:ℝ=>L-t) L:=continuousAt_const.sub continuousAt_id
      simpa only [sub_self] using H.tendsto.mono_left (show 𝓝[<] L≤𝓝 L from nhdsWithin_le_nhds)
    have E:∀ᶠ t in 𝓝[<] L,t∈Ioo 0 L:=
      inter_mem ((eventually_gt_nhds hL).filter_mono nhdsWithin_le_nhds) self_mem_nhdsWithin
    exact (lim.comp R).congr' (E.mono fun t ht=>(eql t ht).symm)
  have qcont:ContinuousOn q (Icc 0 L):=by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h|h
    · subst t;exact qs.continuousAt.continuousWithinAt
    · rcases lt_or_eq_of_le ht.2 with k|k
      · exact (jetq t ⟨h,k⟩).1.continuousAt.continuousWithinAt
      · subst t
        have C:ContinuousWithinAt q (Iio L) L:=by rw [ContinuousWithinAt,qr];exact qlim
        have D:ContinuousWithinAt q (Iic L) L:=by rwa [←Iio_insert,continuousWithinAt_insert_self]
        exact D.mono fun t ht=>ht.2
  have qi:MapsTo q (Ioo 0 L) Exterior:=fun t ht=>by
    rw [eql t ht];exact inside (show L-t∈Ioo 0 L from ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩)
  have qiso:∀s∈Ioo 0 L,∀t∈Ioo 0 L,finiteAreaDistance S.μ F Dπ (q s) (q t)=|s-t|:=by
    intro s hs t ht
    rw [eql s hs,eql t ht]
    change finiteAreaDistance S.μ F Dπ (γ (L-s)) (γ (L-t))=|s-t|
    rw [iso _ ⟨sub_nonneg.mpr hs.2.le,sub_le_self _ hs.1.le⟩ _ ⟨sub_nonneg.mpr ht.2.le,sub_le_self _ ht.1.le⟩,
      show L-s-(L-t)=t-s by ring,abs_sub_comm]
  have z0:orbitRadius F (q 0)=0:=by
    rw [q0];change S.U (γ L)*S.V (γ L)=0
    unfold TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.U
    rw [hx,Real.sin_pi,zero_mul,zero_mul]
  have z1:orbitRadius F (q L)=0:=by
    rw [qr];change S.U (x,c)*S.V (x,c)=0
    rcases hc with h|h <;> rw [h] <;> simp [TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V]
  exact native_crossing_isometry_impossible S T hJ hL qcont
    (fun t ht=>(jetq t ht).1.contDiffWithinAt) qi (fun t ht=>(jetq t ht).2.1)
    (fun t ht=>(jetq t ht).2.2) qs (Or.inr (by rw [q0];exact hx)) (by rw [q0];exact hy) qtrans z0 z1 qiso

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
