module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.RegularSegmentEnds
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.NativeWarpedIndex
import Mathlib.Tactic

/-! # Smooth extension around the complete regular minimizing segment.

Glue the native one-sided exponential extensions to the actual
distance-realizing curve at the two endpoints. The unit and
acceleration identities pass to the endpoints by continuity,
while the curve's exact metric distances are unchanged on the
entire closed segment. This does not assert that an extension
continues to minimize past an endpoint. -/
@[expose] public noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
open Optical
local notation "Plane" => (ℝ × ℝ)

theorem rectangular_closed_segment_extension {μ a b c d:ℝ}(hm:0<μ)(ab:a<b)(cd:c<d)
    {F:Fields}{γ:ℝ→Plane}{r:ℝ}(r0:0<r)
    (hF:ContinuousOn (completionDensity F) (Icc a b×ˢIcc c d))
    (kreg:ContDiffOn ℝ ∞ F.k ((univ:Set ℝ)×ˢIoo c d))
    (pos:∀z∈Icc a b×ˢIoo c d,0<F.axial z)
    (left:∀x y:ℝ,y∈Ioo c d→F.k (2*a-x,y)=F.k (x,y))
    (right:∀x y:ℝ,y∈Ioo c d→F.k (2*b-x,y)=F.k (x,y))
    (img:MapsTo γ (Icc 0 r) (Icc a b×ˢIcc c d))
    (iso:∀s∈Icc 0 r,∀t∈Icc 0 r,finiteAreaDistance μ F (Icc a b×ˢIcc c d) (γ s) (γ t)=|s-t|)
    (yreg:∀t∈Icc 0 r,(γ t).2∈Ioo c d):
    ∃(q:ℝ→Plane)(J:Set ℝ),IsOpen J∧Icc 0 r⊆J∧ContDiffOn ℝ ∞ q J∧EqOn q γ (Icc 0 r)∧
      (∀t∈Icc 0 r,areaMetric μ F (q t) (deriv q t) (deriv q t)=1)∧
      ∀t∈Icc 0 r,HasDerivAt (deriv q) (conformalAcceleration μ F.k (q t) (deriv q t)) t := by
  let γ' := fun t:ℝ=>γ (r-t)
  have rev(t:ℝ)(ht:t∈Icc 0 r):r-t∈Icc 0 r:=⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  have img':MapsTo γ' (Icc 0 r) (Icc a b×ˢIcc c d):=fun t ht=>img (rev t ht)
  have iso':∀s∈Icc 0 r,∀t∈Icc 0 r,finiteAreaDistance μ F (Icc a b×ˢIcc c d) (γ' s) (γ' t)=|s-t|:=by
    intro s hs t ht;dsimp [γ'];rw [iso _ (rev _ hs) _ (rev _ ht),show r-s-(r-t)=t-s by ring,abs_sub_comm]
  obtain ⟨β,δ,d0,βs,β0,βeq⟩:=rectangular_segment_start_extension hm ab cd r0 hF kreg pos left right img iso (yreg 0 ⟨le_rfl,r0.le⟩)
  obtain ⟨B,η,e0,Bs,B0,Beq⟩:=rectangular_segment_start_extension hm ab cd r0 hF kreg pos left right img' iso'
    (yreg _ (rev 0 ⟨le_rfl,r0.le⟩))
  have B0':B 0=γ r:=by simpa only [γ',sub_zero] using B0
  let q:=fun t:ℝ=>if t≤0 then β t else if r≤t then B (r-t) else γ t
  let J:=Ioo (-δ) (r+η)
  have Jo:IsOpen J:=isOpen_Ioo
  have inc:Icc 0 r⊆J:=fun t ht=>⟨(neg_lt_zero.mpr d0).trans_le ht.1,lt_of_le_of_lt ht.2 (lt_add_of_pos_right r e0)⟩
  have equality:EqOn q γ (Icc 0 r):=by
    intro t ht;dsimp [q]
    by_cases t0:t≤0
    · have h:t=0:=le_antisymm t0 ht.1
      rw [h,if_pos le_rfl,β0]
    · have p:0<t:=lt_of_not_ge t0
      by_cases tr:r≤t
      · have h:t=r:=le_antisymm ht.2 tr
        rw [if_neg t0,if_pos tr,h,sub_self,B0']
      · rw [if_neg t0,if_neg tr]
  have Qimg:MapsTo q (Icc 0 r) (Icc a b×ˢIcc c d):=fun t ht=>by rw [equality ht];exact img ht
  have Qreg(t:ℝ)(ht:t∈Icc 0 r):(q t).2∈Ioo c d:=by rw [equality ht];exact yreg t ht
  have Qiso:∀s∈Icc 0 r,∀t∈Icc 0 r,finiteAreaDistance μ F (Icc a b×ˢIcc c d) (q s) (q t)=|s-t|:=by
    intro s hs t ht;rw [equality hs,equality ht];exact iso s hs t ht
  have jets(t:ℝ)(ht:t∈Ioo 0 r):ContDiffAt ℝ ∞ q t∧areaMetric μ F (q t) (deriv q t) (deriv q t)=1∧
      HasDerivAt (deriv q) (conformalAcceleration μ F.k (q t) (deriv q t)) t:=
    rectangular_regular_geodesic hm ab cd isOpen_Ioo hF kreg pos left right
      (fun t ht=>Qimg (Ioo_subset_Icc_self ht)) (fun s hs t ht=>Qiso s (Ioo_subset_Icc_self hs) t (Ioo_subset_Icc_self ht)) ht
      (Qreg t (Ioo_subset_Icc_self ht))
  have eq0:q=ᶠ[𝓝 (0:ℝ)] β:=by
    obtain ⟨x,x0,xr⟩:=(mem_nhdsGT_iff_exists_Ioo_subset' r0).1 βeq
    have W:∀ᶠ t in 𝓝 (0:ℝ),t<min x r:=eventually_lt_nhds (lt_min x0 r0)
    filter_upwards [W] with t ht
    by_cases z:t≤0
    · simp [q,z]
    · have t0:0<t:=lt_of_not_ge z
      have tr:t<r:=ht.trans_le (min_le_right _ _)
      have tx:t<x:=ht.trans_le (min_le_left _ _)
      simp only [q,if_neg z,if_neg tr.not_ge]
      exact (xr ⟨t0,tx⟩).symm
  have eqr:q=ᶠ[𝓝 r] fun t=>B (r-t):=by
    obtain ⟨x,x0,xr⟩:=(mem_nhdsGT_iff_exists_Ioo_subset' r0).1 Beq
    have G:Tendsto (fun t:ℝ=>r-t) (𝓝 r) (𝓝 0):=by
      have C:ContinuousAt (fun t:ℝ=>r-t) r:=(continuous_const.sub continuous_id).continuousAt
      simpa only [sub_self] using C.tendsto
    have Wx:∀ᶠ t in 𝓝 r,r-t<x:=G.eventually (eventually_lt_nhds x0)
    filter_upwards [Wx,eventually_gt_nhds r0] with t ht t0
    by_cases e:r≤t
    · simp only [q,if_neg t0.not_ge,if_pos e]
    · have tr:t<r:=lt_of_not_ge e
      have E:=xr ⟨sub_pos.mpr tr,ht⟩
      change B (r-t)=γ (r-(r-t)) at E
      rw [show r-(r-t)=t by ring] at E
      simpa [q,t0.not_ge,e] using E.symm
  have qs:ContDiffOn ℝ ∞ q J:=by
    intro t ht
    apply ContDiffAt.contDiffWithinAt
    rcases lt_trichotomy t 0 with l|eq|p
    · have E:q=ᶠ[𝓝 t] β:=(eventually_lt_nhds l).mono fun s hs=>by simp [q,hs.le]
      exact (βs.contDiffAt (isOpen_Ioo.mem_nhds ⟨ht.1,l.trans d0⟩)).congr_of_eventuallyEq E
    · subst t
      exact (βs.contDiffAt (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr d0,d0⟩)).congr_of_eventuallyEq eq0
    · rcases lt_trichotomy t r with l|eq|h
      · exact (jets t ⟨p,l⟩).1
      · subst t
        have e:(r:ℝ)-r=0:=sub_self _
        have bs:ContDiffAt ℝ ∞ B (r-r):=by rw [e];exact Bs.contDiffAt (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr e0,e0⟩)
        exact (bs.comp r (contDiffAt_const.sub contDiffAt_id)).congr_of_eventuallyEq eqr
      · have E:q=ᶠ[𝓝 t] fun s=>B (r-s):=(eventually_gt_nhds h).mono fun s hs=>by simp [q,(r0.trans hs).not_ge,hs.le]
        have ms:r-t∈Ioo (-η) η:=⟨by linarith only [ht.2],(sub_neg.mpr h).trans e0⟩
        exact ((Bs.contDiffAt (isOpen_Ioo.mem_nhds ms)).comp t (contDiffAt_const.sub contDiffAt_id)).congr_of_eventuallyEq E
  have Treg(t:ℝ)(ht:t∈Icc 0 r):ContDiffAt ℝ ∞ (deriv q) t:=
    (qs.deriv_of_isOpen (m:=∞) Jo (by simp)).contDiffAt (Jo.mem_nhds (inc ht))
  have k(t:ℝ)(ht:t∈Icc 0 r):ContDiffAt ℝ ∞ F.k (q t):=
    kreg.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _,Qreg t ht⟩)
  have cT:ContinuousOn (deriv q) (Icc 0 r):=fun t ht=>(Treg t ht).continuousAt.continuousWithinAt
  have cK:ContinuousOn (fun t=>F.k (q t)) (Icc 0 r):=fun t ht=>
    ((k t ht).continuousAt.comp (qs.contDiffAt (Jo.mem_nhds (inc ht))).continuousAt).continuousWithinAt
  have cE:ContinuousOn (fun t=>areaMetric μ F (q t) (deriv q t) (deriv q t)) (Icc 0 r):=by
    unfold areaMetric areaScale
    exact (Real.continuous_exp.comp_continuousOn (cK.const_mul 2)).mul (((cT.fst.const_mul (μ^2)).mul cT.fst).add (cT.snd.mul cT.snd))
  have C:Icc (0:ℝ) r⊆closure (Ioo 0 r):=by rw [closure_Ioo r0.ne]
  have EU:EqOn (fun t=>areaMetric μ F (q t) (deriv q t) (deriv q t)) (fun _=>1) (Icc 0 r):=
    (show EqOn (fun t=>areaMetric μ F (q t) (deriv q t) (deriv q t)) (fun _=>1) (Ioo 0 r) from fun t ht=>(jets t ht).2.1).of_subset_closure
      cE continuousOn_const Ioo_subset_Icc_self C
  have cA:ContinuousOn (fun t=>conformalAcceleration μ F.k (q t) (deriv q t)) (Icc 0 r):=by
    have d(i:OrbitSlot):ContinuousOn (fun t=>orbitD i F.k (q t)) (Icc 0 r):=fun t ht=>
      ((directional_contDiffAt (n:=1) (planarBasis i) ((k t ht).of_le (by simp))).continuousAt.comp
        (qs.contDiffAt (Jo.mem_nhds (inc ht))).continuousAt).continuousWithinAt
    have C:ContinuousOn (fun t=>directional (deriv q t) F.k (q t)) (Icc 0 r):=by
      exact ((cT.fst.mul (d 0)).add (cT.snd.mul (d 1))).congr fun t ht=>directional_components _ _ _
    unfold conformalAcceleration
    exact ((C.const_mul 2).neg.smul cT).add
      ((((cT.fst.pow 2).const_mul (μ^2)).add (cT.snd.pow 2)).smul (((d 0).const_mul (μ⁻¹^2)).prodMk (d 1)))
  have cD:ContinuousOn (deriv (deriv q)) (Icc 0 r):=fun t ht=>
    ((Treg t ht).derivWithin (m:=∞) (by simp)).continuousAt.continuousWithinAt
  have EA:EqOn (deriv (deriv q)) (fun t=>conformalAcceleration μ F.k (q t) (deriv q t)) (Icc 0 r):=
    (show EqOn (deriv (deriv q)) (fun t=>conformalAcceleration μ F.k (q t) (deriv q t)) (Ioo 0 r) from
      fun t ht=>(jets t ht).2.2.deriv).of_subset_closure cD cA Ioo_subset_Icc_self C
  exact ⟨q,J,Jo,inc,qs,equality,EU,fun t ht=>by
      have E:deriv (deriv q) t=conformalAcceleration μ F.k (q t) (deriv q t):=EA ht
      rw [←E];exact ((Treg t ht).differentiableAt (by simp)).hasDerivAt⟩

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
