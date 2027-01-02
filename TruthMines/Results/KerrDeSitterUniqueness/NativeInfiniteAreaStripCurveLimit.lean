/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeAreaIntervalCompactness
import all TruthMines.Results.KerrDeSitterUniqueness.NativeInfiniteAreaStripLipschitz
import Mathlib.Tactic

/-! # Interior limits of the actual recentered finite geodesics

The genuine recentered curves have a common locally uniform
subsequence. If the actual durations converge, the four polar
time bounds pass to that same limit by ordinary continuity.
In particular the limiting interior points are off both collapsed
axes. There is no claim about a weighted limit length, intrinsic
distance, smooth poles, sphere, or splitting.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric

/-- Common locally uniform convergence of the actual normalized
finite-window area geodesics, with their true polar time bounds
retained when the lengths have the explicitly given real limit. -/
theorem finiteAreaStrip_recentered_subseq
    {c C D:ℝ}(hc:0<c)(hC:0≤C)
    (F:ℕ→Fields)(R d:ℕ→ℝ)(hd:∀n,0≤d n)
    (γ:∀n,Icc (0:ℝ) (d n)→finiteAreaStrip (R n))
    (hF:∀n,ContinuousOn (completionDensity (F n)) (finiteAreaStrip (R n)))
    (hlo:∀n p,p∈finiteAreaStrip (R n)→c*Real.sin p.2≤completionDensity (F n) p)
    (hisom:∀n s t,finiteAreaDistance 1 (F n) (finiteAreaStrip (R n))
      (γ n s).val (γ n t).val=|s.val-t.val|)
    (hb:∀n t,c*(1-Real.cos (γ n t).val.2)≤t.val∧
      t.val≤C*(1-Real.cos (γ n t).val.2)∧
      c*(1+Real.cos (γ n t).val.2)≤d n-t.val∧
      d n-t.val≤C*(1+Real.cos (γ n t).val.2))
    (hD:Tendsto d atTop (𝓝 D)):
    ∃ψ:ℕ→ℕ,StrictMono ψ∧∃v:AreaUnitInterval→OrbitPlane,
      (∀τ:ℝ,0<τ→τ<1/2→
        TendstoUniformlyOn (fun n=>areaRecenteredPoint (hd (ψ n)) (γ (ψ n))) v atTop
          (areaInteriorInterval τ)∧
        ∃L≥0,∀s t,s∈areaInteriorInterval τ→t∈areaInteriorInterval τ→
          dist (v s) (v t)≤L*|s.val-t.val|)∧
      2*c≤D∧D≤2*C∧
      ∀s:AreaUnitInterval,0<s.val→s.val<1→
        0<(v s).2∧(v s).2<Real.pi∧
        c*(1-Real.cos (v s).2)≤D*s.val∧D*s.val≤C*(1-Real.cos (v s).2)∧
        c*(1+Real.cos (v s).2)≤D-D*s.val∧D-D*s.val≤C*(1+Real.cos (v s).2):=by
  let q:ℕ→AreaUnitInterval→OrbitPlane:=fun n=>areaRecenteredPoint (hd n) (γ n)
  have hLocal:∀τ:ℝ,0<τ→τ<1/2→∃L≥0,∃M≥0,
      (∀n s t,s∈areaInteriorInterval τ→t∈areaInteriorInterval τ→
        dist (q n s) (q n t)≤L*|s.val-t.val|)∧
      ∀n s,s∈areaInteriorInterval τ→‖q n s‖≤M:=by
    intro τ hτ hτ'
    obtain ⟨L,hL,M,hM,H⟩:=finiteAreaStrip_recentered_lipschitz hc hC hτ hτ'
    refine ⟨L,hL,M,hM,?_ ,?_⟩
    · intro n s t hs ht
      exact (H (F n) (R n) (d n) (hd n) (hF n) (hlo n) (γ n) (hisom n) (hb n)).1 s t hs ht
    · intro n s hs
      exact (H (F n) (R n) (d n) (hd n) (hF n) (hlo n) (γ n) (hisom n) (hb n)).2 s hs
  obtain ⟨ψ,hψ,v,hlocal⟩:=area_unitInterval_local_uniform_subsequence q hLocal
  have hB(n:ℕ):2*c≤d n∧d n≤2*C:=duration_of_polar_bounds hc (hd n) (γ n) (hb n)
  have dlo:2*c≤D:=ge_of_tendsto hD (Eventually.of_forall fun n=>(hB n).1)
  have dhi:D≤2*C:=le_of_tendsto hD (Eventually.of_forall fun n=>(hB n).2)
  have dpos:0<D:=(by positivity:0<2*c).trans_le dlo
  have hdlim:Tendsto (fun n=>d (ψ n)) atTop (𝓝 D):=hD.comp hψ.tendsto_atTop
  refine ⟨ψ,hψ,v,hlocal,dlo,dhi,?_⟩
  intro s hs0 hs1
  let τ:=min (s.val/2) ((1-s.val)/2)
  have hp:0<τ:=lt_min (by positivity) (by linarith)
  have hsmall:τ<1/2:=(min_le_left _ _).trans_lt (by linarith)
  have hs:s∈areaInteriorInterval τ:=by
    exact ⟨(min_le_left _ _).trans (by linarith),(by linarith [min_le_right (s.val/2) ((1-s.val)/2)])⟩
  have H: Tendsto (fun n=>q (ψ n) s) atTop (𝓝 (v s)):=
    ((hlocal τ hp hsmall).1.tendsto_at hs)
  have hY:Tendsto (fun n=>(q (ψ n) s).2) atTop (𝓝 (v s).2):=
    continuous_snd.continuousAt.tendsto.comp H
  have ymem(n:ℕ):(q n s).2∈Icc 0 Real.pi:=by
    simpa only [q,areaRecenteredPoint,Prod.snd_sub,Prod.snd_mk,sub_zero,areaScaledPoint] using
      (γ n (areaScaledParameter (hd n) s)).property.2
  have vmem:(v s).2∈Icc 0 Real.pi:=
    isClosed_Icc.mem_of_tendsto hY (Eventually.of_forall fun n=>ymem (ψ n))
  have hcY:Tendsto (fun n=>Real.cos (q (ψ n) s).2) atTop (𝓝 (Real.cos (v s).2)):=
    Real.continuous_cos.continuousAt.tendsto.comp hY
  have ht:Tendsto (fun n=>d (ψ n)*s.val) atTop (𝓝 (D*s.val)):=hdlim.mul_const _
  have hr:Tendsto (fun n=>d (ψ n)-d (ψ n)*s.val) atTop (𝓝 (D-D*s.val)):=hdlim.sub ht
  have Bt(n:ℕ):c*(1-Real.cos (q n s).2)≤d n*s.val∧
      d n*s.val≤C*(1-Real.cos (q n s).2)∧
      c*(1+Real.cos (q n s).2)≤d n-d n*s.val∧
      d n-d n*s.val≤C*(1+Real.cos (q n s).2):=by
    simpa only [q,areaRecenteredPoint,Prod.snd_sub,Prod.snd_mk,sub_zero,areaScaledPoint,
      areaScaledParameter] using hb n (areaScaledParameter (hd n) s)
  have clo:c*(1-Real.cos (v s).2)≤D*s.val:=
    le_of_tendsto_of_tendsto ((tendsto_const_nhds.sub hcY).const_mul c) ht
      (Eventually.of_forall fun n=>(Bt (ψ n)).1)
  have chi:D*s.val≤C*(1-Real.cos (v s).2):=
    le_of_tendsto_of_tendsto ht ((tendsto_const_nhds.sub hcY).const_mul C)
      (Eventually.of_forall fun n=>(Bt (ψ n)).2.1)
  have rlo:c*(1+Real.cos (v s).2)≤D-D*s.val:=
    le_of_tendsto_of_tendsto ((tendsto_const_nhds.add hcY).const_mul c) hr
      (Eventually.of_forall fun n=>(Bt (ψ n)).2.2.1)
  have rhi:D-D*s.val≤C*(1+Real.cos (v s).2):=
    le_of_tendsto_of_tendsto hr ((tendsto_const_nhds.add hcY).const_mul C)
      (Eventually.of_forall fun n=>(Bt (ψ n)).2.2.2)
  have hy0:0<(v s).2:=by
    rcases eq_or_lt_of_le vmem.1 with e|e
    · rw [←e,Real.cos_zero,sub_self,mul_zero] at chi
      exact False.elim ((not_le_of_gt (mul_pos dpos hs0)) chi)
    · exact e
  have hyπ:(v s).2<Real.pi:=by
    rcases eq_or_lt_of_le vmem.2 with e|e
    · rw [e,Real.cos_pi,add_neg_cancel,mul_zero] at rhi
      have H:0<D*(1-s.val):=mul_pos dpos (sub_pos.mpr hs1)
      linarith
    · exact e
  exact ⟨hy0,hyπ,clo,chi,rlo,rhi⟩

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
end
