/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderReflectedFunctions
public import TruthMines.Core.Analysis.HolderSpaces.AffineAverage
import all TruthMines.Results.KerrDeSitterUniqueness.NativeHolderReflectedFunctions
import Mathlib.Tactic

/-! Actual joint smooth reflected families produce continuous maps into
the genuine periodic Holder norms, by compact cell control of jets one
order beyond the target. No compactness or model hypothesis is used. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric
open scoped NNReal ContDiff Topology
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative

namespace TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients

private theorem parametricSlice_smooth {I:Set ℝ}(hI:IsOpen I)
    {F:ℝ×OrbitPlane→ℝ}(hF:ContDiffOn ℝ ∞ F (I×ˢuniv))
    {t:ℝ}(ht:t∈I):ContDiff ℝ ∞ (fun p=>F (t,p)):=by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  exact (hF.contDiffAt ((hI.prod isOpen_univ).mem_nhds ⟨ht,mem_univ p⟩)).comp p
    (contDiffAt_const.prodMk contDiffAt_id)

private theorem parametricSlice_jet {I:Set ℝ}(hI:IsOpen I)
    {F:ℝ×OrbitPlane→ℝ}(hF:ContDiffOn ℝ ∞ F (I×ˢuniv))
    {t:ℝ}(ht:t∈I)(n:ℕ)(p:OrbitPlane):
    iteratedFDeriv ℝ n (fun q=>F (t,q)) p=
      (iteratedFDeriv ℝ n F (t,p)).compContinuousLinearMap
        (fun _=>ContinuousLinearMap.inr ℝ ℝ OrbitPlane):=by
  let A:OrbitPlane→L[ℝ](ℝ×OrbitPlane):=ContinuousLinearMap.inr ℝ ℝ OrbitPlane
  let b:ℝ×OrbitPlane:=(t,0)
  let g:=fun z:ℝ×OrbitPlane=>F (z+b)
  let V: Set (ℝ×OrbitPlane):=(fun z=>z+b) ⁻¹' (I×ˢuniv)
  have Vo:IsOpen V:=(hI.prod isOpen_univ).preimage (continuous_id.add continuous_const)
  have hg:ContDiffOn ℝ ∞ g V:=hF.comp
    (contDiff_id.add contDiff_const).contDiffOn (fun _ hz=>hz)
  have he:A ⁻¹' V=univ:=by
    ext q
    simp [A,V,b,ht]
  have hp:A p∈V:=by
    change p∈A ⁻¹' V
    rw [he]
    exact mem_univ _
  have H:=A.iteratedFDerivWithin_comp_right hg Vo.uniqueDiffOn
    (by rw [he];exact uniqueDiffOn_univ) hp (show (n:ℕ∞ω)≤∞ by simp)
  rw [he,iteratedFDerivWithin_univ] at H
  rw [iteratedFDerivWithin_eq_iteratedFDeriv Vo.uniqueDiffOn
    ((hg.contDiffAt (Vo.mem_nhds hp)).of_le (by simp)) hp] at H
  have heq:g∘A=fun q=>F (t,q):=by
    funext q
    simp [g,A,b]
  rw [heq] at H
  unfold g at H
  rw [iteratedFDeriv_comp_add_right] at H
  simpa [A,b] using H

theorem parametricSlice_jet_continuous {I:Set ℝ}(hI:IsOpen I)
    {F:ℝ×OrbitPlane→ℝ}(hF:ContDiffOn ℝ ∞ F (I×ˢuniv))(n:ℕ):
    ContinuousOn (fun z:ℝ×OrbitPlane=>iteratedFDeriv ℝ n (fun p=>F (z.1,p)) z.2) (I×ˢuniv):=by
  let U:Set (ℝ×OrbitPlane):=I×ˢuniv
  have hU:IsOpen U:=hI.prod isOpen_univ
  have hj:ContinuousOn (iteratedFDeriv ℝ n F) U:=by
    apply (hF.continuousOn_iteratedFDerivWithin (m:=n) (by simp) hU.uniqueDiffOn).congr
    intro z hz
    exact (iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn
      ((hF.contDiffAt (hU.mem_nhds hz)).of_le (by simp)) hz).symm
  let L:=ContinuousMultilinearMap.compContinuousLinearMapL (F:=ℝ)
    (fun _ : Fin n=>ContinuousLinearMap.inr ℝ ℝ OrbitPlane)
  apply (L.continuous.comp_continuousOn hj).congr
  intro z hz
  exact parametricSlice_jet hI hF hz.1 n z.2

private theorem reflected_jet_bound_from_cell {f:OrbitPlane→ℝ}(fr:IsReflectedEven2D f)
    (n:ℕ){C:ℝ}
    (h:∀p∈Icc 0 (2*Real.pi)×ˢIcc 0 (2*Real.pi),‖iteratedFDeriv ℝ n f p‖≤C):
    ∀p:OrbitPlane,‖iteratedFDeriv ℝ n f p‖≤C:=by
  let P:=2*Real.pi
  have hp:0<P:=by dsimp [P];positivity
  intro p
  let a:=⌊p.1/P⌋
  let b:=⌊p.2/P⌋
  let q:OrbitPlane:=(p.1-a*P,p.2-b*P)
  have hq:q∈Icc 0 P×ˢIcc 0 P:=
    ⟨⟨Int.sub_floor_div_mul_nonneg _ hp,(Int.sub_floor_div_mul_lt _ hp).le⟩,
      ⟨Int.sub_floor_div_mul_nonneg _ hp,(Int.sub_floor_div_mul_lt _ hp).le⟩⟩
  have e:iteratedFDeriv ℝ n f p=iteratedFDeriv ℝ n f q:=by
    calc
      _=iteratedFDeriv ℝ n f (p.1-a*P,p.2):=
        ((reflected_jet_period_x fr n p.2).sub_int_mul_eq a).symm
      _=_:=((reflected_jet_period_y fr n (p.1-a*P)).sub_int_mul_eq b).symm
  rw [e]
  exact h q hq

/-- A genuine jointly smooth family with actual reflected periodic
slices has a continuous curve of the specified Holder order. -/
theorem exists_parametricReflectedHolder_continuous (m:ℕ){α:ℝ≥0}(ha:α≤1)
    {I:Set ℝ}(hI:IsOpen I)(F:ℝ×OrbitPlane→ℝ)
    (hF:ContDiffOn ℝ ∞ F (I×ˢuniv))
    (hr:∀t∈I,IsReflectedEven2D (fun p=>F (t,p))):
    ∃Φ:ℝ→EvenPeriodic2 m α,ContinuousOn Φ I∧
      ∀t∈I,∀p:OrbitPlane,Φ t p=F (t,p):=by
  classical
  let Φ:ℝ→EvenPeriodic2 m α:=fun t=>if ht:t∈I then
    reflectedHolder m ha (parametricSlice_smooth hI hF ht) (hr t ht) else 0
  have he(t:ℝ)(ht:t∈I)(p:OrbitPlane):Φ t p=F (t,p):=by simp [Φ,ht]
  refine ⟨Φ,?_,he⟩
  intro t ht
  apply ContinuousAt.continuousWithinAt
  rw [ContinuousAt,Metric.tendsto_nhds]
  intro ε hε
  let C:ℝ≥0:=⟨ε/4,by positivity⟩
  obtain ⟨b,hb0,hsub0⟩:=Metric.mem_nhds_iff.mp (hI.mem_nhds ht)
  let r:=b/2
  have hr0:0<r:=half_pos hb0
  have hsub:closedBall t r⊆I:=fun s hs=>hsub0 (Metric.mem_ball.mpr
    ((Metric.mem_closedBall.mp hs).trans_lt (half_lt_self hb0)))
  let K:=Icc (0:ℝ) (2*Real.pi)×ˢIcc 0 (2*Real.pi)
  let D:=closedBall t r×ˢK
  have hD:IsCompact D:=(isCompact_closedBall t r).prod (isCompact_Icc.prod isCompact_Icc)
  have hj(n:ℕ):UniformContinuousOn (fun z:ℝ×OrbitPlane=>iteratedFDeriv ℝ n (fun p=>F (z.1,p)) z.2) D:=
    hD.uniformContinuousOn_of_continuous ((parametricSlice_jet_continuous hI hF n).mono
      (fun z hz=>⟨hsub hz.1,mem_univ _⟩))
  -- Compact jet control is established separately at every finite order.
  have Hsmall(i:Fin (m+2)):∀ᶠ s in 𝓝 t,s∈I∧∀p∈K,
      ‖iteratedFDeriv ℝ i.val (fun q=>F (s,q)) p-
        iteratedFDeriv ℝ i.val (fun q=>F (t,q)) p‖≤C:=by
    obtain ⟨d,hd,hclose⟩:=Metric.uniformContinuousOn_iff.mp (hj i.val) (ε/4) (by positivity)
    filter_upwards [Metric.ball_mem_nhds t (lt_min hr0 hd)] with s hs
    rw [Metric.mem_ball] at hs
    have hs':s∈closedBall t r:=Metric.mem_closedBall.mpr (hs.trans_le (min_le_left _ _)).le
    refine ⟨hsub hs',?_⟩
    intro p hp
    have hP:dist (s,p) (t,p)<d:=by
      rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg]
      exact hs.trans_le (min_le_right _ _)
    have E:=hclose (s,p) ⟨hs',hp⟩ (t,p) ⟨mem_closedBall_self hr0.le,hp⟩ hP
    rw [dist_eq_norm] at E
    exact E.le
  filter_upwards [Filter.eventually_all.mpr Hsmall,hI.mem_nhds ht] with s hs hsI
  let U:=Φ s-Φ t
  let f:=fun p:OrbitPlane=>F (s,p)-F (t,p)
  have hf:ContDiff ℝ ∞ f:=(parametricSlice_smooth hI hF hsI).sub (parametricSlice_smooth hI hF ht)
  have hfr:IsReflectedEven2D f:=by
    intro x y
    have A:=hr s hsI x y
    have B:=hr t ht x y
    simp [f,A.1,A.2.1,A.2.2.1,A.2.2.2,B.1,B.2.1,B.2.2.1,B.2.2.2]
  have hU:(U.val:OrbitPlane→ℝ)=f:=by
    funext p
    change (Φ s-Φ t) p=_
    rw [EvenPeriodic2.sub_apply,he s hsI,he t ht]
  have hb(n:ℕ)(hn:n≤m+1):∀p:OrbitPlane,‖iteratedFDeriv ℝ n f p‖≤C:=by
    apply reflected_jet_bound_from_cell hfr n
    intro p hp
    change ‖iteratedFDeriv ℝ n ((fun q:OrbitPlane=>F (s,q))-(fun q=>F (t,q))) p‖≤C
    rw [iteratedFDeriv_sub ( (parametricSlice_smooth hI hF hsI).of_le (by simp) )
      ((parametricSlice_smooth hI hF ht).of_le (by simp)),Pi.sub_apply]
    exact (hs ⟨n,by omega⟩).2 p hp
  have hnorm:‖U.val‖≤((2*C:ℝ≥0):ℝ):=by
    apply (BoundedHolder.norm_le_iff U.val (2*C)).2
    rw [hU]
    refine ⟨fun n hn p=>(hb n (by omega) p).trans (by push_cast;linarith [C.coe_nonneg]),?_⟩
    apply BoundedHolder.holderWith_of_lipschitz_bounded _ (hb m (by omega)) ha
    apply lipschitzWith_of_nnnorm_fderiv_le (𝕜:=ℝ)
      ((hf.of_le (show (m+1:ℕ)≤(∞:ℕ∞ω) by simp)).differentiable_iteratedFDeriv
        (by exact_mod_cast Nat.lt_succ_self m))
    intro p
    rw [←NNReal.coe_le_coe,coe_nnnorm,fderiv_iteratedFDeriv,Function.comp_apply,
      LinearIsometryEquiv.norm_map]
    exact hb (m+1) le_rfl p
  rw [dist_eq_norm]
  change ‖U.val‖<ε
  exact hnorm.trans_lt (by push_cast;change 2*(ε/4)<ε;linarith)

end TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients
end
