/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
import Mathlib.Tactic

/-! # Actual recharting of a boundaryless model to a vector-space model

A new charted-space structure is explicitly obtained by postcomposing
the existing charts with the homeomorphism of the boundaryless model
and a genuine continuous linear equivalence. The transition maps are
conjugate by the linear equivalence. The original charted space
remains unchanged and the identity is proven to be a diffeomorphism
between the two actual structures. -/

@[expose] public noncomputable section
open Set Filter Function
open scoped ContDiff Manifold Topology
namespace TruthMines.Results.KerrDeSitterUniqueness.NativeSelfModel
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {E F H M:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M]
variable (I:ModelWithCorners ℝ E H) [I.Boundaryless] (L:E≃L[ℝ]F)
local notation "IF" => 𝓘(ℝ,F)

/-- The genuine homeomorphism between the two model spaces. -/
def modelHomeomorph:H≃ₜF:=I.toHomeomorph.trans L.toHomeomorph

def postChart (c:OpenPartialHomeomorph M H):OpenPartialHomeomorph M F:=
  c.transHomeomorph (modelHomeomorph I L)

/-- A separate charted space, not an identification of the old
charted-space structure with an unrelated model. -/
@[instance_reducible] def selfChartedSpace:ChartedSpace F M where
  atlas:=(postChart I L) '' atlas H M
  chartAt p:=postChart I L (chartAt H p)
  mem_chart_source p:=mem_chart_source H p
  chart_mem_atlas p:=⟨chartAt H p,chart_mem_atlas H p,rfl⟩

omit [ChartedSpace H M] in
theorem postChart_source (c:OpenPartialHomeomorph M H):
    (postChart I L c).source=c.source:=rfl

omit [ChartedSpace H M] in
theorem postChart_target (c:OpenPartialHomeomorph M H):
    (postChart I L c).target=(fun z:F=>I.symm (L.symm z)) ⁻¹' c.target:=rfl

omit [ChartedSpace H M] in
theorem postChart_apply (c:OpenPartialHomeomorph M H)(p:M):
    postChart I L c p=L (I (c p)):=rfl

omit [ChartedSpace H M] in
theorem postChart_symm_apply (c:OpenPartialHomeomorph M H)(z:F):
    (postChart I L c).symm z=c.symm (I.symm (L.symm z)):=rfl

theorem self_chartAt (p:M):
    letI:=selfChartedSpace (M:=M) I L
    chartAt F p=postChart I L (chartAt H p):=rfl

theorem self_extChartAt_apply (p q:M):
    letI:=selfChartedSpace (M:=M) I L
    extChartAt IF p q=L (extChartAt I p q):=rfl

theorem self_extChartAt_symm_apply (p:M)(z:F):
    letI:=selfChartedSpace (M:=M) I L
    (extChartAt IF p).symm z=(extChartAt I p).symm (L.symm z):=rfl

variable [IsManifold I ∞ M]

/-- Actual smoothness of the newly defined atlas, via the conjugation
of the original extended coordinate transition maps. -/
theorem self_isManifold:
    letI:=selfChartedSpace (M:=M) I L
    IsManifold IF ∞ M:=by
  let _:ChartedSpace F M:=selfChartedSpace (M:=M) I L
  apply isManifold_of_contDiffOn IF ∞ M
  intro a b ha hb
  change a∈(postChart I L) '' atlas H M at ha
  change b∈(postChart I L) '' atlas H M at hb
  obtain ⟨c,hc,rfl⟩:=ha
  obtain ⟨d,hd,rfl⟩:=hb
  have old:=((contDiffGroupoid ∞ I).compatible hc hd).1
  let U:=I.symm ⁻¹' (c.symm.trans d).source ∩ range I
  have hOld:ContDiffOn ℝ ∞ (I ∘ (c.symm.trans d) ∘ I.symm) U:=old
  let V:=((postChart I L c).symm.trans (postChart I L d)).source
  have sub:MapsTo L.symm V U:=by
    intro z hz
    change z∈(postChart I L c).target ∧ (postChart I L c).symm z∈(postChart I L d).source at hz
    rw [postChart_target,postChart_symm_apply,postChart_source] at hz
    refine ⟨?_,?_⟩
    · exact hz
    · rw [I.range_eq_univ]
      exact mem_univ _
  have H:=L.contDiff.comp_contDiffOn (hOld.comp L.symm.contDiff.contDiffOn sub)
  change ContDiffOn ℝ ∞ (L ∘ (I ∘ (c.symm.trans d) ∘ I.symm) ∘ L.symm) V at H
  exact H.mono (fun z hz=>hz.1)

omit [IsManifold I ∞ M] in
/-- The underlying identity is smooth from the original model to the
new self model, because the actual extended-chart formula is L. -/
theorem self_identity_forward:
    letI:=selfChartedSpace (M:=M) I L
    ContMDiff I IF ∞ (id:M→M):=by
  let _:ChartedSpace F M:=selfChartedSpace (M:=M) I L
  intro p
  rw [contMDiffAt_iff]
  refine ⟨continuousAt_id,?_⟩
  have eq:(extChartAt IF p ∘ (id:M→M) ∘ (extChartAt I p).symm)=ᶠ[𝓝 (extChartAt I p p)]
      (L:E→F):=by
    filter_upwards [(isOpen_extChartAt_target (I:=I) p).mem_nhds
      ((extChartAt I p).map_source (mem_extChartAt_source p))] with z hz
    change extChartAt IF p ((extChartAt I p).symm z)=L z
    rw [self_extChartAt_apply I L p, (extChartAt I p).right_inv hz]
  exact ((L.contDiff.contDiffAt.congr_of_eventuallyEq eq).contDiffWithinAt)

omit [IsManifold I ∞ M] in
/-- The opposite identity is genuinely smooth in the new model:
the actual coordinate formula is the inverse linear equivalence. -/
theorem self_identity_backward:
    letI:=selfChartedSpace (M:=M) I L
    ContMDiff IF I ∞ (id:M→M):=by
  let _:ChartedSpace F M:=selfChartedSpace (M:=M) I L
  intro p
  rw [contMDiffAt_iff]
  refine ⟨continuousAt_id,?_⟩
  have hP:extChartAt I p p∈(extChartAt I p).target:=
    (extChartAt I p).map_source (mem_extChartAt_source p)
  have hOpen:IsOpen ((L.symm:F→E) ⁻¹' (extChartAt I p).target):=
    (isOpen_extChartAt_target (I:=I) p).preimage L.symm.continuous
  have hnew:extChartAt IF p p∈(L.symm:F→E) ⁻¹' (extChartAt I p).target:=by
    change L.symm (extChartAt IF p p)∈(extChartAt I p).target
    rw [self_extChartAt_apply I L p,L.symm_apply_apply]
    exact hP
  have eq:(extChartAt I p ∘ (id:M→M) ∘ (extChartAt IF p).symm)=ᶠ[𝓝 (extChartAt IF p p)]
      (L.symm:F→E):=by
    filter_upwards [hOpen.mem_nhds hnew] with z hz
    change extChartAt I p ((extChartAt IF p).symm z)=L.symm z
    rw [self_extChartAt_symm_apply I L p,(extChartAt I p).right_inv hz]
  exact ((L.symm.contDiff.contDiffAt.congr_of_eventuallyEq eq).contDiffWithinAt)

omit [IsManifold I ∞ M] in
/-- The literal tangent differential of the genuine forward identity
is the model linear equivalence, computed in the actual preferred
extended charts. -/
theorem self_identity_mfderiv (p:M):
    letI:=selfChartedSpace (M:=M) I L
    mfderiv I IF (id:M→M) p=L.toContinuousLinearMap:=by
  let _:ChartedSpace F M:=selfChartedSpace (M:=M) I L
  have hm:MDifferentiableAt I IF (id:M→M) p:=
    (self_identity_forward (M:=M) I L p).mdifferentiableAt (by simp)
  have eq:writtenInExtChartAt I IF p (id:M→M)=ᶠ[𝓝 (extChartAt I p p)] (L:E→F):=by
    filter_upwards [(isOpen_extChartAt_target (I:=I) p).mem_nhds
      ((extChartAt I p).map_source (mem_extChartAt_source p))] with z hz
    change extChartAt IF p ((extChartAt I p).symm z)=L z
    rw [self_extChartAt_apply I L p,(extChartAt I p).right_inv hz]
  rw [hm.mfderiv_abuse,I.range_eq_univ,fderivWithin_univ,eq.fderiv_eq]
  change fderiv ℝ (⇑L.toContinuousLinearMap) _=L.toContinuousLinearMap
  exact L.toContinuousLinearMap.fderiv

omit [IsManifold I ∞ M] in
/-- The actual inverse identity has the inverse differential, again
from its genuine extended-chart expression. -/
theorem self_identity_symm_mfderiv (p:M):
    letI:=selfChartedSpace (M:=M) I L
    mfderiv IF I (id:M→M) p=L.symm.toContinuousLinearMap:=by
  let _:ChartedSpace F M:=selfChartedSpace (M:=M) I L
  have hm:MDifferentiableAt IF I (id:M→M) p:=
    (self_identity_backward (M:=M) I L p).mdifferentiableAt (by simp)
  have hOpen:IsOpen ((L.symm:F→E) ⁻¹' (extChartAt I p).target):=
    (isOpen_extChartAt_target (I:=I) p).preimage L.symm.continuous
  have hnew:extChartAt IF p p∈(L.symm:F→E) ⁻¹' (extChartAt I p).target:=by
    change L.symm (extChartAt IF p p)∈(extChartAt I p).target
    rw [self_extChartAt_apply I L p,L.symm_apply_apply]
    exact (extChartAt I p).map_source (mem_extChartAt_source p)
  have eq:writtenInExtChartAt IF I p (id:M→M)=ᶠ[𝓝 (extChartAt IF p p)] (L.symm:F→E):=by
    filter_upwards [hOpen.mem_nhds hnew] with z hz
    change extChartAt I p ((extChartAt IF p).symm z)=L.symm z
    rw [self_extChartAt_symm_apply I L p,(extChartAt I p).right_inv hz]
  rw [hm.mfderiv_abuse,ModelWithCorners.range_eq_univ IF,fderivWithin_univ,eq.fderiv_eq]
  change fderiv ℝ (⇑L.symm.toContinuousLinearMap) _=L.symm.toContinuousLinearMap
  exact L.symm.toContinuousLinearMap.fderiv

/-- A genuine identity diffeomorphism between different model charted
spaces, not a cast identifying their tangent-bundle structures. -/
def selfModelDiffeomorph:
    letI:=selfChartedSpace (M:=M) I L
    M ≃ₘ⟮I,IF⟯ M:=by
  letI:=selfChartedSpace (M:=M) I L
  exact ⟨Equiv.refl M,self_identity_forward I L,self_identity_backward I L⟩

omit [IsManifold I ∞ M] in
theorem selfModelDiffeomorph_apply (p:M):
    letI:=selfChartedSpace (M:=M) I L
    selfModelDiffeomorph I L p=p:=rfl

omit [IsManifold I ∞ M] in
theorem selfModelDiffeomorph_symm_apply (p:M):
    letI:=selfChartedSpace (M:=M) I L
    (selfModelDiffeomorph I L).symm p=p:=rfl

end TruthMines.Results.KerrDeSitterUniqueness.NativeSelfModel
