/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.SmoothGroupAction.CoordinateAction
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Continuous partial jets of a jointly smooth action -/

@[expose] public noncomputable section

set_option autoImplicit false
open Set Filter
open scoped Manifold ContDiff Topology

namespace TruthMines.Core.Geometry.SmoothGroupAction

private theorem partialJet_product
    {A B V : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {s : Set A} {t : Set B} (hs : IsOpen s) (ht : IsOpen t)
    (f : A × B → V) (hf : ContDiffOn ℝ ∞ f (s ×ˢ t))
    (m : ℕ) (x : A) (hx : x ∈ s) (z : B) (hz : z ∈ t) :
    iteratedFDeriv ℝ m (fun a => f (a,z)) x =
      (iteratedFDeriv ℝ m f (x,z)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inl ℝ A B) := by
  let L := ContinuousLinearMap.inl ℝ A B
  let W := (fun b : B => b + z) ⁻¹' t
  let g (p : A × B) := f (p + (0,z))
  have hW : IsOpen W := ht.preimage (continuous_id.add continuous_const)
  have hg : ContDiffOn ℝ ∞ g (s ×ˢ W) :=
    hf.comp (contDiff_id.add contDiff_const).contDiffOn
      (fun p hp => ⟨by simpa using hp.1,hp.2⟩)
  have hpre : L ⁻¹' (s ×ˢ W) = s := by
    ext a
    simp [L,W,hz]
  have hL : L x ∈ s ×ˢ W := by
    simp [L,W,hx,hz]
  have h := L.iteratedFDerivWithin_comp_right hg (hs.prod hW).uniqueDiffOn
    (show UniqueDiffOn ℝ (L ⁻¹' (s ×ˢ W)) from hpre.symm ▸ hs.uniqueDiffOn)
    hL (i:=m) (by simp)
  rw [hpre,iteratedFDerivWithin_of_isOpen m hs hx,
    iteratedFDerivWithin_of_isOpen m (hs.prod hW) hL] at h
  have he : g ∘ L = (fun a => f (a,z)) := by
    funext a
    change f ((a,0)+(0,z)) = f (a,z)
    simp
  have hgx : iteratedFDeriv ℝ m g (L x) = iteratedFDeriv ℝ m f (x,z) := by
    rw [show g = (fun p => f (p+(0,z))) from rfl,iteratedFDeriv_comp_add_right]
    congr
    simp [L]
  rw [he,hgx] at h
  exact h

variable {G M E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Group G] [TopologicalSpace G]
  [CompactSpace G] [ChartedSpace F G] [hG : IsManifold (𝓘(ℝ,F)) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ,E)) ∞ M]
  [MulAction G M] [hAct : ContMDiffSMul (𝓘(ℝ,F)) (𝓘(ℝ,E)) ∞ G M]

/-- Iterated ordinary derivatives in the vector variable of the native chart action. -/
def chartActionJet (p : M) (m : ℕ) (u : E) (g : G) : E [×m]→L[ℝ] E :=
  iteratedFDeriv ℝ m (chartAction p g) u

include hAct hG in
/-- Partial jets vary continuously in both the group and vector variables. The
group variable is treated in an arbitrary local chart, not a matrix-group embedding. -/
theorem continuousOn_chartActionJet (p : M) (m : ℕ) :
    ContinuousOn (fun q : E × G => chartActionJet p m q.1 q.2)
      (chartActionDomain (E:=E) G p ×ˢ (univ : Set G)) := by
  intro q hq
  let U := chartActionDomain (E:=E) G p
  let c := chartAt F q.2
  let V := c.target
  have hU : IsOpen U := chartActionDomain_open_of_smooth (F:=F) p
  have hV : IsOpen V := c.open_target
  let f (z : E × F) := chartAction p (c.symm z.2) z.1
  have hc : ContMDiffOn (𝓘(ℝ,F)) (𝓘(ℝ,F)) ∞ c.symm c.target :=
    contMDiffOn_chart_symm (I:=𝓘(ℝ,F)) (n:=∞) (x:=q.2)
  have hcd : ContMDiffOn ((𝓘(ℝ,E)).prod (𝓘(ℝ,F))) ((𝓘(ℝ,F)).prod (𝓘(ℝ,E))) ∞
      (fun z : E × F => (c.symm z.2,z.1)) (U ×ˢ V) :=
    (hc.comp contMDiff_snd.contMDiffOn (fun z hz => hz.2)).prodMk contMDiff_fst.contMDiffOn
  have hfmd := (contMDiffOn_chartAction (F:=F) p).comp hcd
    (fun z hz => ⟨mem_univ _,hz.1⟩)
  have hf : ContDiffOn ℝ ∞ f (U ×ˢ V) := by
    apply ContMDiffOn.contDiffOn
    rw [modelWithCornersSelf_prod,← chartedSpaceSelf_prod]
    exact hfmd
  let L := ContinuousLinearMap.inl ℝ E F
  let J (z : E × F) :=
    (iteratedFDeriv ℝ m f z).compContinuousLinearMap (fun _ => L)
  have hj : ContinuousOn J (U ×ˢ V) := by
    have hjet : ContinuousOn (iteratedFDeriv ℝ m f) (U ×ˢ V) := by
      intro z hz
      exact ((hf.contDiffAt ((hU.prod hV).mem_nhds hz)).iteratedFDeriv_right
        (m:=0) (i:=m) (by simp)).continuousAt.continuousWithinAt
    let R : ((E×F) [×m]→L[ℝ] E)→L[ℝ](E [×m]→L[ℝ] E) :=
      ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin m => L)
    exact R.continuous.comp_continuousOn hjet
  have hcoord : ContinuousOn (fun z : E × G => (z.1,c z.2)) (U ×ˢ c.source) :=
    continuous_fst.continuousOn.prodMk
      (c.continuousOn.comp continuous_snd.continuousOn (fun z hz => hz.2))
  have hjc := hj.comp hcoord (fun z hz => ⟨hz.1,c.map_source hz.2⟩)
  have hfinal : ContinuousOn (fun z : E × G => chartActionJet p m z.1 z.2)
      (U ×ˢ c.source) := by
    apply hjc.congr
    intro z hz
    have he : (fun a => f (a,c z.2)) = chartAction p z.2 := by
      funext a
      unfold f
      rw [c.left_inv hz.2]
    change iteratedFDeriv ℝ m (chartAction p z.2) z.1 =
      (iteratedFDeriv ℝ m f (z.1,c z.2)).compContinuousLinearMap (fun _ => L)
    rw [← he]
    exact partialJet_product hU hV f hf m z.1 hz.1 (c z.2) (c.map_source hz.2)
  exact (hfinal.continuousAt ((hU.prod c.open_source).mem_nhds
    ⟨hq.1,mem_chart_source F q.2⟩)).continuousWithinAt

include hAct hG in
theorem continuous_fixedPointDerivative (p : M) (hfix : ∀ g : G, g • p = p) :
    Continuous (fixedPointDerivative (E:=E) p : G → E →L[ℝ] E) := by
  have h := (continuousOn_chartActionJet (E:=E) (F:=F) p 1).comp_continuous
    (show Continuous (fun g : G => (chartAt E p p,g)) from
      continuous_const.prodMk continuous_id)
    (fun g => ⟨chartActionDomain_mem_fixed (E:=E) p hfix,mem_univ g⟩)
  have hc := (continuousMultilinearCurryFin1 ℝ E E).continuous.comp h
  convert hc using 1
  funext g
  ext x
  simp [chartActionJet,fixedPointDerivative,continuousMultilinearCurryFin1_apply]

end TruthMines.Core.Geometry.SmoothGroupAction
