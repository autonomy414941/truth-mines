/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.SmoothGroupAction.CoordinateAction
public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.CompactSmoothIntegral

/-! # Continuous partial jets of a jointly smooth action -/

@[expose] public noncomputable section

set_option autoImplicit false
open Set Filter
open scoped Manifold ContDiff Topology

namespace TruthMines.Core.Geometry.SmoothGroupAction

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
    exact TruthMines.Core.NumberTheory.Automorphic.Global.iteratedFDeriv_section_prod_open hU hV f hf m z.1 hz.1 (c z.2) (c.map_source hz.2)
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
