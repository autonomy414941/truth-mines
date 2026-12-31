/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.SmoothGroupAction.InvariantCore
public import Mathlib.Geometry.Manifold.Algebra.SMul
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-! # Coordinate action and its actual tangent representation at a fixed point -/

@[expose] public noncomputable section

set_option autoImplicit false

open Set Filter
open scoped Manifold ContDiff Topology

namespace TruthMines.Core.Geometry.SmoothGroupAction

variable {G M E : Type*}
  [NormedAddCommGroup E] [Group G]
  [TopologicalSpace M] [ChartedSpace E M] [MulAction G M]

/-- The actual coordinates of the invariant part of the chart at `p`. -/
def chartActionDomain (G : Type*) [Group G] [MulAction G M] (p : M) : Set E :=
  chartAt E p '' invariantCore G (chartAt E p).source

/-- The action in the chart at `p` (used only on the invariant chart domain). -/
def chartAction (p : M) (g : G) (u : E) : E :=
  chartAt E p (g • (chartAt E p).symm u)

theorem chartActionDomain_open [TopologicalSpace G] [CompactSpace G] [ContinuousSMul G M]
    (p : M) : IsOpen (chartActionDomain (E:=E) G p) :=
  (chartAt E p).isOpen_image_of_subset_source
    (isOpen_invariantCore G (chartAt E p).open_source) (invariantCore_subset G _)

theorem chartActionDomain_subset_target (p : M) :
    chartActionDomain (E:=E) G p ⊆ (chartAt E p).target := by
  rintro _ ⟨x,hx,rfl⟩
  exact (chartAt E p).map_source (invariantCore_subset G _ hx)

theorem chartActionDomain_symm_mem (p : M) {u : E}
    (hu : u ∈ chartActionDomain (E:=E) G p) :
    (chartAt E p).symm u ∈ invariantCore G (chartAt E p).source := by
  obtain ⟨x,hx,rfl⟩ := hu
  rw [(chartAt E p).left_inv (invariantCore_subset G _ hx)]
  exact hx

theorem chartActionDomain_mem_fixed (p : M) (hfix : ∀ g : G, g • p = p) :
    chartAt E p p ∈ chartActionDomain (E:=E) G p :=
  ⟨p,fixed_mem_invariantCore G (mem_chart_source E p) hfix,rfl⟩

theorem chartAction_mem (p : M) (g : G) {u : E}
    (hu : u ∈ chartActionDomain (E:=E) G p) :
    chartAction p g u ∈ chartActionDomain (E:=E) G p :=
  ⟨g • (chartAt E p).symm u,smul_mem_invariantCore G (chartActionDomain_symm_mem p hu) g,rfl⟩

theorem chartAction_one (p : M) {u : E} (hu : u ∈ chartActionDomain (E:=E) G p) :
    chartAction p (1 : G) u = u := by
  rw [chartAction,one_smul,(chartAt E p).right_inv (chartActionDomain_subset_target p hu)]

theorem chartAction_mul (p : M) (g h : G) {u : E}
    (hu : u ∈ chartActionDomain (E:=E) G p) :
    chartAction p (g * h) u = chartAction p g (chartAction p h u) := by
  unfold chartAction
  rw [(chartAt E p).left_inv
    (invariantCore_subset G _ (smul_mem_invariantCore G (chartActionDomain_symm_mem p hu) h)),
    mul_smul]

theorem chartAction_fixed (p : M) (hfix : ∀ g : G, g • p = p) (g : G) :
    chartAction p g (chartAt E p p) = chartAt E p p := by
  rw [chartAction,(chartAt E p).left_inv (mem_chart_source E p),hfix g]

section Smooth

variable {F : Type*} [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace G] [CompactSpace G] [ChartedSpace F G]
  [IsManifold (𝓘(ℝ,E)) ∞ M]
  [hAct : ContMDiffSMul (𝓘(ℝ,F)) (𝓘(ℝ,E)) ∞ G M]

omit [IsManifold (𝓘(ℝ,E)) ∞ M] in
include hAct in
theorem chartActionDomain_open_of_smooth (p : M) :
    IsOpen (chartActionDomain (E:=E) G p) := by
  let _ : ContinuousSMul G M := ContMDiffSMul.continuousSMul
    (I:=𝓘(ℝ,F)) (I':=𝓘(ℝ,E)) ∞
  exact chartActionDomain_open p

omit [CompactSpace G] in
/-- The coordinate action is jointly smooth on the actual invariant domain. -/
theorem contMDiffOn_chartAction (p : M) :
    ContMDiffOn ((𝓘(ℝ,F)).prod (𝓘(ℝ,E))) (𝓘(ℝ,E)) ∞
      (fun z : G × E => chartAction p z.1 z.2)
      ((univ : Set G) ×ˢ chartActionDomain (E:=E) G p) := by
  let S := (univ : Set G) ×ˢ chartActionDomain (E:=E) G p
  have h1 : ContMDiffOn ((𝓘(ℝ,F)).prod (𝓘(ℝ,E))) (𝓘(ℝ,F)) ∞
      (Prod.fst : G × E → G) S := contMDiff_fst.contMDiffOn
  have h2 : ContMDiffOn ((𝓘(ℝ,F)).prod (𝓘(ℝ,E))) (𝓘(ℝ,E)) ∞
      (fun z : G × E => (chartAt E p).symm z.2) S :=
    (contMDiffOn_chart_symm (I:=𝓘(ℝ,E)) (n:=∞) (x:=p)).comp
      contMDiff_snd.contMDiffOn (fun z hz => chartActionDomain_subset_target p hz.2)
  exact (contMDiffOn_chart (I:=𝓘(ℝ,E)) (n:=∞) (x:=p)).comp (h1.smul h2)
    (fun z hz => by
      change z.1 • (chartAt E p).symm z.2 ∈ (chartAt E p).source
      exact invariantCore_subset G (chartAt E p).source
        (smul_mem_invariantCore G (chartActionDomain_symm_mem p hz.2) z.1))

omit [CompactSpace G] in
include hAct in
theorem contDiffOn_chartAction_section (p : M) (g : G) :
    ContDiffOn ℝ ∞ (chartAction p g) (chartActionDomain (E:=E) G p) := by
  apply ContMDiffOn.contDiffOn
  exact (contMDiffOn_chartAction (F:=F) p).comp
    (contMDiff_const.prodMk contMDiff_id).contMDiffOn
    (fun u hu => ⟨mem_univ g,hu⟩)

/-- The derivative in the native chart, i.e. the actual tangent action in
the standard identification of the tangent space with the model vector space. -/
def fixedPointDerivative (p : M) (g : G) : E →L[ℝ] E :=
  fderiv ℝ (chartAction p g) (chartAt E p p)

include hAct in
theorem hasFDerivAt_chartAction_fixed (p : M) (hfix : ∀ g : G, g • p = p) (g : G) :
    HasFDerivAt (chartAction p g) (fixedPointDerivative p g) (chartAt E p p) := by
  exact (((contDiffOn_chartAction_section (F:=F) p g).contDiffAt
    ((chartActionDomain_open_of_smooth (F:=F) p).mem_nhds (chartActionDomain_mem_fixed p hfix))).differentiableAt
    (by simp)).hasFDerivAt

include hAct in
theorem fixedPointDerivative_one (p : M) (hfix : ∀ g : G, g • p = p) :
    fixedPointDerivative p (1 : G) = ContinuousLinearMap.id ℝ E := by
  have he : chartAction p (1 : G) =ᶠ[𝓝 (chartAt E p p)] (id : E → E) := by
    filter_upwards [(chartActionDomain_open_of_smooth (F:=F) p).mem_nhds
      (chartActionDomain_mem_fixed p hfix)] with u hu
    exact chartAction_one p hu
  exact ((hasFDerivAt_chartAction_fixed (E:=E) (F:=F) p hfix 1).congr_of_eventuallyEq he.symm).unique
    (hasFDerivAt_id _)

include hAct in
theorem fixedPointDerivative_mul (p : M) (hfix : ∀ g : G, g • p = p) (g h : G) :
    fixedPointDerivative (E:=E) p (g * h) =
      (fixedPointDerivative (E:=E) p g).comp (fixedPointDerivative (E:=E) p h) := by
  have he : chartAction p (g * h) =ᶠ[𝓝 (chartAt E p p)]
      chartAction p g ∘ chartAction p h := by
    filter_upwards [(chartActionDomain_open_of_smooth (F:=F) p).mem_nhds
      (chartActionDomain_mem_fixed p hfix)] with u hu
    exact chartAction_mul p g h hu
  have hg := hasFDerivAt_chartAction_fixed (E:=E) (F:=F) p hfix g
  rw [← chartAction_fixed (E:=E) p hfix h] at hg
  have hd := hg.comp (chartAt E p p) (hasFDerivAt_chartAction_fixed (E:=E) (F:=F) p hfix h)
  exact (hasFDerivAt_chartAction_fixed (E:=E) (F:=F) p hfix (g * h)).unique
    (hd.congr_of_eventuallyEq he)

end Smooth

end TruthMines.Core.Geometry.SmoothGroupAction
