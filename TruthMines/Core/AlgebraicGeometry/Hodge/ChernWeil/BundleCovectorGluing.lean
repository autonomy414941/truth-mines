module

public import TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.SmoothForm
public import Mathlib.Geometry.Manifold.VectorBundle.Basic

/-!
# Gluing chart covectors in ordinary bundle frames

Compatible local scalar one-forms in native base charts and bundle frames
give an actual smooth one-form. Bundle frames serve only as a cover;
the gluing is used for a trace and for each entry of an endomorphism form.
-/

@[expose] public section

namespace TruthMines.Core.AlgebraicGeometry.Hodge.WeightedBundleCharts

open Bundle Filter IsManifold Set
open scoped ContDiff Manifold Topology

noncomputable section

variable {E M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [TopologicalSpace F] {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V]

/-- Convert a continuous degree-one covector to an alternating form. -/
def oneCovector : (E →L[ℝ] ℂ) ≃ₗᵢ[ℝ] (E [⋀^Fin 1]→L[ℝ] ℂ) :=
  ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)

local notation "Frame" => Trivialization F (π F V)

abbrev LocalCovectorFamily := ∀ (e : Frame) [MemTrivializationAtlas e], M → E → E →L[ℝ] ℂ

/-- Seed the scalar covector field using native charts and the native
choice of bundle frame. -/
def glueField (β : LocalCovectorFamily (E := E) (F := F) (V := V)) : FormField E M 1 :=
  fun x => by
    change E [⋀^Fin 1]→L[ℝ] ℂ
    exact oneCovector (β (trivializationAt F V x) x (chartAt E x x))

/-- Frame independence and the native base-coordinate chain law suffice
to identify every chart pullback of the seeded scalar covector field. -/
private theorem chartForm_glueField
    (β : LocalCovectorFamily (E := E) (F := F) (V := V))
    (hframe : ∀ (e e' : Frame) [MemTrivializationAtlas e] [MemTrivializationAtlas e']
      {z : M} {y u : E}, y ∈ (chartAt E z).target →
      (chartAt E z).symm y ∈ e.baseSet ∩ e'.baseSet → β e' z y u = β e z y u)
    (hbase : ∀ (e : Frame) [MemTrivializationAtlas e] {x z : M} {y u : E},
      y ∈ (chartTransition (E := E) x z).source → (chartAt E z).symm y ∈ e.baseSet →
      β e z y u =
        β e x (chartTransition (E := E) x z y) (fderiv ℝ (chartTransition (E := E) x z : E → E) y u))
    (e : Frame) [MemTrivializationAtlas e] {z : M} {y : E}
    (hy : y ∈ (chartAt E z).target) (he : (chartAt E z).symm y ∈ e.baseSet) :
    chartForm (glueField β) z y = oneCovector (β e z y) := by
  let x := (chartAt E z).symm y
  let ex := trivializationAt F V x
  let _ : MemTrivializationAtlas ex := inferInstanceAs (MemTrivializationAtlas (trivializationAt F V x))
  have hx : x ∈ (chartAt E x).source := mem_chart_source E x
  have htr : y ∈ (chartTransition (E := E) x z).source := ⟨hy, hx⟩
  have hcenter : mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E x : M → E) x = ContinuousLinearMap.id ℝ E :=
    mfderiv_extChartAt_self (I := 𝓘(ℝ,E)) (x := x)
  have hi : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ ((chartAt E z).symm : E → M) y :=
    contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas z) hy
  have ho : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E x : M → E) x :=
    contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas x) hx
  have hd : fderiv ℝ (chartTransition (E := E) x z : E → E) y =
      mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) ((chartAt E z).symm : E → M) y := by
    have hh := mfderiv_comp y (ho.mdifferentiableAt (by simp)) (hi.mdifferentiableAt (by simp))
    change mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartTransition (E := E) x z : E → E) y =
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E x : M → E) x).comp
        (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) ((chartAt E z).symm : E → M) y) at hh
    rw [hcenter] at hh
    erw [ContinuousLinearMap.id_comp] at hh
    exact (mfderiv_eq_fderiv (f := (chartTransition (E := E) x z : E → E)) (x := y)).symm.trans hh
  have hb : x ∈ ex.baseSet := mem_baseSet_trivializationAt F V x
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [chartForm_apply]
  change β ex x (chartAt E x x) (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) ((chartAt E z).symm : E → M) y (v 0)) =
    β e z y (v 0)
  rw [← hd]
  exact (hbase ex htr hb).symm.trans (hframe e ex hy ⟨he,hb⟩)

/-- Smooth locally compatible scalar covectors on all native frame and
chart overlaps give a true global one-form. This gluing applies to each
matrix entry of the ambient Chern correction. -/
def glueCovector
    (β : LocalCovectorFamily (E := E) (F := F) (V := V))
    (hframe : ∀ (e e' : Frame) [MemTrivializationAtlas e] [MemTrivializationAtlas e']
      {z : M} {y u : E}, y ∈ (chartAt E z).target →
      (chartAt E z).symm y ∈ e.baseSet ∩ e'.baseSet → β e' z y u = β e z y u)
    (hbase : ∀ (e : Frame) [MemTrivializationAtlas e] {x z : M} {y u : E},
      y ∈ (chartTransition (E := E) x z).source → (chartAt E z).symm y ∈ e.baseSet →
      β e z y u =
        β e x (chartTransition (E := E) x z y) (fderiv ℝ (chartTransition (E := E) x z : E → E) y u))
    (hsmooth : ∀ (e : Frame) [MemTrivializationAtlas e] {z : M} {y : E},
      y ∈ (chartAt E z).target → (chartAt E z).symm y ∈ e.baseSet →
      ContDiffAt ℝ ∞ (β e z) y) : SmoothForm E M 1 :=
  ⟨glueField β, fun z y hy => by
    let x := (chartAt E z).symm y
    let e := trivializationAt F V x
    let _ : MemTrivializationAtlas e :=
      inferInstanceAs (MemTrivializationAtlas (trivializationAt F V x))
    have he : x ∈ e.baseSet := mem_baseSet_trivializationAt F V x
    have h : ContDiffAt ℝ ∞ (fun w => oneCovector (β e z w)) y :=
      (oneCovector (E := E)).toContinuousLinearEquiv.contDiff.contDiffAt.comp y
        (hsmooth e hy he)
    refine (h.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [(chartAt E z).open_target.mem_nhds hy,
      (chartAt E z).continuousAt_symm hy (e.open_baseSet.mem_nhds he)] with w hw hw'
    exact chartForm_glueField β hframe hbase e hw hw'⟩

/-- The glued smooth one-form recovers the prescribed covectors in every
native frame and base chart. -/
theorem chartForm_glueCovector
    (β : LocalCovectorFamily (E := E) (F := F) (V := V))
    (hframe : ∀ (e e' : Frame) [MemTrivializationAtlas e] [MemTrivializationAtlas e']
      {z : M} {y u : E}, y ∈ (chartAt E z).target →
      (chartAt E z).symm y ∈ e.baseSet ∩ e'.baseSet → β e' z y u = β e z y u)
    (hbase : ∀ (e : Frame) [MemTrivializationAtlas e] {x z : M} {y u : E},
      y ∈ (chartTransition (E := E) x z).source → (chartAt E z).symm y ∈ e.baseSet →
      β e z y u =
        β e x (chartTransition (E := E) x z y) (fderiv ℝ (chartTransition (E := E) x z : E → E) y u))
    (hsmooth : ∀ (e : Frame) [MemTrivializationAtlas e] {z : M} {y : E},
      y ∈ (chartAt E z).target → (chartAt E z).symm y ∈ e.baseSet →
      ContDiffAt ℝ ∞ (β e z) y)
    (e : Frame) [MemTrivializationAtlas e] {z : M} {y : E}
    (hy : y ∈ (chartAt E z).target) (he : (chartAt E z).symm y ∈ e.baseSet) :
    chartForm (glueCovector β hframe hbase hsmooth).field z y = oneCovector (β e z y) :=
  chartForm_glueField β hframe hbase e hy he

end
end TruthMines.Core.AlgebraicGeometry.Hodge.WeightedBundleCharts
