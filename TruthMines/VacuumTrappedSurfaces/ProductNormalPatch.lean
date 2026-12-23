module

public import TruthMines.VacuumTrappedSurfaces.NormalPatchCompatibility
public import TruthMines.VacuumTrappedSurfaces.SpacetimeProductAtlas

/-!
# Native pullback tensors in product normal gauges

The maps below go from the actual product spacetime to the solved manifolds.
The product has the four-vector model of the native vacuum and Cauchy theorems.
Its tangent fields need not be constant in spatial coordinates.
-/
@[expose] public section
noncomputable section
open Set Filter Bundle
open scoped Topology ContDiff Manifold
open scoped TruthMines.VacuumTrappedSurfaces.ProductSpacetime
open TruthMines.Core.Geometry.Lorentzian TruthMines.BlackHoleUniqueness
open TruthMines.BlackHoleUniqueness.ManifoldConnection
open TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
open TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.WaveEvolution
open TruthMines.VacuumTrappedSurfaces.NormalDevelopment
open TruthMines.VacuumTrappedSurfaces.WaveCoordinates
namespace TruthMines.VacuumTrappedSurfaces.GlobalExistence
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "ST₃" => ℝ × Vec3
local notation "I₃" => 𝓘(ℝ,Vec3)
local notation "I₄" => 𝓘(ℝ,Vec4)
local notation "J₄" => 𝓘(ℝ,ST₃)
variable {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]

def productLabel (u : OpenPartialHomeomorph S Vec3) : OpenPartialHomeomorph (ℝ × S) ST₃ :=
  (OpenPartialHomeomorph.refl ℝ).prod u

theorem productLabel_smooth (u : OpenPartialHomeomorph S Vec3) (hu : u ∈ IsManifold.maximalAtlas I₃ ∞ S)
    {q : ℝ × S} (hq : q ∈ (productLabel u).source) :
    ContMDiffAt I₄ J₄ ∞ (productLabel u : ℝ × S → ST₃) q := by
  let c := ProductSpacetime.chart u
  have qc : q ∈ c.source := ⟨hq,mem_univ _⟩
  have sm := splitChart.contDiff.contMDiff.contMDiffAt.comp q
    (contMDiffAt_of_mem_maximalAtlas (ProductSpacetime.chart_mem_maximal hu) qc)
  apply sm.congr_of_eventuallyEq
  exact .of_forall fun y => (splitChart.apply_symm_apply (productLabel u y)).symm

theorem productLabel_inverse_smooth (u : OpenPartialHomeomorph S Vec3) (hu : u ∈ IsManifold.maximalAtlas I₃ ∞ S)
    {v : ST₃} (hv : v ∈ (productLabel u).target) :
    ContMDiffAt J₄ I₄ ∞ ((productLabel u).symm : ST₃ → ℝ × S) v := by
  let c := ProductSpacetime.chart u
  have vc : splitChart.symm v ∈ c.target := by
    change splitChart.symm v ∈ (univ : Set Vec4) ∧ splitChart (splitChart.symm v) ∈ (productLabel u).target
    exact ⟨mem_univ _,(splitChart.apply_symm_apply v).symm ▸ hv⟩
  have sm := (contMDiffAt_symm_of_mem_maximalAtlas (ProductSpacetime.chart_mem_maximal hu) vc).comp v
    splitChart.symm.contDiff.contMDiff.contMDiffAt
  apply sm.congr_of_eventuallyEq
  exact .of_forall fun y => congrArg (fun x : ST₃ => (productLabel u).symm x) (splitChart.apply_symm_apply y).symm

variable {h : PseudoRiemannianMetric I₃ S}
  {k : (s : S) → TangentSpace I₃ s →L[ℝ] TangentSpace I₃ s →L[ℝ] ℝ} {p r : S}

def LocalDevelopment.normalMap (P : LocalDevelopment h k p)
    (A : CoordinateGeodesicChart P.metric P.ambientChart (P.spatial p)) : OpenPartialHomeomorph (ℝ × S) P.U :=
  ((productLabel P.spatial).trans A.chart).trans P.ambientChart.symm

/-- On its true domain, this map is the spacetime isometry candidate whose
metric is actually pulled back, not a weak coordinate solution. -/
theorem LocalDevelopment.normalMap_smooth (P : LocalDevelopment h k p)
    (A : CoordinateGeodesicChart P.metric P.ambientChart (P.spatial p)) {q : ℝ × S}
    (hq : q ∈ (P.normalMap A).source) : ContMDiffAt I₄ I₄ ∞ (P.normalMap A : ℝ × S → P.U) q := by
  obtain ⟨⟨hs,ha⟩,hc⟩ := hq
  exact (contMDiffAt_symm_of_mem_maximalAtlas P.ambient_atlas hc).comp q
    (((A.smooth.contDiffAt (A.chart.open_source.mem_nhds ha)).contMDiffAt).comp q
      (productLabel_smooth P.spatial P.atlas hs))

theorem LocalDevelopment.normalMap_inverse_smooth (P : LocalDevelopment h k p)
    (A : CoordinateGeodesicChart P.metric P.ambientChart (P.spatial p)) {y : P.U}
    (hy : y ∈ (P.normalMap A).target) : ContMDiffAt I₄ I₄ ∞ ((P.normalMap A).symm : P.U → ℝ × S) y := by
  obtain ⟨hc,ha,hs⟩ := hy
  have d₁ : ContMDiffAt I₄ I₄ ∞ (P.ambientChart : P.U → Vec4) y :=
    contMDiffAt_of_mem_maximalAtlas P.ambient_atlas hc
  have d₂ : ContMDiffAt I₄ J₄ ∞ (A.chart.symm : Vec4 → ST₃) (P.ambientChart y) :=
    (A.smooth_inverse.contDiffAt (A.chart.open_target.mem_nhds ha)).contMDiffAt
  have d₃ : ContMDiffAt J₄ I₄ ∞ ((productLabel P.spatial).symm : ST₃ → ℝ × S)
      (A.chart.symm (P.ambientChart y)) := productLabel_inverse_smooth P.spatial P.atlas hs
  exact d₃.comp (f := (A.chart.symm : Vec4 → ST₃) ∘ (P.ambientChart : P.U → Vec4)) y (d₂.comp y d₁)

def LocalDevelopment.normalForm (P : LocalDevelopment h k p)
    (A : CoordinateGeodesicChart P.metric P.ambientChart (P.spatial p)) (q : ℝ × S) :
    TangentSpace I₄ q →L[ℝ] TangentSpace I₄ q →L[ℝ] ℝ :=
  AtlasChart.pullbackBilinear P.metric.form (P.normalMap A : ℝ × S → P.U) q

/-- The native pullback evaluated on arbitrary tangent vectors agrees with
the product-coordinate pairing, after pushing those vectors by the actual
spatial label chart. -/
theorem LocalDevelopment.normalForm_in_label (P : LocalDevelopment h k p)
    (A : CoordinateGeodesicChart P.metric P.ambientChart (P.spatial p)) {q : ℝ × S}
    (hq : q ∈ (P.normalMap A).source) (v w : TangentSpace I₄ q) :
    P.normalForm A q v w = A.pairing (productLabel P.spatial q)
      (mvfderiv I₄ (productLabel P.spatial) q v) (mvfderiv I₄ (productLabel P.spatial) q w) := by
  let l := productLabel P.spatial
  let f := P.normalMap A
  let c := P.ambientChart
  have cs : f q ∈ c.source := c.map_target hq.2
  have val : c (f q) = A.chart (l q) := c.right_inv hq.2
  have same : (c : P.U → Vec4) ∘ (f : ℝ × S → P.U) =ᶠ[𝓝 q] (A.chart : ST₃ → Vec4) ∘ (l : ℝ × S → ST₃) := by
    filter_upwards [f.open_source.mem_nhds hq] with y hy
    exact c.right_inv hy.2
  have dc := (contMDiffAt_of_mem_maximalAtlas P.ambient_atlas cs).mdifferentiableAt (by simp)
  have df := (P.normalMap_smooth A hq).mdifferentiableAt (by simp)
  have da : MDifferentiableAt J₄ I₄ (A.chart : ST₃ → Vec4) (l q) :=
    ((A.smooth.contDiffAt (A.chart.open_source.mem_nhds hq.1.2)).differentiableAt (by simp)).mdifferentiableAt
  have dl : MDifferentiableAt I₄ J₄ (l : ℝ × S → ST₃) q := (productLabel_smooth P.spatial P.atlas hq.1.1).mdifferentiableAt (by simp)
  have jet (b : TangentSpace I₄ q) : mvfderiv I₄ c (f q) (mfderiv I₄ I₄ f q b) =
      fderiv ℝ (A.chart : ST₃ → Vec4) (l q) (mvfderiv I₄ l q b) := by
    have e : mvfderiv I₄ ((c : P.U → Vec4) ∘ (f : ℝ × S → P.U)) q b =
        mvfderiv I₄ ((A.chart : ST₃ → Vec4) ∘ (l : ℝ × S → ST₃)) q b := by
      unfold mvfderiv
      rw [same.mfderiv_eq (I := I₄) (I' := I₄)]
      rfl
    rw [mvfderiv_comp q dc df,ContinuousLinearMap.comp_apply,mvfderiv_comp (f := (l : ℝ × S → ST₃)) q da dl,
      ContinuousLinearMap.comp_apply,mvfderiv_eq_fderiv] at e
    exact e
  have pair := chart_matrix_pairing P.metric.toPseudoRiemannianMetric c P.ambient_atlas cs
    (mfderiv I₄ I₄ f q v) (mfderiv I₄ I₄ f q w)
  rw [val,jet v,jet w] at pair
  exact pair.symm

end TruthMines.VacuumTrappedSurfaces.GlobalExistence
