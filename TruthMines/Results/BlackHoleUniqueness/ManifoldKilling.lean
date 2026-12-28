module

public import TruthMines.Core.Geometry.Lorentzian.KillingEquation
public import TruthMines.Results.BlackHoleUniqueness.ManifoldConnection
public import Mathlib.Tactic.Ring

/-!
# The Killing equation in actual four-dimensional charts
The source field and local test fields need only be differentiable at the point.
This identifies the coordinate-free Lie derivative with the existing three sums in
`lieDerivMetric4`, for any chart in the maximal smooth atlas (not just a preferred frame).
The scalar equation and the project predicate use the already existing component definitions.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle
open scoped ContDiff Manifold Topology
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.BlackHoleUniqueness.ManifoldKilling
open TruthMines.BlackHoleUniqueness.ManifoldConnection
local notation "I₄" => 𝓘(ℝ,Vec4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]

/-- The differential of the chart applied to a genuine tangent field, written on its model target. -/
def fieldInChart4 (c : OpenPartialHomeomorph M Vec4) (K : PseudoRiemannianMetric.TangentField I₄ M) : VecField4 :=
  fun z => AtlasConnection.coordinateVelocity c K (c.symm z)

/-- Differentiability of the field germ gives differentiability of its chart components. -/
theorem fieldInChart4_differentiableAt (c : OpenPartialHomeomorph M Vec4)
    (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M) {p : M} (hp : p ∈ c.source)
    (K : PseudoRiemannianMetric.TangentField I₄ M)
    (hK : MDifferentiableAt I₄ (𝓘(ℝ,Vec4)).tangent (fun z => TotalSpace.mk' Vec4 z (K z)) p) :
    DifferentiableAt ℝ (fieldInChart4 c K) (c p) := by
  have hs := AtlasConnection.coordinateVelocity_mdifferentiable c hc hp K hK
  have ha : MDifferentiableAt I₄ I₄ (AtlasConnection.coordinateVelocity c K) (c.symm (c p)) :=
    (c.left_inv hp).symm ▸ hs
  exact (ha.comp (c p) ((contMDiffAt_symm_of_mem_maximalAtlas hc
    (c.map_source hp)).mdifferentiableAt (by simp))).differentiableAt

/-- In a maximal smooth chart the bracket with a coordinate field is the negative directional derivative. -/
theorem push_bracket_frame (c : OpenPartialHomeomorph M Vec4) (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M)
    {p : M} (hp : p ∈ c.source) (K : PseudoRiemannianMetric.TangentField I₄ M)
    (hK : MDifferentiableAt I₄ (𝓘(ℝ,Vec4)).tangent (fun z => TotalSpace.mk' Vec4 z (K z)) p) (u : Vec4) :
    mvfderiv I₄ c p (VectorField.mlieBracket I₄ K (AtlasChart.field c u) p) =
      -fderiv ℝ (fieldInChart4 c K) (c p) u := by
  let : IsManifold I₄ (minSmoothness ℝ 2) M := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using (inferInstance : IsManifold I₄ 2 M)
  let F : (z : Vec4) → TangentSpace I₄ z := fieldInChart4 c K
  have hF : MDifferentiableAt I₄ (𝓘(ℝ,Vec4)).tangent (fun z => TotalSpace.mk' Vec4 z (F z)) (c p) :=
    by
      rw [mdifferentiableAt_section]
      convert! (fieldInChart4_differentiableAt c hc hp K hK).mdifferentiableAt using 1
      funext z
      simp [F]
  have eq : VectorField.mpullback I₄ I₄ c F =ᶠ[𝓝 p] K := by
    filter_upwards [c.open_source.mem_nhds hp] with q hq
    change AtlasChart.field c (AtlasConnection.coordinateVelocity c K (c.symm (c q))) q = K q
    rw [c.left_inv hq]
    exact AtlasConnection.frame_velocity c hc q hq (K q)
  have nat := VectorField.mpullback_mlieBracket (I := I₄) (I' := I₄) (f := c) (V := F) (W := Function.const Vec4 u) hF
    (ChartFrame.constVector_mdifferentiable u (c p)) (contMDiffAt_of_mem_maximalAtlas hc hp) (by simp)
  have b : VectorField.mlieBracket I₄ (VectorField.mpullback I₄ I₄ c F) (AtlasChart.field c u) p = VectorField.mlieBracket I₄ K (AtlasChart.field c u) p := eq.mlieBracket_vectorField_eq Filter.EventuallyEq.rfl
  calc
    _ = mvfderiv I₄ c p (VectorField.mpullback I₄ I₄ c
        (VectorField.mlieBracket I₄ F (Function.const Vec4 u)) p) := by rw [nat]; exact congrArg _ b.symm
    _ = VectorField.mlieBracket I₄ F (Function.const Vec4 u) (c p) := by
      exact AtlasChart.push_field c hc _ hp
    _ = _ := by
      rw [← VectorField.mlieBracketWithin_univ,VectorField.mlieBracketWithin_eq_lieBracketWithin]
      change fderivWithin ℝ (fun _ : Vec4 => u) univ (c p) (F (c p)) -
        fderivWithin ℝ (fieldInChart4 c K) univ (c p) u = _
      simp

/-- Evaluate the metric on an arbitrary vector and a coordinate vector by the existing Gram matrix. -/
theorem pair_chart_tangent (g : PseudoRiemannianMetric I₄ M) (c : OpenPartialHomeomorph M Vec4)
    (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M) {p : M} (hp : p ∈ c.source) (v : TangentSpace I₄ p) (ν : Fin 4) :
    g.form p v (AtlasChart.field c (basisVec4 ν) p) =
      ∑ σ : Fin 4, ((mvfderiv I₄ c p v) σ) * metricInChart4 g c (c p) σ ν := by
  obtain ⟨b,hb,hr⟩ := exists_chartBasis4 c hc hp
  have hgram := congrFun (ChartMetricGram.gram_mul g p b v) ν
  rw [←metricInChart4_eq_gram g c hp b hb] at hgram
  change (∑ i, metricInChart4 g c (c p) ν i * b.equivFun v i) = g.form p v (b ν) at hgram
  rw [←hb ν,←hgram]
  apply Finset.sum_congr rfl
  intro i _
  rw [hr,metricInChart4_symm g c (c p) ν i]
  exact mul_comm _ _

/-- The coordinate expansion of the scalar derivative of a metric coefficient. -/
theorem metricRate_chart_tangent (g : PseudoRiemannianMetric I₄ M) (c : OpenPartialHomeomorph M Vec4)
    (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M) {p : M} (hp : p ∈ c.source)
    (K : PseudoRiemannianMetric.TangentField I₄ M) (μ ν : Fin 4) :
    g.metricRate K (AtlasChart.field c (basisVec4 μ)) (AtlasChart.field c (basisVec4 ν)) p =
      ∑ σ : Fin 4, fieldInChart4 c K (c p) σ * pderiv4 σ (fun z => metricInChart4 g c z μ ν) (c p) := by
  let f := fun q => g.form q (AtlasChart.field c (basisVec4 μ) q) (AtlasChart.field c (basisVec4 ν) q)
  let u := mvfderiv I₄ c p (K p)
  have coord : fieldInChart4 c K (c p) = u :=
    congrArg (AtlasConnection.coordinateVelocity c K) (c.left_inv hp)
  calc
    (mvfderiv I₄ f p) (K p) = (mvfderiv I₄ f p) (AtlasChart.field c u p) := by
      rw [AtlasConnection.frame_velocity c hc p hp (K p)]
    _ = fderiv ℝ (fun y => metricInChart4 g c y μ ν) (c p) u := AtlasChart.rate c hc hp f u
    _ = _ := by rw [fderiv_apply_eq_sum_pderiv4, coord]

/-- Evaluation at a coordinate commutes with the directional derivative of a differentiable vector map. -/
theorem projected_rate (F : Vec4 → Vec4) {z : Vec4} (hF : DifferentiableAt ℝ F z) (μ σ : Fin 4) :
    pderiv4 μ (fun y => F y σ) z = (fderiv ℝ F z (basisVec4 μ)) σ := by
  let L : Vec4 →L[ℝ] ℝ := EuclideanSpace.proj σ
  have hr := L.hasFDerivAt.comp z hF.hasFDerivAt
  exact congrArg (fun A : Vec4 →L[ℝ] ℝ => A (basisVec4 μ)) hr.fderiv

/-- The two bracket terms give precisely the two positive component-derivative terms of the Killing equation. -/
theorem lieMetric_chart (g : PseudoRiemannianMetric I₄ M)
    (c : OpenPartialHomeomorph M Vec4) (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M) {p : M} (hp : p ∈ c.source)
    (K : PseudoRiemannianMetric.TangentField I₄ M)
    (hK : MDifferentiableAt I₄ (𝓘(ℝ,Vec4)).tangent (fun z => TotalSpace.mk' Vec4 z (K z)) p) (μ ν : Fin 4) :
    g.lieMetric K (AtlasChart.field c (basisVec4 μ)) (AtlasChart.field c (basisVec4 ν)) p =
      lieDerivMetric4 (fieldInChart4 c K) (metricInChart4 g c) (c p) μ ν := by
  let s := fun i : Fin 4 => AtlasChart.field c (basisVec4 i)
  let F := fieldInChart4 c K
  have df : DifferentiableAt ℝ F (c p) := fieldInChart4_differentiableAt c hc hp K hK
  have term (i j : Fin 4) :
      g.form p (VectorField.mlieBracket I₄ K (s i) p) (s j p) =
        -(∑ σ : Fin 4, metricInChart4 g c (c p) σ j * pderiv4 i (fun y => F y σ) (c p)) := by
    rw [pair_chart_tangent g c hc hp _ j, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro σ _
    rw [push_bracket_frame c hc hp K hK, projected_rate F df i σ]
    change -((fderiv ℝ F (c p) (basisVec4 i)) σ) * _ = -(_ * _)
    ring
  unfold PseudoRiemannianMetric.lieMetric lieDerivMetric4
  rw [metricRate_chart_tangent g c hc hp K μ ν]
  change _ - g.form p (VectorField.mlieBracket I₄ K (s μ) p) (s ν p) -
    g.form p (s μ p) (VectorField.mlieBracket I₄ K (s ν) p) = _
  rw [g.symmetric p (s μ p) _, term μ ν,term ν μ,sub_neg_eq_add,sub_neg_eq_add]
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  rw [metricInChart4_symm g c (c p) σ μ]

/-- The geometric Lie derivative vanishes on all differentiable local test
fields exactly when the application's unchanged coordinate Killing equation
vanishes on the chart image. No connection or component identities are assumed. -/
theorem intrinsicKilling_iff_chartKilling4 (g : PseudoRiemannianMetric I₄ M)
    (c : OpenPartialHomeomorph M Vec4) (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M)
    (s : Set M) (hs : s ⊆ c.source) (K : PseudoRiemannianMetric.TangentField I₄ M)
    (hK : ∀ q ∈ s, MDifferentiableAt I₄ (𝓘(ℝ,Vec4)).tangent (fun z => TotalSpace.mk' Vec4 z (K z)) q) :
    g.IsIntrinsicKillingOn K s ↔ IsKillingField4 (fieldInChart4 c K) (metricInChart4 g c) (c '' s) := by
  constructor
  · rintro h _ ⟨p,hp,rfl⟩ μ ν
    rw [← lieMetric_chart g c hc (hs hp) K (hK p hp) μ ν]
    exact h.2 p hp _ _ (AtlasChart.field_mdifferentiable c hc _ (hs hp))
      (AtlasChart.field_mdifferentiable c hc _ (hs hp))
  · intro h
    obtain ⟨D,_,hg,ht,_⟩ := intrinsicChartLeviCivita4_holds (M := M) g
    apply (g.isIntrinsicKillingOn_iff_deformation D hg ht K s hK).2
    intro p hp
    have dK := hK p hp
    let e := fun i : Fin 4 => AtlasChart.field c (basisVec4 i)
    let L := g.deformation D K p
    have frames (i j : Fin 4) : L (e i p) (e j p) = 0 := by
      have hi := AtlasChart.field_mdifferentiable c hc (basisVec4 i) (hs hp)
      have hj := AtlasChart.field_mdifferentiable c hc (basisVec4 j) (hs hp)
      exact (g.lieMetric_eq_deformation D hg ht K (e i) (e j) p dK hi hj).symm.trans
        ((lieMetric_chart g c hc (hs hp) K (hK p hp) i j).trans (h (c p) ⟨p,hp,rfl⟩ i j))
    obtain ⟨b, hb, _⟩ := exists_chartBasis4 c hc (hs hp)
    have row (i : Fin 4) : (L (b i)).toLinearMap = 0 :=
      b.ext fun j => by
        change L (b i) (b j) = 0
        rw [hb i,hb j]
        exact frames i j
    have zero : L.toLinearMap = 0 :=
      b.ext fun i => ContinuousLinearMap.ext fun v => DFunLike.congr_fun (row i) v
    exact ContinuousLinearMap.ext fun u => DFunLike.congr_fun zero u

end TruthMines.BlackHoleUniqueness.ManifoldKilling
