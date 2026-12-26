module

public import TruthMines.Results.VacuumSimilarityRigidity.UniformEnergy
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Summable curvature energy on disjoint zooms -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Filter MeasureTheory
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence
namespace TruthMines.Results.VacuumSimilarityRigidity
local notation "I₄" => 𝓘(ℝ, V)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold I₄ ∞ M]
local notation "Fld" => PseudoRiemannianMetric.TangentField I₄ M
local notation "Conn" => CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _)

/-! ## Transport of the energy on closed zoom balls -/

section

theorem compact_patch : IsCompact patch := isCompact_closedBall _ _
theorem measurable_patch : MeasurableSet patch := compact_patch.measurableSet

omit [ChartedSpace V M] [IsManifold I₄ ∞ M] in
theorem flat_target (e : OpenPartialHomeomorph M V) :
    (e.extend I₄).target = e.target := by
  rw [e.extend_target', show ⇑I₄ = id from rfl, Set.image_id]

variable {g : LorentzianMetric I₄ M}
  {D : CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _)} (r : Region g D)

def tile (z : Zooms r) (n : ℕ) : Set M := (z.e n).symm '' patch

theorem tile_compact (z : Zooms r) (n : ℕ) : IsCompact (tile r z n) :=
  compact_patch.image_of_continuousOn ((z.e n).continuousOn_symm.mono (z.covers n))

theorem tile_location (z : Zooms r) (n : ℕ) {p : M} (hp : p ∈ tile r z n) :
    p ∈ r.domain ∧ r.φ p = 1 ∧ p ∈ (z.e n).source := by
  obtain ⟨y,hy,rfl⟩ := hp
  obtain ⟨hu,hφ⟩ := z.location n y hy
  exact ⟨hu,hφ,(z.e n).map_target (z.covers n hy)⟩

theorem continuous_density (z : Zooms r) (n : ℕ) :
    ContinuousOn (chartVolumeDensity g.toPseudoRiemannianMetric (z.e n)) patch := by
  apply (chartVolumeDensity_contDiffOn _ (z.atlas n)).continuousOn.mono
  rw [flat_target]
  exact z.covers n

variable [MeasurableSpace M] [BorelSpace M]

private theorem positive_integral (m : PseudoRiemannianMetric I₄ M)
    {e : OpenPartialHomeomorph M V} (he : e ∈ IsManifold.maximalAtlas I₄ ∞ M)
    {f : M → ℝ} (hf : Measurable f) (hn : ∀ p, 0 ≤ f p) :
    (∫ p, f p ∂(chartMeasure m e)) = ∫ y in (e.extend I₄).target,
      chartVolumeDensity m e y * f ((e.extend I₄).symm y) := by
  have ht : MeasurableSet (e.extend I₄).target := measurableSet_extend_target e
  have hm := (chartVolumeDensity_contDiffOn m he).continuousOn.aemeasurable
    (μ := volume) ht
  have hs := hf.comp_aemeasurable (e.continuousOn_extend_symm.aemeasurable
    (μ := volume) ht)
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hn) hf.aestronglyMeasurable,
    chartMeasure_lintegral m he hf.ennreal_ofReal, chartLIntegral,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun y =>
      mul_nonneg (chartVolumeDensity_nonneg m e y) (hn _)) (hm.mul hs).aestronglyMeasurable]
  simp_rw [ENNReal.ofReal_mul (chartVolumeDensity_nonneg m e _)]

/-- The coordinate density is retained here. In four dimensions its
scaling will exactly cancel the two lower curvature indices squared. -/
theorem change_zoom_chart [T2Space M] (z : Zooms r) (n : ℕ)
    {f : M → ℝ} (hf : Continuous f) (hn : ∀ p ∈ r.domain, 0 ≤ f p) :
    (∫ p in tile r z n, f p ∂(chartMeasure g.toPseudoRiemannianMetric r.chart)) =
    ∫ y in patch, chartVolumeDensity g.toPseudoRiemannianMetric (z.e n) y *
      f ((z.e n).symm y) := by
  let m := g.toPseudoRiemannianMetric
  let e := z.e n
  let K := tile r z n
  let F := K.indicator f
  have hk : MeasurableSet K := (tile_compact r z n).measurableSet
  have hF : ∀ p, 0 ≤ F p := by
    intro p
    by_cases hp : p ∈ K
    · rw [show F p = f p from indicator_of_mem hp _]
      exact hn p (tile_location r z n hp).1
    · exact (indicator_of_notMem hp f).ge
  have hu (p : M) (hp : F p ≠ 0) : p ∈ r.chart.source ∩ e.source := by
    have h : p ∈ K := by_contra fun h => hp (indicator_of_notMem h _)
    have l := tile_location r z n h
    exact ⟨r.in_chart l.1,l.2.2⟩
  rw [← integral_indicator hk, positive_integral m r.chart_ok (hf.measurable.indicator hk) hF,
    chartIntegral_eq_of_support_subset admissibleModel_boundaryless m r.chart_ok (z.atlas n) hu,
    flat_target]
  change (∫ y in e.target, chartVolumeDensity m e y * F (e.symm y)) = _
  have he (y : V) (hy : y ∈ e.target \ patch) :
      chartVolumeDensity m e y * F (e.symm y) = 0 := by
    have hn' : e.symm y ∉ K := by
      rintro ⟨x,hx,h⟩
      have eq := congrArg e h
      rw [e.right_inv (z.covers n hx), e.right_inv hy.1] at eq
      exact hy.2 (eq ▸ hx)
    rw [show F (e.symm y) = 0 from indicator_of_notMem hn' _, mul_zero]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero e.open_target.measurableSet (z.covers n) he]
  refine setIntegral_congr_fun measurable_patch fun y hy => ?_
  rw [show F (e.symm y) = f (e.symm y) from indicator_of_mem (show e.symm y ∈ K from
    ⟨y,hy,rfl⟩) f]

end

/-! ## Disjoint zooms have summable, hence vanishing, spacetime energy -/

section

variable {g : LorentzianMetric I₄ M}
  {D : CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _)}
  (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn V ∞ D.toFun U)
  (ht : D.torsion = 0)
variable (hc : g.toPseudoRiemannianMetric.Compatible D) (hr : ∀ p, ricciTensor D hs ht p = 0)
variable (r : Region g D)
local notation "W" => loweredRiemann g.toPseudoRiemannianMetric D hs ht
local notation "J" => current g D hs ht r.observer
local notation "ρ" => energy g D hs ht r.observer
variable (z : Zooms r)

/-- Density in the *new* chart, with no change of the metric or observer. -/
def zoomDensity (n : ℕ) (y : V) : ℝ :=
  chartVolumeDensity g.toPseudoRiemannianMetric (z.e n) y * ρ ((z.e n).symm y)

theorem zoomDensity_integrable (n : ℕ) :
    IntegrableOn (zoomDensity hs ht r z n) patch volume := by
  have h := (energy_smooth g D hs ht _ r.smooth_T).continuous
  have he := (z.e n).continuousOn_symm.mono (z.covers n)
  exact ((continuous_density r z n).mul (h.comp_continuousOn he)).integrableOn_compact
    compact_patch

variable [T2Space M]

include hc hr in
private theorem summable_tiles [MeasurableSpace M] [BorelSpace M] :
    Summable (fun n => ∫ p in tile r z n, ρ p
      ∂(chartMeasure g.toPseudoRiemannianMetric r.chart)) := by
  let μ := chartMeasure g.toPseudoRiemannianMetric r.chart
  have hu (n : ℕ) : tile r z n ⊆ r.domain := fun _ hp => (tile_location r z n hp).1
  have hφ (n : ℕ) : ∀ p ∈ tile r z n, r.φ p = 1 :=
    fun _ hp => (tile_location r z n hp).2.1
  have hm (n : ℕ) := (tile_compact r z n).measurableSet
  have hi (n : ℕ) : IntegrableOn ρ (tile r z n) μ :=
    (compact_energy_bound hs ht hc hr r (tile_compact r z n) (hu n) (hφ n)).1
  apply summable_of_sum_le (c := (∫ p, cost hs ht r p ∂μ) / (1 - 12*r.c))
  · intro n
    exact setIntegral_nonneg (hm n) (fun _ hp => energy_nonneg hs ht hc hr r (hu n hp))
  intro F
  have hd : (F : Set ℕ).Pairwise (fun i j => Disjoint (tile r z i) (tile r z j)) :=
    fun _ _ _ _ hij => z.separated hij
  rw [← integral_biUnion_finset F (s := tile r z) (fun i _ => hm i) hd (fun i _ => hi i)]
  have hK := F.isCompact_biUnion (f := tile r z) (fun i _ => tile_compact r z i)
  have hsK : (⋃ n ∈ F, tile r z n) ⊆ r.domain :=
    iUnion₂_subset fun n _ => hu n
  refine (compact_energy_bound hs ht hc hr r hK hsK ?_).2
  intro p hp
  obtain ⟨n, _, hp⟩ := mem_iUnion₂.mp hp
  exact hφ n p hp

include hc hr in
theorem zoomDensity_summable :
    Summable (fun n => ∫ y in patch, zoomDensity hs ht r z n y) := by
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  refine (summable_tiles hs ht hc hr r z).congr fun n => ?_
  exact change_zoom_chart r z n (energy_smooth g D hs ht _ r.smooth_T).continuous
    (fun _ hp => energy_nonneg hs ht hc hr r hp)

include hc hr in
theorem zoomDensity_vanishes :
    Tendsto (fun n => ∫ y in patch, zoomDensity hs ht r z n y) atTop (𝓝 0) :=
  (zoomDensity_summable hs ht hc hr r z).tendsto_atTop_zero

end

end TruthMines.Results.VacuumSimilarityRigidity
