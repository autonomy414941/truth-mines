module

public import TruthMines.Results.VacuumSimilarityRigidity.ChangeChart
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Disjoint zooms have summable, hence vanishing, spacetime energy -/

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

end TruthMines.Results.VacuumSimilarityRigidity
