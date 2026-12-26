module

public import DirectSCC.Flow.LocalDensity
public import DirectSCC.Flow.ChartArea
public import DirectSCC.Flow.Rays

/-! # Volume of arbitrary measurable images of the maximal exponential -/

@[expose] public noncomputable section
open Set Filter Function Bundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.StrongCosmicCensorship.Direct.Flow

open MeasureTheory ManifoldDivergence
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
local notation "X" => EuclideanSpace ℝ (Fin 4)
local notation "I₀" => 𝓘(ℝ,X)
namespace Geometry
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace X M] [IsManifold I₀ ∞ M]
  [MeasurableSpace M] [BorelSpace M] (g : Geometry X M)
variable {c d : OpenPartialHomeomorph M X} {s : Set M} {ν : Measure M}


variable {p : M} {A : Set X}

/-- Pullback mass of the maximal exponential, with multiplicity. -/
def mass (p : M) (A : Set X) : ℝ≥0∞ :=
  ∫⁻ v in A, ENNReal.ofReal (g.density basis4 p v)

lemma local_area (hν : g.IsVolume ν) (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M)
    (hu : A ⊆ g.domain p) (hi : g.exp p '' A ⊆ c.source)
    (hm : MeasurableSet A) (hm' : MeasurableSet (g.exp p '' A)) :
    ν (g.exp p '' A) ≤ g.mass p A ∧
    (InjOn (g.exp p) A → ν (g.exp p '' A) = g.mass p A) := by
  let w := fun y => ENNReal.ofReal (chartVolumeDensity g.G.toPseudoRiemannianMetric c y)
  let F := g.coords c p
  let D := fderiv ℝ F
  have hd (v : X) (hv : v ∈ A) : HasFDerivWithinAt F (D v) A v :=
    ((g.coord_smooth hc (hu hv) (hi (mem_image_of_mem _ hv))).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt
  have h1 : ν (g.exp p '' A) = ∫⁻ y in F '' A, w y := by
    rw [g.chart_area hν hc hi hm',image_image]
  have h2 : g.mass p A = ∫⁻ v in A, ENNReal.ofReal |(D v).det| * w (F v) := by
    apply setLIntegral_congr_fun hm
    intro v hv
    dsimp only
    rw [g.density_coord hc (hu hv) (hi (mem_image_of_mem _ hv)),ENNReal.ofReal_mul (abs_nonneg _)]
  rw [h1,h2]
  refine ⟨weighted_image_le volume hm hd w,fun hj => ?_⟩
  exact lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hm hd
    (c.injOn.comp hj (fun _ hv => hi (mem_image_of_mem _ hv))) w

lemma area [SecondCountableTopology M] (hν : g.IsVolume ν)
    (hu : A ⊆ g.domain p) (hm : MeasurableSet A) (hm' : MeasurableSet (g.exp p '' A)) :
    ν (g.exp p '' A) ≤ g.mass p A ∧
    (InjOn (g.exp p) A → ν (g.exp p '' A) = g.mass p A) := by
  obtain ⟨c,T,hc,hi,ht,hd,htU⟩ := split_charts p
  let F := g.exp p
  let S := fun i => A ∩ F ⁻¹' T i
  have hs (i : ℕ) : MeasurableSet (S i) :=
    measurable_pull hm ((g.exp_cont p).mono hu) (ht i)
  have he (i : ℕ) : F '' S i = F '' A ∩ T i := image_inter_preimage _ _ _
  have hmF (i : ℕ) : MeasurableSet (F '' S i) := by rw [he]; exact hm'.inter (ht i)
  have hsd : Pairwise fun i j => Disjoint (S i) (S j) :=
    fun _ _ hij => ((hd hij).preimage F).mono inter_subset_right inter_subset_right
  have hfd : Pairwise fun i j => Disjoint (F '' S i) (F '' S j) := by
    intro i j hij
    rw [he,he]
    exact (hd hij).mono inter_subset_right inter_subset_right
  have hU : ⋃ i, S i = A := by
    unfold S
    rw [←inter_iUnion,←preimage_iUnion,htU,preimage_univ,inter_univ]
  have h1 : ν (F '' A) = ∑' i, ν (F '' S i) := by
    rw [←measure_iUnion hfd hmF,←image_iUnion,hU]
  have h2 : g.mass p A = ∑' i, g.mass p (S i) := by
    unfold mass
    rw [←lintegral_iUnion hs hsd,hU]
  have ht' (i : ℕ) : F '' S i ⊆ (c i).source := by
    rw [he]
    exact inter_subset_right.trans (hi i)
  have h (i : ℕ) := g.local_area hν (hc i) (inter_subset_left.trans hu)
    (ht' i) (hs i) (hmF i)
  change ν (F '' A) ≤ _ ∧ (_ → ν (F '' A) = _)
  rw [h1,h2]
  exact ⟨ENNReal.tsum_le_tsum (fun i => (h i).1),fun hj =>
    tsum_congr (fun i => (h i).2 (hj.mono inter_subset_left))⟩

end Geometry

end TruthMines.Results.StrongCosmicCensorship.Direct.Flow
