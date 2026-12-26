module

public import TruthMines.Results.VacuumSimilarityRigidity.MetricFormula
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Instances.Matrix

/-! # Uniform convergence of metric jets and index raising on a compact ball -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Filter MeasureTheory
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence
namespace TruthMines.Results.VacuumSimilarityRigidity
open scoped Matrix
local notation "Mat" => Matrix (Fin 4) (Fin 4) ℝ

/-- Compactness permits passage through the pointwise inverse by using
joint convergence at each possible accumulation point of the coordinates. -/
theorem uniform_iff_joint {F : ℕ → V → ℝ} {f : V → ℝ} (hf : ContinuousOn f patch) :
    TendstoUniformlyOn F f atTop patch ↔
      ∀ x ∈ patch, Tendsto (fun q : ℕ × V => F q.1 q.2)
        (atTop ×ˢ 𝓝[patch] x) (𝓝 (f x)) := by
  rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact compact_patch,
    tendstoLocallyUniformlyOn_iff_forall_tendsto]
  refine forall₂_congr fun x hx => ?_
  have h : Tendsto (fun q : ℕ × V => f q.2) (atTop ×ˢ 𝓝[patch] x) (𝓝 (f x)) :=
    (hf x hx).tendsto.comp tendsto_snd
  exact ⟨fun k => h.congr_uniformity k,
    fun k => (Uniform.tendsto_nhds_left.mp h).uniformity_trans
      (Uniform.tendsto_nhds_right.mp k)⟩

theorem uniform_sq_limit {F : ℕ → V → ℝ} {f : V → ℝ}
    (hF : ∀ n, ContinuousOn (F n) patch) (hf : ContinuousOn f patch)
    (h : TendstoUniformlyOn F f atTop patch) :
    Tendsto (fun n => ∫ y in patch, (F n y - f y) ^ 2) atTop (𝓝 0) := by
  have hi : Integrable (fun _ => (1 : ℝ)) (volume.restrict patch) :=
    continuousOn_const.integrableOn_compact compact_patch
  have he : (∫ _y in patch, (0 : ℝ)) = 0 := by simp
  rw [← he]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ)) _ _ hi
  · filter_upwards [ae_restrict_mem measurable_patch] with y hy
    simpa only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      ((h.tendsto_at hy).sub (tendsto_const_nhds (x := f y))).pow 2
  · exact Eventually.of_forall fun n =>
      (((hF n).sub hf).pow 2).aestronglyMeasurable measurable_patch
  · filter_upwards [Metric.tendstoUniformlyOn_iff.mp h 1 one_pos] with n hn
    filter_upwards [ae_restrict_mem measurable_patch] with y hy
    have ht := hn y hy
    rw [dist_comm, dist_eq_norm] at ht
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) ht.le

theorem raise_limit {α : Type*} {l : Filter α} {G : α → Mat} {B : Mat}
    {u : α → Fin 4 → ℝ} {v : Fin 4 → ℝ}
    (hu : IsUnit B.det) (hg : ∀ i j, Tendsto (fun x => G x i j) l (𝓝 (B i j)))
    (hv : ∀ i, Tendsto (fun x => u x i) l (𝓝 (v i))) (a : Fin 4) :
    Tendsto (fun x => ((G x)⁻¹ *ᵥ u x) a) l (𝓝 ((B⁻¹ *ᵥ v) a)) := by
  have gm : Tendsto G l (𝓝 B) := tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr (hg i)
  have hi : ContinuousAt (Inv.inv : Mat → Mat) B :=
    continuousAt_matrix_inv B (contDiffAt_ringInverse (n := ∞) ℝ hu.unit).continuousAt
  have inv : Tendsto (fun x => (G x)⁻¹) l (𝓝 B⁻¹) := hi.tendsto.comp gm
  have vec : Tendsto u l (𝓝 v) := tendsto_pi_nhds.mpr hv
  have H : Continuous (fun z : Mat × (Fin 4 → ℝ) => (z.1 *ᵥ z.2) a) :=
    (continuous_apply a).comp (continuous_fst.matrix_mulVec continuous_snd)
  exact (H.tendsto _).comp (inv.prodMk_nhds vec)

theorem firstKind_limit {α : Type*} {l : Filter α}
    {d : α → Fin 4 → Fin 4 → Fin 4 → ℝ} {p : Fin 4 → Fin 4 → Fin 4 → ℝ}
    (h : ∀ k i j, Tendsto (fun x => d x k i j) l (𝓝 (p k i j))) (i b k : Fin 4) :
    Tendsto (fun x => firstKind (d x) i b k) l (𝓝 (firstKind p i b k)) :=
  (((h i b k).add (h b i k)).sub (h k i b)).div_const 2

end TruthMines.Results.VacuumSimilarityRigidity
