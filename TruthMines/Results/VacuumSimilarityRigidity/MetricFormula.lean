module

public import TruthMines.Results.VacuumSimilarityRigidity.Statement
public import TruthMines.Results.VacuumSimilarityRigidity.WeakLimit
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Instances.Matrix

/-! # Christoffel symbols of scaled metrics and uniform convergence of jets -/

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

/-! ## Reconstruction of the connection from rescaled metric entries -/

section

open AtlasChart
open scoped Matrix
variable (g : LorentzianMetric I₄ M) {e : OpenPartialHomeomorph M V}
  (he : e ∈ IsManifold.maximalAtlas I₄ ∞ M)
local notation "G₀" => g.toPseudoRiemannianMetric

include he in
theorem actual_entry {y : V} (hy : y ∈ e.target) (i j : Fin 4) :
    entry g e i j y = g.form (e.symm y) (chartFrame e i (e.symm y))
      (chartFrame e j (e.symm y)) := by
  have hp := e.map_target hy
  have hy' : y ∈ (e.extend I₄).target := by rwa [flat_target]
  have hb (i : Fin 4) : chartBasis he hp i = chartFrame e i (e.symm y) := by
    apply (chartCoordEquiv he hp).injective
    calc
      _ = axes i := (chartCoordEquiv he hp).apply_symm_apply (axes i)
      _ = _ := (AtlasChart.push_field e he (axes i) hp).symm
  unfold entry
  rw [chartGram_eq_gram G₀ he hy']
  change g.form (e.symm y) (chartBasis he hp i) (chartBasis he hp j) = _
  rw [hb, hb]

include he in
theorem entry_regular (i j : Fin 4) {y : V} (hy : y ∈ e.target) :
    ContDiffAt ℝ ∞ (entry g e i j) y := by
  have h := chartGram_contDiffOn G₀ he i j
  rw [flat_target] at h
  exact h.contDiffAt (e.open_target.mem_nhds hy)

include he in
private theorem rate_entry {y : V} (hy : y ∈ e.target) (i j k : Fin 4) :
    (G₀).metricRate (chartFrame e i) (chartFrame e j) (chartFrame e k) (e.symm y) =
      fderiv ℝ (entry g e j k) y (axes i) := by
  let f := (G₀).pairField (chartFrame e j) (chartFrame e k)
  have eq : (fun z => f (e.symm z)) =ᶠ[𝓝 y] entry g e j k :=
    (e.open_target.eventually_mem hy).mono fun _ h => (actual_entry g he h j k).symm
  have h := AtlasChart.rate e he (e.map_target hy) f (axes i)
  rw [e.right_inv hy, eq.fderiv_eq] at h
  exact h

/-- First-kind Christoffel symbols computed with *constant* metric
normalization. The arguments are the raw first partials. -/
def firstKind (d : Fin 4 → Fin 4 → Fin 4 → ℝ) (i b k : Fin 4) : ℝ :=
  (d i b k + d b i k - d k i b) / 2

def partials (e : OpenPartialHomeomorph M V) (w : ℝ) (y : V)
    (k i j : Fin 4) : ℝ := w * fderiv ℝ (entry g e i j) y (axes k)

variable {D : CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _)}
  (hc : g.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)

include he hc ht in
theorem recovered (i b : Fin 4) (w : ℝ) (hw : 0 < w) {y : V} (hy : y ∈ e.target) :
    (fun a => coefficients D e a i b y) =
      (w • chartGram G₀ e y)⁻¹ *ᵥ firstKind (partials g e w y) i b := by
  let p := e.symm y
  let F := chartFrame e
  let v := D (F b) p (F i p)
  obtain ⟨B,hB,hcoord⟩ := tangentBasis_of_chart axes e he (e.map_target hy)
  have hg : chartGram G₀ e y = ChartMetricGram.gram G₀ p B := by
    ext u v
    change entry g e u v y = g.form p (B u) (B v)
    rw [actual_entry g he hy, hB, hB]
    rfl
  have hu : IsUnit (w • chartGram G₀ e y).det := by
    rw [Matrix.det_smul]
    exact ((isUnit_iff_ne_zero.mpr hw.ne').pow _).mul
      (chartGram_isUnit G₀ he (by rwa [flat_target]))
  have hk : (w • chartGram G₀ e y) *ᵥ B.equivFun v = firstKind (partials g e w y) i b := by
    rw [hg, Matrix.smul_mulVec, ChartMetricGram.gram_mul]
    funext k
    have h := AtlasChart.koszul e he G₀ D hc ht (e.map_target hy) (axes i) (axes b) (axes k)
    change 2 * g.form p v (F k p) =
      (G₀).metricRate (F i) (F b) (F k) (e.symm y) +
      (G₀).metricRate (F b) (F k) (F i) (e.symm y) -
      (G₀).metricRate (F k) (F i) (F b) (e.symm y) at h
    unfold F at h
    rw [rate_entry g he hy, rate_entry g he hy, rate_entry g he hy] at h
    have sym : entry g e k i = entry g e i k := funext fun x =>
      (chartGram_isSymm G₀ e x).apply i k
    rw [sym] at h
    rw [Pi.smul_apply, smul_eq_mul, hB, firstKind]
    unfold partials
    change w * g.form p v (chartFrame e k p) = _
    linarith only [congrArg (w * ·) h]
  rw [← hk, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
  funext a
  rw [hcoord, coefficients, connectionSymbol_basis]
  rfl

end

/-! ## Uniform convergence of metric jets and index raising on a compact ball -/

section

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

end

end TruthMines.Results.VacuumSimilarityRigidity
