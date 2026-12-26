module

public import TruthMines.Results.VacuumSimilarityRigidity.Statement
public import TruthMines.Results.VacuumSimilarityRigidity.SmoothLimit
import Mathlib.Tactic.Linarith

/-! # Reconstruction of the connection from rescaled metric entries -/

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

end TruthMines.Results.VacuumSimilarityRigidity
