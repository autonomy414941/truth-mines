module

public import TruthMines.Results.VacuumSimilarityRigidity.DirectionalEstimate
public import TruthMines.Results.BlackHoleUniqueness.ManifoldBelRobinsonConservation
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-! # Smoothness of raised coordinate covectors -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence
namespace TruthMines.Results.VacuumSimilarityRigidity
local notation "I₄" => 𝓘(ℝ, V)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold I₄ ∞ M]
local notation "Fld" => PseudoRiemannianMetric.TangentField I₄ M
local notation "Conn" => CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _)
open TruthMines.BlackHoleUniqueness.ManifoldNormalFrame
open scoped Matrix.Norms.Operator
local notation "Mat₄" => Matrix (Fin 4) (Fin 4) ℝ

theorem smooth_pair (g : PseudoRiemannianMetric I₄ M) (X Y : Fld)
    {p : M} (hx : ContMDiffAt I₄ (I₄).tangent ∞ (T% X) p)
    (hy : ContMDiffAt I₄ (I₄).tangent ∞ (T% Y) p) :
    ContMDiffAt I₄ 𝓘(ℝ, ℝ) ∞ (g.pairField X Y) p := by
  have hpair : ContMDiffAt I₄ ((I₄).prod 𝓘(ℝ,ℝ)) ∞ (fun q =>
      TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) q (g.form q (X q) (Y q))) p :=
    (g.smooth_form p).clm_bundle_apply₂ hx hy
  exact (Bundle.contMDiffAt_section (F := ℝ) (E := Bundle.Trivial M ℝ)
    (s := g.pairField X Y) p).mp hpair

omit [IsManifold I₄ ∞ M] in
private theorem smooth_entries {n : ℕ∞ω} {p : M} (G : M → Mat₄)
    (h : ∀ i j, ContMDiffAt I₄ 𝓘(ℝ,ℝ) n (fun q => G q i j) p) :
    ContMDiffAt I₄ 𝓘(ℝ,Mat₄) n G p := by
  let u (i j : Fin 4) : ℝ →L[ℝ] Mat₄ :=
    (Matrix.singleLinearMap ℝ i j : ℝ →ₗ[ℝ] Mat₄).toContinuousLinearMap
  let f (i j : Fin 4) (q : M) := u i j (G q i j)
  have part (i j : Fin 4) : ContMDiffAt I₄ 𝓘(ℝ,Mat₄) n (f i j) p :=
    ((u i j).contDiff.contMDiff.contMDiffAt.comp p (h i j))
  have row (i : Fin 4) :
      ContMDiffAt I₄ 𝓘(ℝ,Mat₄) n (fun q => ∑ j, f i j q) p :=
    ContMDiffAt.sum (f := f i) (fun j _ => part i j)
  have e : G = fun q => ∑ i, ∑ j, f i j q :=
    funext fun q => Matrix.matrix_eq_sum_single (G q)
  rw [e]
  exact ContMDiffAt.sum (f := fun i q => ∑ j, f i j q) (fun i _ => row i)

omit [IsManifold I₄ ∞ M] in
theorem smooth_inv_entry {n : ℕ∞ω} {p : M} (G : M → Mat₄) (hu : IsUnit (G p))
    (h : ∀ i j, ContMDiffAt I₄ 𝓘(ℝ,ℝ) n (fun q => G q i j) p) (i j : Fin 4) :
    ContMDiffAt I₄ 𝓘(ℝ,ℝ) n (fun q => (G q)⁻¹ i j) p := by
  have hi : ContDiffAt ℝ n (Ring.inverse : Mat₄ → Mat₄) (G p) :=
    contDiffAt_ringInverse ℝ hu.unit
  have iv : ContMDiffAt I₄ 𝓘(ℝ,Mat₄) n (fun q => (G q)⁻¹) p := by
    simp only [Matrix.nonsing_inv_eq_ringInverse]
    exact hi.contMDiffAt.comp p (smooth_entries G h)
  let proj := (Matrix.entryLinearMap ℝ ℝ i j : Mat₄ →ₗ[ℝ] ℝ).toContinuousLinearMap
  exact proj.contDiff.contMDiff.contMDiffAt.comp p iv

def chartFrame (e : OpenPartialHomeomorph M V) (i : Fin 4) : Fld :=
  AtlasChart.field e (axes i)

theorem chartFrame_smooth {e : OpenPartialHomeomorph M V}
    (he : e ∈ IsManifold.maximalAtlas I₄ ∞ M) (i : Fin 4) {p : M} (hp : p ∈ e.source) :
    ContMDiffAt I₄ (I₄).tangent ∞ (T% (chartFrame e i)) p :=
  AtlasChart.field_smooth e he (axes i) hp

theorem raised_smooth (g : PseudoRiemannianMetric I₄ M) {e : OpenPartialHomeomorph M V}
    (he : e ∈ IsManifold.maximalAtlas I₄ ∞ M) (i : Fin 4) {p : M} (hp : p ∈ e.source) :
    ContMDiffAt I₄ (I₄).tangent ∞ (T% (raisedFields g (chartFrame e) i)) p := by
  let F := chartFrame e
  obtain ⟨b, hb, -⟩ := AtlasChart.tangentBasis_of_chart axes e he hp
  have hu : IsUnit (gramFields g F p) := by
    have equal : gramFields g F p = ChartMetricGram.gram g p b := by
      ext j k
      simp [gramFields, ChartMetricGram.gram, hb, F, chartFrame]
    rw [equal]
    exact ChartMetricGram.gram_unit g p b
  have hf := fun j => chartFrame_smooth he j hp
  have hi := smooth_inv_entry (gramFields g F) hu
    (fun j k => smooth_pair g (F j) (F k) (hf j) (hf k))
  exact ContMDiffAt.sum_section (s := Finset.univ)
    (t := fun j => (fun q => (gramFields g F q)⁻¹ j i) • F j)
    (fun j _ => (hi j i).smul_section (hf j))

end TruthMines.Results.VacuumSimilarityRigidity
