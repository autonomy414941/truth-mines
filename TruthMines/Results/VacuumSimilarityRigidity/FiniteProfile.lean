module

public import TruthMines.Results.VacuumSimilarityRigidity.UniformJets
import Mathlib.Tactic.Ring

/-! # From the weak connection equation to the usual curvature of a C² chart -/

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
open scoped Matrix

def modelJet (G : MetricArray) (y : V) (k i j : Fin 4) : ℝ :=
  fderiv ℝ (fun x => G x i j) y (axes k)

def modelSymbols (G : MetricArray) : Symbols := fun a i b y =>
  Coordinate.christoffel (Coordinate.partialAlong axes) G y a i b

theorem modelSymbols_formula (G : MetricArray) (y : V) (a i b : Fin 4) :
    modelSymbols G a i b y = ((G y)⁻¹ *ᵥ firstKind (modelJet G y) i b) a := by
  simp only [modelSymbols, Coordinate.christoffel, Coordinate.partialAlong, Matrix.mulVec,
    dotProduct, firstKind, modelJet, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem Profile.entry_regular {G : MetricArray} (hG : Profile G) (i j : Fin 4) :
    PatchC1 (fun y => G y i j) :=
  fun y hy => (hG.2 i j y hy).of_le (by simp)

theorem Profile.inverse_regular {G : MetricArray} (hG : Profile G) (i j : Fin 4) :
    PatchC1 (fun y => (G y)⁻¹ i j) := by
  intro y hy
  have hu := (Matrix.isUnit_iff_isUnit_det _).mpr (hG.1 y hy).2
  have hg (a b : Fin 4) := (hG.entry_regular a b y hy).contMDiffAt
  exact (smooth_inv_entry G hu hg i j).contDiffAt

theorem Profile.symbols_regular {G : MetricArray} (hG : Profile G) (a i b : Fin 4) :
    PatchC1 (modelSymbols G a i b) := by
  intro y hy
  have h (k l m : Fin 4) : ContDiffAt ℝ 1
      (Coordinate.partialAlong axes k (fun z => G z l m)) y :=
    ((hG.2 l m y hy).fderiv_right (m := 1) le_rfl).clm_apply contDiffAt_const
  unfold modelSymbols Coordinate.christoffel
  apply ContDiffAt.mul contDiffAt_const
  exact ContDiffAt.sum fun k _ =>
    (hG.inverse_regular a k y hy).mul (((h i b k).add (h b i k)).sub (h k i b))

theorem classical_flat_profile {G : MetricArray} (hG : Profile G)
    (hf : Flat (modelSymbols G)) (y : V) (hy : y ∈ Metric.ball (0 : V) 1)
    (a b i j : Fin 4) : profileRiemann G y a b i j = 0 := by
  rw [← pointwise_flat hf hG.symbols_regular a b i j hy]
  unfold profileRiemann Coordinate.riemann classicalCurvature modelSymbols
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm, mul_comm (Coordinate.christoffel _ _ _ a j k)]

theorem chart_profile (g : LorentzianMetric I₄ M) {e : OpenPartialHomeomorph M V}
    (he : e ∈ IsManifold.maximalAtlas I₄ ∞ M) (cov : patch ⊆ e.target) :
    Profile (chartGram g.toPseudoRiemannianMetric e) := by
  refine ⟨fun y hy => ⟨chartGram_isSymm _ _ _, chartGram_isUnit _ he ?_⟩, ?_⟩
  · rw [flat_target]
    exact cov hy
  · exact fun i j _ hy => (entry_regular g he i j (cov hy)).of_le (by simp)

/-- The coordinate formula agrees with the connection used by the
intrinsic curvature theorem, throughout the chart. -/
theorem chart_symbols (g : LorentzianMetric I₄ M) {e : OpenPartialHomeomorph M V}
    (he : e ∈ IsManifold.maximalAtlas I₄ ∞ M)
    {D : Conn} (hc : g.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
    (a i b : Fin 4) {y : V} (hy : y ∈ e.target) :
    modelSymbols (chartGram g.toPseudoRiemannianMetric e) a i b y =
      coefficients D e a i b y := by
  have h := congrFun (recovered g he hc ht i b 1 one_pos hy) a
  rw [one_smul] at h
  rw [modelSymbols_formula]
  have hp : partials g e 1 y = modelJet (chartGram g.toPseudoRiemannianMetric e) y := by
    funext k i j
    simp only [partials, one_mul]
    rfl
  rw [hp] at h
  exact h.symm

end TruthMines.Results.VacuumSimilarityRigidity
