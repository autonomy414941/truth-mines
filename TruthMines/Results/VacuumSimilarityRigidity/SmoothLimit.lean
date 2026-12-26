module

public import TruthMines.Results.VacuumSimilarityRigidity.WeakLimit
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # A smooth realization has vanishing Riemann operator, pointwise -/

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
open TruthMines.Core.Analysis
variable {D : CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _)}
  (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn V ∞ D.toFun U)
  (ht : D.torsion = 0)
variable {e : OpenPartialHomeomorph M V} (he : e ∈ IsManifold.maximalAtlas I₄ ∞ M)
  (cov : patch ⊆ e.target)

/-- A distributionally flat C¹ connection has zero pointwise
curvature. Only the test function needs compact support. -/
theorem pointwise_flat {A : Symbols} (flat : Flat A) (reg : ∀ a i b, PatchC1 (A a i b))
    (a b i j : Fin 4) {y : V} (hy : y ∈ Metric.ball (0 : V) 1) :
    classicalCurvature A a b i j y = 0 := by
  let U := Metric.ball (0 : V) 1
  let F := classicalCurvature A a b i j
  have ho : IsOpen U := Metric.isOpen_ball
  have hu : U ⊆ patch := Metric.ball_subset_closedBall
  have hc : ContinuousOn F U := by
    apply ContinuousOn.mono (s := patch) _ hu
    unfold F classicalCurvature
    refine (((reg a j b).diff _).sub ((reg a i b).diff _)).add ?_
    exact continuousOn_finsetSum _ fun k _ =>
      ((reg k j b).cont.mul (reg a i k).cont).sub ((reg k i b).cont.mul (reg a j k).cont)
  have ha : ∀ᵐ x ∂(volume : Measure V), x ∈ U → F x = 0 := by
    apply ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hc.locallyIntegrableOn ho.measurableSet)
    intro ψ dψ comp supp
    have test : IsC1TestOn U ψ := ⟨dψ.of_le (by simp),comp,supp⟩
    rw [← flat a b i j ψ test, weak_curvature_integral _ reg a b i j test]
    have hz (x : V) (hx : x ∉ patch) : ψ x • F x = 0 := by
      rw [image_eq_zero_of_notMem_tsupport (mt (fun h => hu (supp h)) hx), zero_smul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    refine setIntegral_congr_fun measurable_patch fun x hx => ?_
    rw [smul_eq_mul, mul_comm]
  have hh : F =ᵐ[volume.restrict U] fun _ => 0 := (ae_restrict_iff' ho.measurableSet).2 ha
  exact Measure.eqOn_open_of_ae_eq hh ho hc continuousOn_const hy

private theorem clm_zero {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] (b : Module.Basis (Fin 4) ℝ E)
    (L : E →L[ℝ] F) (h : ∀ i, L (b i) = 0) : L = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  conv => lhs; rw [← b.sum_repr v, map_sum]
  simp [h]

include he cov in
theorem smooth_flat (flat : Flat (coefficients D e)) {y : V}
    (hy : y ∈ Metric.ball (0 : V) 1) :
    curvatureTensor D hs ht (e.symm y) = 0 := by
  let p := e.symm y
  have hp : p ∈ e.source := e.map_target (cov (Metric.ball_subset_closedBall hy))
  obtain ⟨B,hB,-⟩ := AtlasChart.tangentBasis_of_chart axes e he hp
  obtain ⟨L,hL⟩ := AtlasConnection.mvfderiv_chart_isInvertible e he hp
  refine clm_zero B _ fun i => clm_zero B _ fun j => clm_zero B _ fun b => ?_
  apply L.injective
  rw [map_zero, hB, hB, hB]
  change L.toContinuousLinearMap _ = _
  rw [hL]
  ext a
  have hΓ (l m k : Fin 4) : PatchC1 (coefficients D e l m k) :=
    fun _ hx => (coefficients_regular hs he l m k (cov hx)).of_le (by simp)
  exact (component_formula hs ht he a b i j (cov (Metric.ball_subset_closedBall hy))).trans
    (pointwise_flat flat hΓ a b i j hy)

end TruthMines.Results.VacuumSimilarityRigidity
