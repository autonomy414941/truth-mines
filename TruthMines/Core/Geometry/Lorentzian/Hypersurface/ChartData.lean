module

public import TruthMines.Core.Geometry.Lorentzian.Hypersurface.InitialData
public import TruthMines.Core.Geometry.Lorentzian.SmoothMetricConnection
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-! # Actual initial metric and connection coefficients in a chart

The genuine connection coefficient in any model basis
is the usual Christoffel formula with the inverse Gram matrix, by the
intrinsic Koszul identity and the existing index-raising theorem.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Filter Bundle Finset Matrix
open scoped ContDiff Manifold Topology BigOperators
namespace TruthMines.Core.Geometry.Lorentzian
variable {X S : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [FiniteDimensional ℝ X]
  [TopologicalSpace S] [ChartedSpace X S] [IsManifold 𝓘(ℝ,X) ∞ S]
local notation "Iₛ" => 𝓘(ℝ,X)
local notation "ConnS" => CovariantDerivative Iₛ X (TangentSpace Iₛ : S → Type _)

namespace AtlasChart
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For any smooth manifold chart and genuine model basis, the existing
native connection coefficient is the standard inverse-Gram Christoffel
formula. -/
theorem connectionCoefficient_eq_gram (b : Module.Basis ι ℝ X) (g : PseudoRiemannianMetric Iₛ S)
    (c : OpenPartialHomeomorph S X) (C : ConnS) (hmet : g.Compatible C) (htor : C.torsion = 0)
    (hc : c ∈ IsManifold.maximalAtlas Iₛ ∞ S) (p : S) (hp : p ∈ c.source) (k i j : ι) :
    connectionCoefficient b c C p k i j =
      (1/2:ℝ) * ∑ a, (Matrix.of (fun i j => metricInChart g c (c p) (b i) (b j)))⁻¹ k a *
        (fderiv ℝ (fun y => metricInChart g c y (b j) (b a)) (c p) (b i) +
         fderiv ℝ (fun y => metricInChart g c y (b i) (b a)) (c p) (b j) -
         fderiv ℝ (fun y => metricInChart g c y (b i) (b j)) (c p) (b a)) := by
  let E := fun a : ι => field c (b a)
  obtain ⟨B,hB,hrepr⟩ := tangentBasis_of_chart b c hc hp
  let v := C (E j) p (E i p)
  have rate (i j a : ι) : g.metricRate (E i) (E j) (E a) p =
      fderiv ℝ (fun y => metricInChart g c y (b j) (b a)) (c p) (b i) :=
    AtlasChart.rate c hc hp (fun q => g.form q (E j q) (E a q)) (b i)
  have lower (a : ι) : 2 * g.form p v (B a) =
      fderiv ℝ (fun y => metricInChart g c y (b j) (b a)) (c p) (b i) +
      fderiv ℝ (fun y => metricInChart g c y (b i) (b a)) (c p) (b j) -
      fderiv ℝ (fun y => metricInChart g c y (b i) (b j)) (c p) (b a) := by
    have h := AtlasChart.koszul c hc g C hmet htor hp (b i) (b j) (b a)
    change 2 * g.form p v (E a p) = _ at h
    rw [rate,rate,rate] at h
    have eq : (fun y => metricInChart g c y (b a) (b i)) = fun y => metricInChart g c y (b i) (b a) :=
      funext fun y => g.symmetric _ _ _
    rw [eq] at h
    rw [hB]
    exact h
  have h := congrFun (ChartMetricGram.raise_components g p B v) k
  rw [hrepr] at h
  change (∑ a, (ChartMetricGram.gram g p B)⁻¹ k a * g.form p v (B a)) =
    connectionCoefficient b c C p k i j at h
  have gram : Matrix.of (fun i j => metricInChart g c (c p) (b i) (b j)) = ChartMetricGram.gram g p B := by
    ext i j
    change g.form (c.symm (c p)) (field c (b i) (c.symm (c p)))
      (field c (b j) (c.symm (c p))) = g.form p (B i) (B j)
    rw [c.left_inv hp,hB,hB]
  rw [← h,gram,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [← lower a]
  have scalar (r x : ℝ) : r*x = (1/2:ℝ)*(r*(2*x)) := by ring
  exact scalar ((ChartMetricGram.gram g p B)⁻¹ k a) (g.form p v (B a))

end AtlasChart
end TruthMines.Core.Geometry.Lorentzian
