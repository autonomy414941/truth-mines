module

public import TruthMines.Core.Geometry.Lorentzian.Hypersurface.InitialData
public import TruthMines.Core.Geometry.Lorentzian.SmoothMetricConnection
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-! # Actual initial metric and connection coefficients in a chart

The chart Gram matrix of the native metric is positive definite in the
Riemannian case. The genuine connection coefficient in any model basis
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

namespace ChartMetricGram

omit [CompleteSpace X] [FiniteDimensional ℝ X] in
/-- A positive native metric has a positive-definite Gram matrix in every
actual finite tangent basis. -/
theorem gram_posDef (g : PseudoRiemannianMetric Iₛ S) (s : S)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ (TangentSpace Iₛ s))
    (positive : ∀ v : TangentSpace Iₛ s, v ≠ 0 → 0 < g.form s v v) :
    Matrix.PosDef (gram g s b) := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j; exact g.symmetric _ _ _
  intro x hx
  let v := b.equivFun.symm x
  have vn : v ≠ 0 := by
    intro h
    apply hx
    have q := b.equivFun.apply_symm_apply x
    change b.equivFun v = x at q
    rw [h,map_zero] at q
    exact q.symm
  have rep (i : ι) : b.repr v i = x i := by
    rw [← Module.Basis.equivFun_apply]
    exact congrFun (b.equivFun.apply_symm_apply x) i
  have exp : ∑ i, x i • b i = v := by
    simp_rw [← rep]
    exact b.sum_repr v
  have eq : g.form s v v = star x ⬝ᵥ (gram g s b *ᵥ x) := by
    rw [← exp]
    simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,Matrix.mulVec,dotProduct,
      Pi.star_apply,star_trivial,gram,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  exact eq ▸ positive v vn

end ChartMetricGram

namespace AtlasChart
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The chart Gram matrix in a genuine model basis. -/
def chartGram (b : Module.Basis ι ℝ X)
    (g : PseudoRiemannianMetric Iₛ S) (c : OpenPartialHomeomorph S X) (y : X) : Matrix ι ι ℝ :=
  fun i j => metricInChart g c y (b i) (b j)

omit [CompleteSpace X] [FiniteDimensional ℝ X] [Fintype ι] [DecidableEq ι] in
/-- This matrix is literally the native Gram matrix in the pulled-back
tangent basis. -/
theorem chartGram_eq_gram (b : Module.Basis ι ℝ X) (g : PseudoRiemannianMetric Iₛ S)
    (c : OpenPartialHomeomorph S X) (p : S) (hp : p ∈ c.source)
    (B : Module.Basis ι ℝ (TangentSpace Iₛ p))
    (hb : ∀ i, B i = field c (b i) p) : chartGram b g c (c p) = ChartMetricGram.gram g p B := by
  ext i j
  change g.form (c.symm (c p)) (field c (b i) (c.symm (c p)))
    (field c (b j) (c.symm (c p))) = g.form p (B i) (B j)
  rw [c.left_inv hp,hb,hb]

omit [Fintype ι] [DecidableEq ι] in
theorem chartGram_smooth (b : Module.Basis ι ℝ X) (g : PseudoRiemannianMetric Iₛ S)
    (c : OpenPartialHomeomorph S X) (hc : c ∈ IsManifold.maximalAtlas Iₛ ∞ S) (i j : ι) :
    ContDiffOn ℝ ∞ (fun y => chartGram b g c y i j) c.target :=
  ((metricInChart_smooth g c hc).clm_apply contDiffOn_const).clm_apply contDiffOn_const

/-- For any smooth manifold chart and genuine model basis, the existing
native connection coefficient is the standard inverse-Gram Christoffel
formula. -/
theorem connectionCoefficient_eq_gram (b : Module.Basis ι ℝ X) (g : PseudoRiemannianMetric Iₛ S)
    (c : OpenPartialHomeomorph S X) (C : ConnS) (hmet : g.Compatible C) (htor : C.torsion = 0)
    (hc : c ∈ IsManifold.maximalAtlas Iₛ ∞ S) (p : S) (hp : p ∈ c.source) (k i j : ι) :
    connectionCoefficient b c C p k i j =
      (1/2:ℝ) * ∑ a, (chartGram b g c (c p))⁻¹ k a *
        (fderiv ℝ (fun y => chartGram b g c y j a) (c p) (b i) +
         fderiv ℝ (fun y => chartGram b g c y i a) (c p) (b j) -
         fderiv ℝ (fun y => chartGram b g c y i j) (c p) (b a)) := by
  let E := fun a : ι => field c (b a)
  obtain ⟨B,hB,hrepr⟩ := tangentBasis_of_chart b c hc hp
  let v := C (E j) p (E i p)
  have rate (i j a : ι) : g.metricRate (E i) (E j) (E a) p =
      fderiv ℝ (fun y => chartGram b g c y j a) (c p) (b i) :=
    AtlasChart.rate c hc hp (fun q => g.form q (E j q) (E a q)) (b i)
  have lower (a : ι) : 2 * g.form p v (B a) =
      fderiv ℝ (fun y => chartGram b g c y j a) (c p) (b i) +
      fderiv ℝ (fun y => chartGram b g c y i a) (c p) (b j) -
      fderiv ℝ (fun y => chartGram b g c y i j) (c p) (b a) := by
    have h := AtlasChart.koszul c hc g C hmet htor hp (b i) (b j) (b a)
    change 2 * g.form p v (E a p) = _ at h
    rw [rate,rate,rate] at h
    have eq : (fun y => chartGram b g c y a i) = fun y => chartGram b g c y i a :=
      funext fun y => g.symmetric _ _ _
    rw [eq] at h
    rw [hB]
    exact h
  have h := congrFun (ChartMetricGram.raise_components g p B v) k
  rw [hrepr] at h
  change (∑ a, (ChartMetricGram.gram g p B)⁻¹ k a * g.form p v (B a)) =
    connectionCoefficient b c C p k i j at h
  rw [← h,← chartGram_eq_gram b g c p hp B hB,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [← lower a]
  ring

end AtlasChart
end TruthMines.Core.Geometry.Lorentzian
