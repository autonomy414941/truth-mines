module

public import TruthMines.Core.Geometry.Lorentzian.ChartIndex
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-! # Positive metric Gram matrices in every actual tangent basis -/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Finset Matrix
open scoped ContDiff Manifold BigOperators
namespace TruthMines.Core.Geometry.Lorentzian
namespace ChartMetricGram
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A positive native metric has a positive-definite Gram matrix in every
actual finite tangent basis. -/
theorem gram_posDef (g : PseudoRiemannianMetric I M) (s : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ (TangentSpace I s))
    (positive : ∀ v : TangentSpace I s, v ≠ 0 → 0 < g.form s v v) :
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
end TruthMines.Core.Geometry.Lorentzian
