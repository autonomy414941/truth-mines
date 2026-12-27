module

public import TruthMines.Results.RingSpinMoments.Bracket
import Mathlib.Tactic.Ring

/-! The scalar part disappears in the radial projective equation. -/
@[expose] public noncomputable section
open Filter Matrix
open scoped ContDiff Topology
namespace TruthMines.Results.RingSpinMoments


namespace Kelvin


lemma radial_frame (x : Point) (s : ℝ) :
    ∑ i, x i • frame i (s • x) = -(radiusSq (s • x) • x) := by
  simp only [frame, smul_sub, Finset.sum_sub_distrib, Pi.smul_apply,smul_eq_mul]
  have h₁ : ∑ i, x i • radiusSq (s • x) • basis i = radiusSq (s • x) • x := by
    simp_rw [smul_comm (x _) (radiusSq (s • x))]
    rw [← Finset.smul_sum,decompose]
  have h₂ : ∑ i, x i • (2 * (s * x i)) • s • x = (2*radiusSq (s • x)) • x := by
    simp only [← mul_smul, ← Finset.sum_smul]
    congr 1
    simp only [radiusSq, Finset.mul_sum, Pi.smul_apply,smul_eq_mul]
    refine Finset.sum_congr rfl fun _ _ => ?_
    ring
  rw [h₁,h₂,two_mul,add_smul,sub_add_cancel_left]

lemma radial_nabla (A : Potential) (ψ : Point → Vec) (x : Point) (s : ℝ) :
    ∑ i, (x i : ℂ) • nabla A i ψ (s • x) =
      -(value (s • x) t) • (fderiv ℝ ψ (s • x) x -
        action (along A (vector x)) ψ (s • x)) := by
  unfold nabla action
  simp only [smul_add, Finset.sum_add_distrib]
  have h : ∑ i, (x i : ℂ) • fderiv ℝ ψ (s • x) (frame i (s • x)) =
      -(value (s • x) t • fderiv ℝ ψ (s • x) x) := by
    simp_rw [Complex.coe_smul, ← map_smul]
    rw [← map_sum, radial_frame, map_neg, map_smul, value_t, Complex.coe_smul]
  rw [h, neg_smul, smul_sub, neg_sub, sub_eq_neg_add]
  congr 1
  simp only [along, vector, map_sum, map_smul, Matrix.sum_mulVec, smul_mulVec,
    atPoint_smul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

lemma Equation.radial {A : Potential} {ψ : Point → Vec} {α : Axis → Point → ℂ}
    {x : Point} {s : ℝ} (hp : s • x ≠ 0) (h : Equation A ψ α (s • x)) :
    ∃ a : ℂ, fderiv ℝ ψ (s • x) x =
      action (along A (vector x)) ψ (s • x) + a • ψ (s • x) := by
  let p := s • x
  have e := radial_nabla A ψ x s
  simp_rw [fun i => (h.2.2 i).2, ← mul_smul, ← Finset.sum_smul] at e
  refine ⟨(-(value p t))⁻¹ * ∑ i, (x i : ℂ) * α i p, ?_⟩
  rw [mul_smul]
  have he := congrArg (fun v : Vec => (-(value p t))⁻¹ • v) e
  dsimp only [p] at he ⊢
  rw [inv_smul_smul₀ (neg_ne_zero.mpr (value_t_ne hp))] at he
  rw [he,add_sub_cancel]

end Kelvin

end TruthMines.Results.RingSpinMoments
