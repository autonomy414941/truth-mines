module
public import TruthMines.Results.WilsonAdjointEdge.Statement
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-! Reflections used in the support-volume inequality. -/

open MeasureTheory
open scoped RealInnerProductSpace InnerProductSpace

namespace TruthMines.Results.WilsonAdjointEdge

@[expose] public section

noncomputable section

structure Mirror where
  n : X
  unit : ‖n‖ = 1
  b : ℝ
  pos : 0 < b

namespace Mirror

variable (p : Mirror)

def side (x : X) : ℝ := p.b - 2 * ⟪p.n, x⟫

def flip (x : X) : X := x + p.side x • p.n

@[simp] theorem side_flip (x : X) : p.side (p.flip x) = -p.side x := by
  simp only [flip, side, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, p.unit]
  ring

@[simp] theorem flip_flip (x : X) : p.flip (p.flip x) = x := by
  rw [flip, side_flip, flip, neg_smul, add_assoc, add_neg_cancel, add_zero]

private theorem linear_part (x : X) :
    p.flip x = (ℝ ∙ p.n)ᗮ.reflection x + p.b • p.n := by
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  simp only [flip, side, p.unit, RCLike.ofReal_one, one_pow, div_one, two_smul]
  module

theorem isometry : Isometry p.flip := by
  rw [isometry_iff_dist_eq]
  intro x y
  rw [linear_part, linear_part, dist_add_right]
  exact (ℝ ∙ p.n)ᗮ.reflection.isometry.dist_eq x y

theorem preserves : MeasurePreserving p.flip := by
  rw [show p.flip = (fun x => x + p.b • p.n) ∘ (ℝ ∙ p.n)ᗮ.reflection from
    funext p.linear_part]
  exact (measurePreserving_add_right volume _).comp (LinearIsometryEquiv.measurePreserving _)

theorem radius_change (x : X) : ‖p.flip x‖^2 - ‖x‖^2 = p.b * p.side x := by
  rw [flip, norm_add_sq_real, real_inner_smul_right, real_inner_comm, norm_smul,
    Real.norm_eq_abs, p.unit, mul_one, sq_abs, side]
  ring

theorem dist_change (x y : X) :
    dist x (p.flip y)^2 - dist x y^2 = p.side x * p.side y := by
  rw [dist_eq_norm, dist_eq_norm, norm_sub_sq_real, norm_sub_sq_real,
    show ⟪x, p.flip y⟫ = ⟪x,y⟫ + p.side y * ⟪p.n,x⟫ by
      rw [flip, inner_add_right, real_inner_smul_right, real_inner_comm x p.n]]
  have h := p.radius_change y
  unfold side at *
  nlinarith

theorem exists_flip {x y : X} (h : ‖x‖ < ‖y‖) : ∃ p : Mirror, p.flip x = y := by
  have hne : y - x ≠ 0 := sub_ne_zero.mpr (by intro he; simp [he] at h)
  let n : X := ‖y - x‖⁻¹ • (y - x)
  have hu : ‖n‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hne
  have hy : y = x + ‖y - x‖ • n := by
    rw [show ‖y - x‖ • n = y - x from smul_inv_smul₀ (norm_ne_zero_iff.mpr hne) _, add_sub_cancel]
  have hp : 0 < ‖y - x‖ + 2 * ⟪n,x⟫ := by
    have ht := norm_add_sq_real x (‖y - x‖ • n)
    rw [← hy, norm_smul, Real.norm_of_nonneg (norm_nonneg _), hu, mul_one,
      real_inner_smul_right, real_inner_comm n x] at ht
    apply pos_of_mul_pos_right _ (norm_nonneg (y - x))
    nlinarith [norm_nonneg x]
  refine ⟨⟨n, hu, ‖y-x‖ + 2 * ⟪n,x⟫, hp⟩, ?_⟩
  simpa [flip, side] using hy.symm

end Mirror
end
end
end TruthMines.Results.WilsonAdjointEdge
