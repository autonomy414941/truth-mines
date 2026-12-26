module

public import TruthMines.Results.ProjectiveChordalCompression.Statement
import Mathlib.Tactic

/-! Frobenius products of projectors and their exact chordal distances. -/

@[expose] public section

namespace TruthMines.Results.ProjectiveChordalCompression

open scoped RealInnerProductSpace

abbrev UnitVector (k : ℕ) := Metric.sphere (0 : Coord k) 1

theorem unitVector_norm {k : ℕ} (u : UnitVector k) : ‖(u : Coord k)‖ = 1 := by
  simpa only [Metric.mem_sphere, dist_zero_right] using u.property

theorem projector_inner {k : ℕ} (u v : UnitVector k) :
    ⟪projector u, projector v⟫_ℝ = ⟪(u : Coord k), (v : Coord k)⟫_ℝ ^ 2 := by
  classical
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, projector, PiLp.toLp_apply,
    Fintype.sum_prod_type, pow_two, Fintype.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem projector_norm_sq {k : ℕ} (u : UnitVector k) : ‖projector u‖ ^ 2 = 1 := by
  rw [← real_inner_self_eq_norm_sq, projector_inner, real_inner_self_eq_norm_sq, unitVector_norm]
  norm_num

theorem projector_dist_sq {k : ℕ} (u v : UnitVector k) :
    dist (projector u) (projector v) ^ 2 =
      2 * (1 - ⟪(u : Coord k), (v : Coord k)⟫_ℝ ^ 2) := by
  rw [dist_eq_norm, norm_sub_sq_real, projector_norm_sq, projector_norm_sq, projector_inner]
  ring

theorem projector_dist_sq_of_orthogonal {k : ℕ} (u v : UnitVector k)
    (h : ⟪(u : Coord k), (v : Coord k)⟫_ℝ = 0) :
    dist (projector u) (projector v) ^ 2 = 2 := by
  simp [projector_dist_sq, h]

end TruthMines.Results.ProjectiveChordalCompression
