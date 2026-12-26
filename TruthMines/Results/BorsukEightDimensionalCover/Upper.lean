module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# The eight simplex sectors

Identify Euclidean seven-space with the sum-zero hyperplane in eight coordinates.
A simplex sector consists of the vectors whose greatest coordinate has a given index.
-/

public section

namespace TruthMines.Results.BorsukEightDimensionalCover

open scoped InnerProductSpace
open Submodule

noncomputable section

private abbrev E8 := EuclideanSpace ℝ (Fin 8)
private def ones : E8 := WithLp.toLp 2 fun _ => (1 : ℝ)
private abbrev H := (ℝ ∙ ones)ᗮ

private lemma inner_ones (x : E8) : inner ℝ ones x = ∑ j, x j := by
  simp [PiLp.inner_apply, ones]

private lemma sum_zero (x : H) : ∑ j, (x : E8) j = 0 := by
  rw [← inner_ones]
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp x.property

/-- The projection of the coordinate vector onto the sum-zero hyperplane. -/
private def axis (i : Fin 8) : E8 := EuclideanSpace.single i 1 - (1 / 8 : ℝ) • ones

private lemma axis_inner (i : Fin 8) (x : H) : inner ℝ (axis i) (x : E8) = (x : E8) i := by
  simp [axis, inner_sub_left, real_inner_smul_left, EuclideanSpace.inner_single_left,
    inner_ones, sum_zero]

private lemma axis_norm_sq (i : Fin 8) : ‖axis i‖ ^ 2 = 7 / 8 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [axis, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right, inner_ones]
  norm_num [ones, PiLp.single_apply]

private theorem sector_angle (x y : H) (i : Fin 8)
    (hx : ∀ j, (x : E8) j ≤ (x : E8) i) (hy : ∀ j, (y : E8) j ≤ (y : E8) i) :
    -(7 / 9 : ℝ) * ‖x‖ * ‖y‖ ≤ inner ℝ x y := by
  have hprod := Finset.sum_nonneg (s := Finset.univ) (fun j _ =>
    mul_nonneg (sub_nonneg.mpr (hx j)) (sub_nonneg.mpr (hy j)))
  have hcone : 0 ≤ 8 * (x : E8) i * (y : E8) i + inner ℝ (x : E8) (y : E8) := by
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      sum_zero, mul_zero, zero_mul, sub_zero, zero_sub, sub_neg_eq_add] at hprod
    simpa [PiLp.inner_apply, Real.inner_apply, mul_comm, mul_left_comm, mul_assoc] using hprod
  have hCS := real_inner_le_norm (x : E8) ((ℝ ∙ axis i).reflection (y : E8))
  rw [LinearIsometryEquiv.norm_map, Submodule.reflection_singleton_apply, inner_sub_right,
    two_nsmul, inner_add_right, real_inner_smul_right, ← real_inner_comm (x : E8) (axis i)] at hCS
  simp only [axis_inner, RCLike.ofReal_real_eq_id, id_eq, axis_norm_sq] at hCS
  change -(7 / 9 : ℝ) * ‖(x : E8)‖ * ‖(y : E8)‖ ≤ inner ℝ (x : E8) (y : E8)
  linarith only [hcone, hCS]

/-- Eight colors suffice for inner products bounded below by minus seven ninths of the
product of the lengths. Ties are resolved by choosing a maximizing coordinate. -/
theorem upperSectorColoring :
    ∃ color : EuclideanSpace ℝ (Fin 7) → Fin 8, ∀ x y, color x = color y →
      -(7 / 9 : ℝ) * ‖x‖ * ‖y‖ ≤ inner ℝ x y := by
  classical
  have hne : ones ≠ 0 := by
    intro h
    have := congrArg (fun v : E8 => v 0) h
    norm_num [ones] at this
  let : Fact (Module.finrank ℝ E8 = 7 + 1) := ⟨by simp [E8]⟩
  let e := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 7 hne).repr.symm
  have hmax (x : H) : ∃ i, ∀ j, (x : E8) j ≤ (x : E8) i := by
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j => (x : E8) j)
      Finset.univ_nonempty
    exact ⟨i, fun j => hi j (Finset.mem_univ _)⟩
  choose color hcolor using hmax
  refine ⟨fun x => color (e x), fun x y hxy => ?_⟩
  change color (e x) = color (e y) at hxy
  have h := sector_angle (e x) (e y) (color (e x)) (hcolor (e x)) (by rw [hxy]; exact hcolor (e y))
  simpa using h

end

end TruthMines.Results.BorsukEightDimensionalCover
