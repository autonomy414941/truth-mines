module

public import TruthMines.Results.FewDistances.ThreeDistance64.ProjectionNormers
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Data.Finset.Max

/-! # Strict support from positive affine weights and the ultrametric inequality -/

@[expose] public section

open scoped BigOperators

namespace TruthMines.FewDistances.ThreeDistance64

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A nonzero functional nonnegative on a full spanning collection with
positive weights is positive on its weighted sum. -/
theorem positive_direction_of_strict_weighted_support {ι : Type*} [Fintype ι]
    (f : StrongDual ℝ E) (u : ι → E) (a : ι → ℝ) {v : E} {t : ℝ}
    (ht : 0 < t) (hdir : t • v = ∑ i, a i • u i)
    (ha : ∀ i, 0 < a i) (hfu : ∀ i, 0 ≤ f (u i))
    (hspan : Submodule.span ℝ (Set.range u) = ⊤)
    (hpos : ∃ z : E, 0 < f z) : 0 < f v := by
  classical
  have hstrict : ∃ i, 0 < f (u i) := by
    by_contra! h
    have hker : Submodule.span ℝ (Set.range u) ≤ LinearMap.ker f.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact LinearMap.mem_ker.mpr (le_antisymm (h i) (hfu i))
    rw [hspan] at hker
    obtain ⟨z, hz⟩ := hpos
    have hzero : f z = 0 := LinearMap.mem_ker.mp (hker (Submodule.mem_top : z ∈ ⊤))
    linarith
  obtain ⟨j, hj⟩ := hstrict
  have hs : 0 < ∑ i, a i * f (u i) := by
    exact Finset.sum_pos' (fun i _ => mul_nonneg (ha i).le (hfu i))
      ⟨j, Finset.mem_univ j, mul_pos (ha j) hj⟩
  have he := congrArg (fun z : E => f z) hdir
  simp only [map_smul, map_sum, smul_eq_mul] at he
  rw [← he] at hs
  by_contra! h
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos ht.le h)) hs

/-- A normer at a farthest mark strictly separates an ultrametric point
from each positive weighted average of distinct other marks. -/
theorem exists_strict_weighted_support_of_ultrametric {ι : Type*}
    (s : Finset ι) (u : ι → E) (a : ι → ℝ) (x : E)
    (hn : s.Nonempty) (ha : ∀ i ∈ s, 0 < a i) (hsum : ∑ i ∈ s, a i = 1)
    (hx : ∀ i ∈ s, x ≠ u i)
    (hu : ∀ i ∈ s, ∀ j ∈ s, ‖u i - u j‖ ≤ max ‖x - u i‖ ‖x - u j‖) :
    ∃ f : StrongDual ℝ E, ‖f‖ ≤ 1 ∧ f (∑ i ∈ s, a i • u i) < f x := by
  classical
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image s (fun i => ‖x - u i‖) hn
  obtain ⟨f, hf, hn'⟩ := exists_dual_vector'' ℝ (x - u j)
  have hn'' : f (x - u j) = ‖x - u j‖ := by simpa using hn'
  have hle (i : ι) (hi : i ∈ s) : f (u i) ≤ f x := by
    have hc := (dual_eval_le f hf (u i - u j)).trans ((hu i hi j hj).trans
      (max_le (hmax i hi) le_rfl))
    rw [← hn'', map_sub, map_sub] at hc
    linarith
  have hlt : f (u j) < f x := by
    have hnz : 0 < ‖x - u j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hx j hj))
    rw [← hn'', map_sub] at hnz
    linarith
  refine ⟨f, hf, ?_⟩
  calc
    f (∑ i ∈ s, a i • u i) = ∑ i ∈ s, a i * f (u i) := by simp [map_sum, smul_eq_mul]
    _ < ∑ i ∈ s, a i * f x := Finset.sum_lt_sum
      (fun i hi => mul_le_mul_of_nonneg_left (hle i hi) (ha i hi).le)
      ⟨j, hj, mul_lt_mul_of_pos_left hlt (ha j hj)⟩
    _ = f x := by rw [← Finset.sum_mul, hsum, one_mul]

end TruthMines.FewDistances.ThreeDistance64
