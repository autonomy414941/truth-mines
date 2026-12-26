module

public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Counting independent rows over two fields

Projecting onto a column basis preserves independence over the smaller
field. Each retained coordinate then costs only the dimension of the
coefficient space, even for an infinite extension.
-/

public section
noncomputable section

namespace TruthMines.Cobham

open Module
open scoped Classical

variable {K L I J : Type} [Field K] [Field L] [Algebra K L] [Fintype I] [Fintype J]

theorem relative_rank (U : Submodule K L) [Module.Finite K U] (M : Matrix I J L)
    (hU : ∀ i j, M i j ∈ U) (hi : LinearIndependent K M.row) :
    Fintype.card I ≤ finrank K U * finrank L (Submodule.span L (Set.range M.row)) := by
  obtain ⟨b,hb,hb',hib⟩ := exists_linearIndependent L (Set.range M.col)
  let : Fintype b := ((Set.finite_range M.col).subset hb).fintype
  choose j hj using fun a : b => hb a.property
  let y (i : I) (a : b) : U := ⟨M i (j a),hU ..⟩
  have hy : LinearIndependent K y := by
    refine Fintype.linearIndependent_iff.mpr fun c he =>
      Fintype.linearIndependent_iff.mp hi c ?_
    let f : (I → L) →ₗ[L] L :=
      ∑ i, (algebraMap K L (c i)) • (LinearMap.proj i : (I → L) →ₗ[L] L)
    have hf (k : J) : f (M.col k) = ∑ i, c i • M i k := by
      simp only [f, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
        Matrix.col_apply, Algebra.smul_def, Algebra.algebraMap_self_apply]
    have hker : Submodule.span L (Set.range M.col) ≤ LinearMap.ker f := by
      rw [← hb']
      refine Submodule.span_le.mpr fun x hx => LinearMap.mem_ker.mpr ?_
      let a : b := ⟨x,hx⟩
      change f a.val = 0
      rw [← hj a, hf]
      have h := congrFun he a
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at h
      simpa only [map_sum, map_smul, map_zero, Submodule.subtype_apply, y] using
        congrArg U.subtype h
    funext k
    have h := LinearMap.mem_ker.mp (hker (Submodule.subset_span (Set.mem_range_self k)))
    simpa only [hf, Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, Pi.zero_apply] using h
  have h := hy.fintype_card_le_finrank
  rw [← M.rank_eq_finrank_span_row, M.rank_eq_finrank_span_cols, ← hb',
    ← Subtype.range_coe (s := b), finrank_span_eq_card hib]
  simpa [finrank_pi_fintype, Nat.mul_comm] using h

end TruthMines.Cobham
