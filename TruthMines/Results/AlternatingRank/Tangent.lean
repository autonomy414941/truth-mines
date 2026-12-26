module

public import TruthMines.Core.NumberTheory.Transcendence.Shared.Rank
public import Mathlib.Algebra.Polynomial.Roots

/-!
A one-parameter substitute for a simultaneous Schur complement. If A has
maximum rank on A+tB, the image of its kernel under B lies in its range.
Indeed, adjoining that column makes no difference at nonzero t.
-/

@[expose] public section

open Matrix Polynomial

namespace TruthMines.AlternatingRank

variable {K m n : Type*} [Field K] [Infinite K] [Fintype m] [Fintype n]

theorem rank_step (A B : Matrix m n K) :
    ∃ t : K, t ≠ 0 ∧ A.rank ≤ (A + t • B).rank := by
  classical
  obtain ⟨f, g, h⟩ := (A.le_rank_iff_minor _).mp le_rfl
  let L : Matrix (Fin A.rank) (Fin A.rank) K[X] :=
    Matrix.of fun i j => C (A (f i) (g j)) + X * C (B (f i) (g j))
  have evalL (t : K) :
      Polynomial.eval t L.det = ((A + t • B).submatrix f g).det := by
    change evalRingHom t L.det = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    change Polynomial.eval t (C _ + X * C _) = _
    simp
    rw [mul_comm]
  have hn : L.det ≠ 0 := by
    intro hz
    have := evalL 0
    rw [hz, Polynomial.eval_zero, zero_smul, add_zero] at this
    exact h this.symm
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset (insert 0 L.det.roots.toFinset)
  rw [Finset.mem_insert, not_or, Multiset.mem_toFinset, Polynomial.mem_roots hn] at ht
  refine ⟨t, ht.1, ((A + t • B).le_rank_iff_minor _).mpr ⟨f,g,?_⟩⟩
  rw [← evalL]
  exact ht.2

omit [Infinite K] [Fintype m] in
private theorem column_range (A : Matrix m n K) (v : m → K) :
    v ∈ A.mulVecLin.range ↔ ((replicateCol Unit v).fromCols A).rank ≤ A.rank := by
  rw [← range_le_iff_rank, range_mulVecLin (replicateCol Unit v), Submodule.span_le]
  exact ⟨fun h _ ⟨_, he⟩ => he ▸ h, fun h => h ⟨(), rfl⟩⟩

theorem rank_tangent (A B : Matrix m n K) (hr : ∀ t : K, (A + t • B).rank ≤ A.rank)
    (u : n → K) (hu : A *ᵥ u = 0) : B *ᵥ u ∈ A.mulVecLin.range := by
  rw [column_range]
  let c := replicateCol Unit (B *ᵥ u)
  obtain ⟨t, ht, h⟩ := rank_step (c.fromCols A) ((0 : Matrix m Unit K).fromCols B)
  have he : c.fromCols A + t • (0 : Matrix m Unit K).fromCols B =
      c.fromCols (A + t • B) := by
    ext i j
    cases j <;> simp
  rw [he] at h
  refine h.trans (le_trans ((column_range (A + t • B) _).mp ?_) (hr t))
  refine ⟨t⁻¹ • u, ?_⟩
  rw [map_smul, mulVecLin_apply, Matrix.add_mulVec, Matrix.smul_mulVec,
    hu, zero_add, inv_smul_smul₀ ht]

end TruthMines.AlternatingRank
