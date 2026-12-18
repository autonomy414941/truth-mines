import TruthMines.AlternatingRank.Gram
import TruthMines.Core.NumberTheory.Transcendence.Shared.Rank
import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Localization.FractionRing

/-!
A finite grid suffices for both pivoting and tangent tests. We only
need to retain the rank at one given scalar and avoid one bad scalar.
-/

open Matrix Polynomial TruthMines.AlternatingRank

namespace TruthMines.ParityPolicy

noncomputable section

abbrev Poly := Polynomial Bit
abbrev Frac := FractionRing Poly

def up : Poly →+* Frac := algebraMap Poly Frac

theorem up_injective : Function.Injective up := IsFractionRing.injective _ _

def grid (n : ℕ) : Finset Poly := by
  classical
  exact (Finset.range (n+2)).image (fun i => X^i)

theorem grid_card (n : ℕ) : (grid n).card = n+2 := by
  classical
  have hi : Function.Injective (fun i : ℕ => (X : Poly)^i) := by
    intro i j h
    simpa using congrArg natDegree h
  rw [grid, Finset.card_image_of_injective _ hi, Finset.card_range]

theorem grid_height {n : ℕ} {u : Poly} (h : u ∈ grid n) : u.natDegree ≤ n+1 := by
  classical
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
  rw [natDegree_X_pow]
  exact Nat.le_of_lt_succ (Finset.mem_range.mp hi)

variable {m n : Type} [Fintype m] [Fintype n]

/-- At most one extra scalar may be prohibited, even on a rectangular pencil. -/
theorem grid_pivot (A B : Matrix m n Frac) (x bad : Frac) :
    ∃ t ∈ grid (Fintype.card m), up t ≠ bad ∧
      (A + x • B).rank ≤ (A + up t • B).rank := by
  classical
  let r := (A + x • B).rank
  obtain ⟨f,g,h⟩ := ((A + x • B).le_rank_iff_minor r).mp le_rfl
  let L : Polynomial Frac := ((X : Polynomial Frac) • (B.submatrix f g).map C +
    (A.submatrix f g).map C).det
  have hd : L.natDegree ≤ Fintype.card m :=
    (natDegree_det_X_add_C_le _ _).trans
      ((Fintype.card_fin r).le.trans (Matrix.rank_le_card_height _))
  have he (z : Frac) : Polynomial.eval z L = ((A + z • B).submatrix f g).det := by
    change evalRingHom z _ = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    change Polynomial.eval z (X * C _ + C _) = _
    simp [add_comm]
    rw [mul_comm]
  have hn : L ≠ 0 := by
    intro hz
    exact h (by rw [← he, hz, Polynomial.eval_zero])
  have hc : (insert bad L.roots.toFinset).card <
      ((grid (Fintype.card m)).image up).card := by
    rw [Finset.card_image_of_injective _ up_injective, grid_card]
    have h₁ := Finset.card_insert_le bad L.roots.toFinset
    have h₂ := L.roots.toFinset_card_le
    have h₃ := Polynomial.card_roots' L
    omega
  obtain ⟨_,ht,hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  obtain ⟨t,htg,rfl⟩ := Finset.mem_image.mp ht
  rw [Finset.mem_insert, not_or, Multiset.mem_toFinset, Polynomial.mem_roots hn] at hnot
  exact ⟨t,htg,hnot.1, ((A + up t • B).le_rank_iff_minor _).mpr
    ⟨f,g, by rw [← he]; exact hnot.2⟩⟩

omit [Fintype m] in
private theorem column_range (A : Matrix m n Frac) (v : m → Frac) :
    v ∈ A.mulVecLin.range ↔ ((replicateCol Unit v).fromCols A).rank ≤ A.rank := by
  rw [← range_le_iff_rank, range_mulVecLin (replicateCol Unit v), Submodule.span_le]
  exact ⟨fun h _ ⟨_, he⟩ => he ▸ h, fun h => h ⟨(), rfl⟩⟩

theorem grid_tangent (A B : Matrix m n Frac)
    (hr : ∀ t ∈ grid (Fintype.card m), (A + up t • B).rank ≤ A.rank)
    (u : n → Frac) (hu : A *ᵥ u = 0) : B *ᵥ u ∈ A.mulVecLin.range := by
  rw [column_range]
  let c := replicateCol Unit (B *ᵥ u)
  obtain ⟨t,ht,ht0,h⟩ := grid_pivot (c.fromCols A) ((0 : Matrix m Unit Frac).fromCols B) 0 0
  have he : c.fromCols A + up t • (0 : Matrix m Unit Frac).fromCols B =
      c.fromCols (A + up t • B) := by
    ext i j
    cases j <;> simp
  rw [zero_smul,add_zero,he] at h
  refine h.trans (le_trans ((column_range (A + up t • B) _).mp ?_) (hr t ht))
  refine ⟨(up t)⁻¹ • u, ?_⟩
  rw [map_smul, mulVecLin_apply, Matrix.add_mulVec, Matrix.smul_mulVec,
    hu, zero_add, inv_smul_smul₀ ht0]

end

end TruthMines.ParityPolicy
