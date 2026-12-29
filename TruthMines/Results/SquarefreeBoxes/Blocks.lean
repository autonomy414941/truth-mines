module

public import TruthMines.Results.SquarefreeBoxes.Lift
public import Mathlib.LinearAlgebra.Determinant

/-! # Determinant for a family of functions with separate last variables -/

@[expose] public section

open Module
noncomputable section
namespace SquarefreeBoxes

variable {σ ι K M : Type} [Field K] [AddCommGroup M] [Module K M]
  [DecidableEq σ] [Fintype σ] [DecidableEq ι] [Fintype ι]

theorem det_blocks (b : Basis (σ ⊕ ι) K M) (f : σ ⊕ ι → M) (a : σ → K) (d : ι → K)
    (hl : ∀ i, f (.inl i) = a i • b (.inl i))
    (hr : ∀ j, f (.inr j) - d j • b (.inr j) ∈
      Submodule.span K (Set.range (fun i => b (.inl i)))) :
    b.det f = (∏ i, a i) * ∏ j, d j := by
  have h₁ : (b.toMatrix f).toBlocks₁₁ = Matrix.diagonal a := by
    ext i j
    change b.toMatrix f (.inl i) (.inl j) = _
    by_cases h : i = j <;> simp [Basis.toMatrix_apply, hl, h, Ne.symm, eq_comm]
  have h₂ : (b.toMatrix f).toBlocks₂₁ = 0 := by
    ext i j
    change b.toMatrix f (.inr i) (.inl j) = (0 : K)
    simp [Basis.toMatrix_apply, hl]
  have h₃ : (b.toMatrix f).toBlocks₂₂ = Matrix.diagonal d := by
    ext i j
    let l := b.coord (.inr i)
    have hz : Submodule.span K (Set.range (fun k : σ => b (.inl k))) ≤ LinearMap.ker l := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨k, rfl⟩
      simp [l, Basis.coord_apply]
    have h := LinearMap.mem_ker.mp (hz (hr j))
    rw [map_sub, map_smul, sub_eq_zero] at h
    change l (f (.inr j)) = _
    rw [h]
    by_cases e : i = j <;>
      simp [l, Basis.coord_apply, e]
  rw [Basis.det_apply, ← Matrix.fromBlocks_toBlocks (b.toMatrix f), h₁, h₂, h₃,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_diagonal, Matrix.det_diagonal]

end SquarefreeBoxes
