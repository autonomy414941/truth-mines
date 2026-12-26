module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! # Coordinate tests in a column space of codimension one -/

@[expose] public section

open Matrix Module

namespace TruthMines.Results.ChowdhuryArcMatrixRankSeparation

/-- A nonzero left null vector and a matching rank lower bound identify the whole
column space with a hyperplane. Its zero coordinates index exactly the coordinate
units in the column space. -/
theorem coordinate_units_of_corank_one {I J F : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [Field F] (M : Matrix I J F) (w : I → F) (hn : ∃ i, w i ≠ 0)
    (hk : w ᵥ* M = 0) (hr : Fintype.card I ≤ M.rank + 1) :
    M.rank + 1 = Fintype.card I ∧
    ∀ i, Pi.single i 1 ∈ Set.range M.mulVec ↔ w i = 0 := by
  let φ : Dual F (I → F) := dotProductBilin F F w
  have hφ (x : I → F) : φ x = w ⬝ᵥ x := rfl
  have hne : φ ≠ 0 := by
    obtain ⟨i,hi⟩ := hn
    intro h
    exact hi (by simpa [hφ, dotProduct_single_one] using
      (DFunLike.congr_fun h (Pi.single i (1 : F))))
  have hdim := Module.Dual.finrank_ker_add_one_of_ne_zero hne
  rw [Module.finrank_fintype_fun_eq_card] at hdim
  have hle : LinearMap.range M.mulVecLin ≤ LinearMap.ker φ := by
    rintro y ⟨x,rfl⟩
    change w ⬝ᵥ (M *ᵥ x) = 0
    rw [dotProduct_mulVec, hk, zero_dotProduct]
  have heq : LinearMap.range M.mulVecLin = LinearMap.ker φ :=
    Submodule.eq_of_le_of_finrank_le hle (by change _ ≤ M.rank; omega)
  change finrank F (LinearMap.range M.mulVecLin) + 1 = _ ∧ _
  rw [heq]
  refine ⟨hdim, fun i ↦ ?_⟩
  change Pi.single i 1 ∈ LinearMap.range M.mulVecLin ↔ _
  rw [heq]
  change (w ⬝ᵥ Pi.single i 1 = 0) ↔ _
  rw [dotProduct_single_one]

end TruthMines.Results.ChowdhuryArcMatrixRankSeparation
