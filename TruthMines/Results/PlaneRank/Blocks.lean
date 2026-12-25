module

public import TruthMines.Core.NumberTheory.Transcendence.MatrixApprox.Basic
public import TruthMines.Core.NumberTheory.Transcendence.Shared.KroneckerRank
public import TruthMines.Results.PartialPetrial.SchurCorank

/-!
# Restricting two crossed incidence wires

Correct the first diagonal block by a low-rank matrix and take a Schur
complement. The second block is then available for additional restrictions.
-/

@[expose] public section

open Matrix
open scoped Kronecker
open TruthMines.Core.NumberTheory.Transcendence.MatrixApprox

namespace TruthMines.Results.PlaneRank

variable {F G K : Type*} [Field K] [Fintype F] [Fintype G]

omit [Fintype F] in
theorem rank_defect (A : Matrix F G K) (v : G → K)
    (hv : v ≠ 0) (h : A *ᵥ v = 0) : A.rank + 1 ≤ Fintype.card G := by
  have hk : (⊥ : Submodule K (G → K)) < A.mulVecLin.ker :=
    bot_lt_iff_ne_bot.mpr fun he => hv <| Submodule.mem_bot K |>.mp
      (he ▸ (show v ∈ A.mulVecLin.ker from h))
  have hp := Submodule.finrank_lt_finrank_of_lt hk
  rw [finrank_bot] at hp
  have eq := A.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at eq
  exact (Nat.add_le_add_left hp _).trans eq.le

private theorem diagonal_bound (U : Matrix F F K) (V : Matrix G G K) :
    (fromBlocks U 0 0 V).rank ≤ U.rank + V.rank := by
  classical
  let i : Matrix (F ⊕ G) F K := .of fun a x => if a = .inl x then 1 else 0
  let j : Matrix (F ⊕ G) G K := .of fun a x => if a = .inr x then 1 else 0
  have he : fromBlocks U 0 0 V = i * U * iᵀ + j * V * jᵀ := by
    ext (x|x) (y|y) <;>
      simp [i, j, mul_apply, ite_mul, mul_ite]
  rw [he]
  exact (rank_add_le _ _).trans <| Nat.add_le_add
    ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _))
    ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _))

theorem rank_neg_eq (M : Matrix F G K) : (-M).rank = M.rank := by
  classical
  have hn (A : Matrix F G K) : (-A).rank ≤ A.rank := by
    simpa only [Matrix.neg_mul, Matrix.one_mul] using
      rank_mul_le_right (-(1 : Matrix F F K)) A
  exact le_antisymm (hn M) (by simpa only [neg_neg] using hn (-M))

theorem rank_sub_bound (M N : Matrix F G K) : (M - N).rank ≤ M.rank + N.rank := by
  rw [sub_eq_add_neg]
  simpa only [rank_neg_eq] using rank_add_le M (-N)

theorem pivot [DecidableEq F]
    (A : Matrix F F K) (B : Matrix F G K) (C : Matrix G F K) (D : Matrix G G K) :
    Fintype.card F + (D + C * B).rank ≤
      (fromBlocks A B C D).rank + (A + 1).rank := by
  let M := fromBlocks A B C D
  let N := fromBlocks (A + 1) 0 0 (0 : Matrix G G K)
  have he : N - M = fromBlocks 1 (-B) (-C) (-D) := by
    simp only [N, M, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add, zero_add]
    congr 1
    abel
  let : Invertible (1 : Matrix F F K) := invertibleOne
  have hc := PartialPetrial.corank_fromBlocks_proof (1 : Matrix F F K) (-B) (-C) (-D)
  have hi : -D - -C * ⅟(1 : Matrix F F K) * -B = -(D + C * B) := by
    simp [sub_eq_add_neg, add_comm]
  rw [← he, hi, rank_neg_eq, Fintype.card_sum] at hc
  have hn := diagonal_bound (A + 1) (0 : Matrix G G K)
  rw [rank_zero, add_zero] at hn
  change N.rank ≤ _ at hn
  have hm := rank_sub_bound N M
  have hh := (D + C * B).rank_le_card_width
  change _ ≤ M.rank + _
  omega

/-- Two copies of a matrix with the terminal labels crossed. -/
def wires {P L : Type*} (E : Matrix P L K) {ι κ : Type*}
    (a : ι → P × L) (b : κ → P × L) : Matrix ι κ K :=
  .of fun i j => E (a i).1 (b j).2 * E (b j).1 (a i).2

theorem wires_bound {P L : Type*} [Fintype P] [Fintype L] (E : Matrix P L K)
    (a : F → P × L) (b : G → P × L) :
    (fromBlocks (wires E a a) (wires E a b) (wires E b a) (wires E b b)).rank ≤
      E.rank ^ 2 := by
  let f := Sum.elim a b
  have he : fromBlocks (wires E a a) (wires E a b) (wires E b a) (wires E b b) =
      (E ⊗ₖ Eᵀ).submatrix f (Prod.swap ∘ f) := by
    ext (i|i) (j|j) <;> rfl
  rw [he, sq]
  have h := (E ⊗ₖ Eᵀ).rank_submatrix_le f (Prod.swap ∘ f)
  rwa [rank_kronecker, rank_transpose] at h

end TruthMines.Results.PlaneRank
