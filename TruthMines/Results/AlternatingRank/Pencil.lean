module

public import TruthMines.Results.AlternatingRank.Pair

/-! The estimates for a linear pencil and for a simultaneous two-direction test. -/

@[expose] public section

open Matrix
open scoped Kronecker
open TruthMines.Core.NumberTheory.Transcendence.MatrixApprox

namespace TruthMines.AlternatingRank

variable {ι m n p : Type*} [Fintype ι]
variable {K : Type*} [Field K]

/-- Binary input with support s. -/
noncomputable def point (K : Type*) [Field K] (s : Finset ι) : ι → K :=
  ∑ i ∈ s, Pi.basisFun K ι i

theorem point_apply [DecidableEq ι] (s : Finset ι) (i : ι) :
    point K s i = if i ∈ s then 1 else 0 := by
  simp [point, Finset.sum_apply, Pi.basisFun_apply, Pi.single_apply]

private theorem direction (A : (ι → K) →ₗ[K] Matrix m n K) (a : ι → K)
    (X : Matrix p p K) :
    ∑ i, (a i • X) ⊗ₖ A (Pi.basisFun K ι i) = X ⊗ₖ A a := by
  have he : ∑ i, a i • Pi.basisFun K ι i = a := by
    simpa only [Pi.basisFun_repr] using (Pi.basisFun K ι).sum_repr a
  calc
    _ = X ⊗ₖ A (∑ i, a i • Pi.basisFun K ι i) := by
      simp only [map_sum, map_smul, tensor_sum, smul_kronecker, kronecker_smul]
    _ = _ := by rw [he]

variable [Fintype m] [Fintype n] [CharP K 2]

theorem linear_rank (A : (ι → K) →ₗ[K] Matrix m n K) (a : ι → K) :
    Fintype.card (Finset ι) * (A a).rank ≤
      2 * ∑ s : Finset ι, (A (point K s)).rank := by
  have hz (i j : ι) : (a i • shift K) * (a j • shift K) = 0 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, shift_sq, smul_zero, smul_zero]
  have h := square_zero_rank (fun i => A (Pi.basisFun K ι i)) (fun i => a i • shift K)
    (fun i => hz i i) (fun i j => (hz i j).trans (hz j i).symm)
  rw [direction A, rank_kronecker, Fintype.card_bool] at h
  simp only [point, map_sum]
  exact le_trans (Nat.mul_le_mul_left _
    (by simpa using Nat.mul_le_mul_right (A a).rank (shift_rank K))) h

theorem two_directions (A : (ι → K) →ₗ[K] Matrix m n K) (a b : ι → K) :
    Fintype.card (Finset ι) * (first K ⊗ₖ A a + second K ⊗ₖ A b).rank ≤
      4 * ∑ s : Finset ι, (A (point K s)).rank := by
  have h := square_zero_rank (fun i => A (Pi.basisFun K ι i)) (fun i => mix (a i) (b i))
    (fun i => mix_sq _ _) (fun i j => mix_comm _ _ _ _)
  simp only [mix, add_kronecker, Finset.sum_add_distrib, direction A] at h
  simpa only [point, map_sum, Q, Fintype.card_prod, Fintype.card_bool] using h

end TruthMines.AlternatingRank
