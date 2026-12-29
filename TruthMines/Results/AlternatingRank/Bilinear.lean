module

public import TruthMines.Results.AlternatingRank.Pencil

/-!
For an alternating bilinear matrix the *mean* binary rank retains at least
three eighths of the rank at any pair of vectors over a characteristic-two
field. The scalar two-by-two determinant meets this constant.
-/

@[expose] public section

open Matrix
open scoped Kronecker
open TruthMines.Core.NumberTheory.Transcendence.MatrixApprox

namespace TruthMines.AlternatingRank

variable {ι m n : Type*} {K : Type*} [Field K] [CharP K 2]

private def liftPair (A : (ι → K) →ₗ[K] (ι → K) →ₗ[K] Matrix m n K)
    (a b : ι → K) : (ι → K) →ₗ[K] Matrix (Q × m) (Q × n) K where
  toFun x := first K ⊗ₖ A a x + second K ⊗ₖ A b x
  map_add' x y := by
    rw [map_add, map_add, kronecker_add, kronecker_add, add_add_add_comm]
  map_smul' t x := by
    simp only [map_smul, kronecker_smul, RingHom.id_apply, smul_add]

private theorem swap_eq (A : (ι → K) →ₗ[K] (ι → K) →ₗ[K] Matrix m n K)
    (h : ∀ a, A a a = 0) (a b : ι → K) : A b a = A a b := by
  have he := h (a+b)
  rw [map_add A, LinearMap.add_apply, map_add, map_add, h, h, zero_add, add_zero] at he
  exact add_left_cancel (he.trans (plus_self _).symm)

private theorem pair_identity (A : (ι → K) →ₗ[K] (ι → K) →ₗ[K] Matrix m n K)
    (h : ∀ a, A a a = 0) (a b : ι → K) :
    first K ⊗ₖ liftPair A a b a + second K ⊗ₖ liftPair A a b b =
      Matrix.reindex (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) (pairMatrix K ⊗ₖ A a b) := by
  change first K ⊗ₖ (first K ⊗ₖ A a a + second K ⊗ₖ A b a) +
    second K ⊗ₖ (first K ⊗ₖ A a b + second K ⊗ₖ A b b) = _
  rw [h, h, swap_eq A h a b, kronecker_zero, kronecker_zero, zero_add, add_zero,
      pairMatrix, add_kronecker]
  ext ⟨i,j,k⟩ ⟨l,r,s⟩
  simp [mul_assoc]

variable [Fintype ι] [Fintype m] [Fintype n]

theorem bilinear_rank (A : (ι → K) →ₗ[K] (ι → K) →ₗ[K] Matrix m n K)
    (h : ∀ a, A a a = 0) (a b : ι → K) :
    3 * Fintype.card (Finset ι)^2 * (A a b).rank ≤
      8 * ∑ s : Finset ι, ∑ t : Finset ι, (A (point K s) (point K t)).rank := by
  let N := Fintype.card (Finset ι)
  have he := two_directions (liftPair A a b) a b
  rw [pair_identity A h, Matrix.rank_reindex, rank_kronecker] at he
  have hf : (N * (6 * (A a b).rank)) ≤ 4 * ∑ t : Finset ι, (liftPair A a b (point K t)).rank :=
    le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (pair_rank K))) he
  have hg (t : Finset ι) : N * (liftPair A a b (point K t)).rank ≤
      4 * ∑ s : Finset ι, (A (point K s) (point K t)).rank :=
    two_directions (A.flip (point K t)) a b
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun t _ => hg t)
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm (f := fun t s =>
    (A (point K s) (point K t)).rank)] at ht
  have hi := Nat.mul_le_mul_left N hf
  rw [mul_left_comm N 4] at hi
  have hfini := hi.trans (Nat.mul_le_mul_left 4 ht)
  unfold N at hfini
  nlinarith only [hfini]

end TruthMines.AlternatingRank
