module

public import TruthMines.Results.PartitionStability.Statement
import TruthMines.Results.PartitionStability.Comparison
import TruthMines.Results.PartitionStability.Gap
import TruthMines.Results.PartitionStability.Bridge

/-!
# Proofs for Partition and Schmidt Rank Over Imperfect Fields
-/

open TruthMines.Core.Algebra.PartitionRank
  TruthMines.Core.FieldTheory.InseparableGeneration
  TruthMines.Core.Algebra.TensorStrength

namespace TruthMines.Results.PartitionStability

public theorem bounds : Claim.bounds := by
  intro K _ n p _ _ hn h m
  exact bounds_proof hn h m

public theorem classification : Claim.classification := by
  intro n p K _ _ _ _ hn
  constructor
  · rintro ⟨C, hC⟩
    by_contra h
    obtain ⟨_, T, ht⟩ := failure hn h C
    exact ht.not_ge (hC _ _ T)
  · rintro ⟨b, hb⟩
    exact ⟨2 ^ n * n ^ (b.length + 1), fun _ _ _ _ => comparison (by omega) b hb⟩

public theorem counterexample : Claim.counterexample := by
  intro n p _ hn C
  exact failure hn (not_generated p) C

public theorem schmidt_classification : Claim.schmidt_classification := by
  intro n p K _ _ _ _ hn
  rw [← classification hn]
  have hn' : 0 < n := by omega
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨2 ^ (n + 1) * C, fun ι ο _ _ T => ?_⟩
    have hh := hC ι ο T
    rw [map_multilinear] at hh
    rw [mul_assoc]
    exact (rank_le_schmidt hn' T).trans (Nat.mul_le_mul_left _
      (hh.trans (Nat.mul_le_mul_left _ (schmidt_le hn' _))))
  · rintro ⟨C, hC⟩
    refine ⟨C * 2 ^ (n + 1), fun ι ο _ _ T => ?_⟩
    rw [map_multilinear, mul_assoc]
    exact (schmidt_le hn' T).trans ((hC ι ο T).trans
      (Nat.mul_le_mul_left _ (rank_le_schmidt hn' _)))

open MvPolynomial in
private theorem multilinear_homogeneous {n : ℕ} {K : Type} [Field K]
    {ι ο : Type} [Fintype ι] [Fintype ο] (T : Tensor n ι ο K) :
    (multilinear T).IsHomogeneous (n + 1) := by
  refine IsHomogeneous.sum _ _ _ fun o _ => ?_
  rw [Nat.add_comm n 1]
  refine (isHomogeneous_X K _).mul (IsHomogeneous.sum _ _ n fun f _ => ?_)
  have he := IsHomogeneous.prod Finset.univ
    (fun i : Fin n => (X (Sum.inl (i, f i)) : Form n ι ο K)) (fun _ => 1)
    (fun _ _ => isHomogeneous_X K _)
  simpa [Core.Algebra.PartitionRank.shift] using he.C_mul (T f o)

public theorem akz : Claim.akz := by
  intro n p _ hn C
  have hn' : 0 < n := by omega
  obtain ⟨N, T, hT⟩ := counterexample p hn (2 ^ (n + 1) * C)
  refine ⟨N, T, multilinear_homogeneous T, ?_⟩
  rw [map_multilinear]
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (2 ^ (n + 1)))
  rw [← mul_assoc]
  exact ((Nat.mul_le_mul_left _ (schmidt_le hn' _)).trans_lt hT).trans_le
    (rank_le_schmidt hn' _)

end TruthMines.Results.PartitionStability
