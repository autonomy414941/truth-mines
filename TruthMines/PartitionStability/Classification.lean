import TruthMines.PartitionStability.Comparison
import TruthMines.PartitionStability.Gap
import TruthMines.PartitionStability.Bridge
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
For each order n+1 ≥ 3 and each infinite field of prime characteristic
p, linear comparison with partition rank over the algebraic closure is
equivalent to finite generation over the subfield of p-th powers.
-/

open TruthMines.Core.Algebra.PartitionRank
  TruthMines.Core.FieldTheory.InseparableGeneration
  TruthMines.Core.Algebra.TensorStrength

namespace TruthMines.PartitionStability

variable {n p : ℕ} {K : Type} [Field K]

/-- A single field-dependent comparison, uniform in all dimensions. -/
def Stable (n : ℕ) (K : Type) [Field K] : Prop :=
  ∃ C : ℕ, ∀ (ι ο : Type) [Fintype ι] [Fintype ο] (T : Tensor n ι ο K),
    rank T ≤ C * rank (change (AlgebraicClosure K) T)

def SchmidtStable (n : ℕ) (K : Type) [Field K] : Prop :=
  ∃ C : ℕ, ∀ (ι ο : Type) [Fintype ι] [Fintype ο] (T : Tensor n ι ο K),
    schmidt (n+1) (multilinear T) ≤
      C * schmidt (n+1) (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (multilinear T))

theorem classification [Infinite K] [Fact p.Prime] [CharP K p] (hn : 2 ≤ n) :
    Stable n K ↔ ∃ b : List K, Generates p b := by
  constructor
  · rintro ⟨C,hC⟩
    by_contra h
    obtain ⟨_,T,ht⟩ := failure hn h C
    exact ht.not_ge (hC _ _ T)
  · rintro ⟨b,hb⟩
    exact ⟨2^n * n^(b.length+1),fun _ _ _ _ => comparison (by omega) b hb⟩

/-- One fixed counterexample field per characteristic works simultaneously
for all tensor orders at least three. -/
theorem counterexample (p : ℕ) [Fact p.Prime] (hn : 2 ≤ n) (C : ℕ) :
    ∃ (N : ℕ) (T : Tensor n (Fin N) (Fin N) (RationalField p)),
      C * rank (change (AlgebraicClosure (RationalField p)) T) < rank T :=
  failure hn (not_generated p) C

/-- The same criterion for the Schmidt formulation of stability, allowing
arbitrary lower-degree products in both decompositions. -/
theorem schmidt_classification [Infinite K] [Fact p.Prime] [CharP K p] (hn : 2 ≤ n) :
    SchmidtStable n K ↔ ∃ b : List K, Generates p b := by
  rw [← classification hn]
  have hn' : 0 < n := by omega
  constructor
  · rintro ⟨C,hC⟩
    refine ⟨2^(n+1)*C,fun ι ο _ _ T => ?_⟩
    have hh := hC ι ο T
    rw [map_multilinear] at hh
    rw [mul_assoc]
    exact (rank_le_schmidt hn' T).trans (Nat.mul_le_mul_left _
      (hh.trans (Nat.mul_le_mul_left _ (schmidt_le hn' _))))
  · rintro ⟨C,hC⟩
    refine ⟨C*2^(n+1),fun ι ο _ _ T => ?_⟩
    rw [map_multilinear,mul_assoc]
    exact (schmidt_le hn' T).trans ((hC ι ο T).trans
      (Nat.mul_le_mul_left _ (rank_le_schmidt hn' _)))

open MvPolynomial in
theorem multilinear_homogeneous {ι ο : Type} [Fintype ι] [Fintype ο] (T : Tensor n ι ο K) :
    (multilinear T).IsHomogeneous (n+1) := by
  refine IsHomogeneous.sum _ _ _ fun o _ => ?_
  rw [Nat.add_comm n 1]
  refine (isHomogeneous_X K _).mul (IsHomogeneous.sum _ _ n fun f _ => ?_)
  have he := IsHomogeneous.prod Finset.univ
    (fun i : Fin n => (X (Sum.inl (i,f i)) : Form n ι ο K)) (fun _ => 1)
    (fun _ _ => isHomogeneous_X K _)
  -- Disambiguate from `Core.Algebra.TensorStrength.shift` (opened via `Factors` and `Generator`).
  simpa [Core.Algebra.PartitionRank.shift] using he.C_mul (T f o)

/-- Negative answer to Adiprasito–Kazhdan–Ziegler Conjecture 1.7 in
each order at least three, with the ground field fixed. -/
theorem akz (p : ℕ) [Fact p.Prime] (hn : 2 ≤ n) (C : ℕ) :
    ∃ (N : ℕ) (T : Tensor n (Fin N) (Fin N) (RationalField p)),
      (multilinear T).IsHomogeneous (n+1) ∧
      C * schmidt (n+1) (MvPolynomial.map
        (algebraMap (RationalField p) (AlgebraicClosure (RationalField p))) (multilinear T)) <
      schmidt (n+1) (multilinear T) := by
  have hn' : 0 < n := by omega
  obtain ⟨N,T,hT⟩ := counterexample p hn (2^(n+1)*C)
  refine ⟨N,T,multilinear_homogeneous T,?_⟩
  rw [map_multilinear]
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (2^(n+1)))
  rw [← mul_assoc]
  exact ((Nat.mul_le_mul_left _ (schmidt_le hn' _)).trans_lt hT).trans_le
    (rank_le_schmidt hn' _)

end TruthMines.PartitionStability
