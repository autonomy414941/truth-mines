module

public import TruthMines.Results.SkewAndSymmetricHadamardOpenOrders.Statement

/-!
# Statements for an amicable Hadamard pair of order 36

Table 3 of Đoković, Kotsireas, Kumar, Ó Catháin and Seberry (arXiv:2612.12658)
lists 36 as the first open order for amicable pairs.
-/

@[expose] public section

namespace TruthMines.Results.AmicableHadamard36

open TruthMines.Results.SkewAndSymmetricHadamardOpenOrders

/-- Order 36 of Problem 5 of Đoković et al., *Skew and symmetric Hadamard matrices*. -/
def Claim.exists_amicable_hadamard_order_36 : Prop :=
  ∃ M N : Matrix (Fin 36) (Fin 36) ℤ,
    IsSkewHadamard 36 M ∧ IsSymmetricHadamard 36 N ∧
    M * N.transpose = N * M.transpose

end TruthMines.Results.AmicableHadamard36
