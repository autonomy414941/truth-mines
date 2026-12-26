module

public import TruthMines.Core.Algebra.PartitionRank
public import TruthMines.Results.PartitionSubrank.Statement

/-!
# Statements for the Ordinary Subrank of Square Matrix Multiplication

Defines `Entry` and the matrix-multiplication coefficient tensor `multiplication`, together with
`Claim.contract_mul`, `Claim.subrank_multiplication`, and `Claim.subrank_four`.
-/

@[expose] public noncomputable section

open Finset
open TruthMines.Core.Algebra.PartitionRank TruthMines.Results.PartitionSubrank

namespace TruthMines.Results.MatrixSubrank

abbrev Entry (n : ℕ) := Fin n × Fin n

/-- Coefficient tensor of `(X, Y) ↦ X Y` in the elementary matrix bases. -/
def multiplication (K : Type) [Field K] (n : ℕ) : Tensor 2 (Entry n) (Entry n) K :=
  fun p a => if (p 0).1 = a.1 then
    if (p 1).1 = (p 0).2 then if (p 1).2 = a.2 then 1 else 0 else 0 else 0

/-! ## Claims -/

/-- Contraction of `multiplication K n` computes the matrix product `(X Y)_{a b} = ∑_j X_{a j} Y_{j b}`. -/
def Claim.contract_mul : Prop :=
  ∀ {K : Type} [Field K] {n : ℕ} (x : Fin 2 → Entry n → K) (a : Entry n),
    contract (multiplication K n) x a = ∑ j, x 0 (a.1, j) * x 1 (j, a.2)

/-- The subrank of `n × n` matrix multiplication is at most `n(n+1)/2`, with strict inequality
for even `n > 0`. -/
def Claim.subrank_multiplication : Prop :=
  ∀ (K : Type) [Field K] (n : ℕ),
    2 * subrank (multiplication K n) ≤ n * (n + 1) ∧
    (0 < n → Even n → 2 * subrank (multiplication K n) < n * (n + 1))

/-- Sharpness at `n = 4`: the ordinary subrank of `4 × 4` matrix multiplication equals `9`. -/
def Claim.subrank_four : Prop :=
  ∀ (K : Type) [Field K], subrank (multiplication K 4) = 9

end TruthMines.Results.MatrixSubrank
