module

public import TruthMines.Results.PlaneRank.Triple
public import TruthMines.Results.PlaneRank.Blocks

/-!
# A contraction with a single extra wire

Route one of the two small labels through a separate identity wire.
The other is absorbed by the point terminal of the residual.
-/

@[expose] public section

open Matrix Finset
open scoped Kronecker
open TruthMines.Core.NumberTheory.Transcendence.MatrixApprox

namespace TruthMines.Results.PlaneRank

variable {K P L I : Type*} [Field K] [Fintype P] [Fintype L]
  (E : Matrix P L K) (a b : I → P → K)

def route : Matrix ((I × I) × L) (P × P) K :=
  .of fun r s => ∑ m, (a r.1.1 ᵥ* E) m * E s.1 m *
    (∑ x, b r.1.2 x * residual E (x,r.2) (s.2,m))

theorem route_rank [Fintype I] :
    (route E a b).rank ≤ Fintype.card I * (residual E).rank := by
  classical
  let R := residual E
  let W := (1 : Matrix I I K) ⊗ₖ R
  let X : Matrix ((I × I) × L) (I × P × L) K :=
    .of fun r t => if r.1.1 = t.1 then (if r.2 = t.2.2 then b r.1.2 t.2.1 else 0) else 0
  let Y : Matrix (I × P × L) (P × P) K :=
    .of fun t s => if s.2 = t.2.1 then (a t.1 ᵥ* E) t.2.2 * E s.1 t.2.2 else 0
  have hx (i j k : I) (l m : L) (y : P) :
      (X * W) ((i,j),l) (k,y,m) =
        if i = k then ∑ x, b j x * R (x,l) (y,m) else 0 := by
    simp only [X, W, mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
      of_apply, Matrix.one_apply, ite_mul, zero_mul, one_mul]
    by_cases h : i = k <;> simp [h]
  have he : route E a b = X * W * Y := by
    ext ⟨⟨i,j⟩,l⟩ ⟨z,y⟩
    rw [mul_apply]
    simp only [Fintype.sum_prod_type, hx, Y, of_apply, ite_mul, zero_mul, mul_ite, mul_zero,
      sum_ite_irrel, sum_const_zero, Fintype.sum_ite_eq]
    simp [route, R, mul_comm]
  rw [he]
  have hr := (rank_mul_le_left (X * W) Y).trans (rank_mul_le_right X W)
  simpa only [W, R, rank_kronecker, rank_one] using hr

end TruthMines.Results.PlaneRank
