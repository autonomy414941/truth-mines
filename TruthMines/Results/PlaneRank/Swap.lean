module

public import TruthMines.Results.PlaneRank.Contraction
public import TruthMines.Results.PlaneRank.Slices
public import TruthMines.Results.PlaneRank.Exterior

/-!
# Cancellation on exchanging the two routes

The error term in the contraction is a product of two slices of the
same symmetric tensor. Interchanging the small labels and the two
output points leaves it fixed. Subtracting exposes an exterior square.
-/

@[expose] public section

open Matrix Finset

namespace TruthMines.Results.PlaneRank

variable {K P L I : Type*} [Field K] [Fintype L] [Fintype P]
  (E : Matrix P L K)

private def pair (b : P → K) (y u : P) : K :=
  ∑ m, (b ᵥ* E) m * E y m * E u m

private theorem pair_eq (b : P → K) (y u : P) :
    ∑ x, b x * triple E x y u = pair E b y u := by
  simp only [pair, triple, vecMul, dotProduct, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  apply sum_congr rfl
  intro x _
  ring

private theorem contract_one (b : P → K) (l m : L) (y : P) :
    ∑ x, b x * residual E (x,l) (y,m) =
      (b ᵥ* E) m * E y l - ∑ u, E u l * E u m * pair E b y u := by
  simp only [residual, of_apply, mul_sub, sum_sub_distrib, Finset.mul_sum]
  congr 1
  · simp [vecMul, dotProduct, sum_mul, mul_assoc]
  · rw [sum_comm]
    apply sum_congr rfl
    intro u _
    rw [← pair_eq, Finset.mul_sum]
    apply sum_congr rfl
    intro x _
    ring

variable (a b : I → P → K)

private theorem route_eq (i j : I) (l : L) (z y : P) :
    route E a b ((i,j),l) (z,y) =
      (products E a b * Eᵀ) (i,j) z * E y l -
        ∑ u, E u l * pair E (a i) z u * pair E (b j) y u := by
  simp only [route, of_apply, contract_one, mul_sub, Finset.mul_sum, sum_sub_distrib]
  congr 1
  · simp only [mul_apply, products, of_apply, transpose_apply, sum_mul]
    apply sum_congr rfl
    intro m _
    ring
  · rw [sum_comm]
    apply sum_congr rfl
    intro u _
    rw [show pair E (a i) z u = ∑ m, (a i ᵥ* E) m * E z m * E u m from rfl,
      Finset.mul_sum, sum_mul]
    apply sum_congr rfl
    intro m _
    ring

private theorem swap_eq :
    exterior (products E a b * Eᵀ) Eᵀ =
      route E a b - (route E b a).submatrix (Prod.map Prod.swap id) Prod.swap := by
  ext ⟨⟨i,j⟩,l⟩ ⟨z,y⟩
  rw [exterior_entry, Matrix.sub_apply, submatrix_apply]
  simp only [Prod.map_apply, Prod.swap_prod_mk, id_eq, route_eq, transpose_apply]
  have hp : (products E b a * Eᵀ) (j,i) y = (products E a b * Eᵀ) (i,j) y := by
    simp [mul_apply, products, mul_comm]
  have hs : ∑ u, E u l * pair E (b j) y u * pair E (a i) z u =
      ∑ u, E u l * pair E (a i) z u * pair E (b j) y u := by
    apply sum_congr rfl
    intro u _
    ring
  rw [hp, hs]
  abel

theorem swap_rank [Fintype I] :
    (exterior (products E a b * Eᵀ) Eᵀ).rank ≤
      2 * (Fintype.card I * (residual E).rank) := by
  rw [swap_eq, two_mul]
  exact (rank_sub_bound _ _).trans (Nat.add_le_add (route_rank E a b)
    ((rank_submatrix_le _ _ _).trans (route_rank E b a)))

end TruthMines.Results.PlaneRank
