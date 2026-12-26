module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic.Ring

/-!
# The trilinear form of a complementary incidence matrix

Use the three copies of each column symmetrically. In a projective
plane over the residue field, `triple` detects noncollinear triples.
-/

@[expose] public section

open Matrix Finset

namespace TruthMines.Results.PlaneRank

variable {P L K : Type*} [Field K] [Fintype L] (E : Matrix P L K)

def triple (x y z : P) : K := ∑ m, E x m * E y m * E z m

/-- The residual of the crossed product after eliminating the flags. -/
def residual [Fintype P] : Matrix (P × L) (P × L) K :=
  .of fun a b => E a.1 b.2 * E b.1 a.2 -
    ∑ z, E z a.2 * E z b.2 * triple E a.1 b.1 z

variable [Fintype P]

def slice : (P → K) →ₗ[K] (P → K) →ₗ[K] (P → K) →ₗ[K] K where
  toFun w := LinearMap.mk₂ K
    (fun a b => ∑ l, (a ᵥ* E) l * (b ᵥ* E) l * (w ᵥ* E) l)
    (by intros; simp [add_vecMul, add_mul, sum_add_distrib])
    (by intros; simp [smul_vecMul, mul_assoc, mul_sum])
    (by intros; simp [add_vecMul, mul_add, add_mul, sum_add_distrib])
    (by intros; simp [smul_vecMul, mul_left_comm, mul_assoc, mul_sum])
  map_add' x y := by
    ext a b
    simp [LinearMap.mk₂_apply, add_vecMul, mul_add, sum_add_distrib]
  map_smul' t x := by
    ext a b
    simp [LinearMap.mk₂_apply, smul_vecMul, mul_left_comm, mul_assoc, mul_sum]

theorem slice_apply (w a b : P → K) :
    slice E w a b = ∑ l, (a ᵥ* E) l * (b ᵥ* E) l * (w ᵥ* E) l := rfl

theorem slice_single [DecidableEq P] (w : P → K) (x y : P) :
    slice E w (Pi.single x 1) (Pi.single y 1) = ∑ z, w z * triple E x y z := by
  rw [slice_apply]
  simp only [single_vecMul, one_smul, row_apply]
  simp only [vecMul, dotProduct, triple, Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro l _
  ring

end TruthMines.Results.PlaneRank
