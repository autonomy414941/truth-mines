import Mathlib.Combinatorics.Matroid.Basic
import Mathlib.Combinatorics.Matroid.Minor.Contract
import Mathlib.Combinatorics.Matroid.Minor.Restrict
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Core Definitions for Rota's Basis Conjecture

This module sets up the general matroid and linear-algebraic formulations of Rota's Basis
Conjecture (Rota 1989; Huang-Rota 1994), Latin-square signed enumerators, circulant rectangular
Rota decompositions for matroid flag quotients, and the determinant-product non-vanishing criterion
over fields.
-/

namespace TruthMines.RotasBasisConjecture

/-- Given `n` matrices `B : Fin n → Matrix (Fin n) (Fin n) R` and row permutations
`π : Fin n → Equiv.Perm (Fin n)`, `colTransversalMatrix B π c` is the `n × n` matrix whose `i`-th
column is column `π i c` of `B i`. -/
def colTransversalMatrix {R : Type*} {n : ℕ}
    (B : Fin n → Matrix (Fin n) (Fin n) R)
    (π : Fin n → Equiv.Perm (Fin n)) (c : Fin n) : Matrix (Fin n) (Fin n) R :=
  fun r i => B i r (π i c)

/-- The product of all `n` column-transversal determinants associated with row permutations `π`. -/
def colDetProduct {R : Type*} [CommRing R] {n : ℕ}
    (B : Fin n → Matrix (Fin n) (Fin n) R)
    (π : Fin n → Equiv.Perm (Fin n)) : R :=
  ∏ c : Fin n, (colTransversalMatrix B π c).det

/-- The `w`-weighted column-determinant polynomial `Φ_w(B) = ∑ π, w(π) ∏ c, det C_c(B, π)`. -/
def weightedColDetSum {R : Type*} [CommRing R] {n : ℕ}
    (w : (Fin n → Equiv.Perm (Fin n)) → R)
    (B : Fin n → Matrix (Fin n) (Fin n) R) : R :=
  ∑ π : Fin n → Equiv.Perm (Fin n), w π * colDetProduct B π

/-- **Linear Rota's Basis Conjecture** in dimension `n` over a commutative ring `R`. -/
def LinearRotasBasisProp (R : Type*) [CommRing R] (n : ℕ) : Prop :=
  ∀ B : Fin n → Matrix (Fin n) (Fin n) R,
    (∀ i : Fin n, IsUnit (B i).det) →
    ∃ π : Fin n → Equiv.Perm (Fin n),
      ∀ c : Fin n, IsUnit (colTransversalMatrix B π c).det

/-- Over a field `F`, non-vanishing of `weightedColDetSum w B` yields a valid Rota transversal
basis decomposition. -/
theorem linearRotasBasis_of_weightedColDetSum_ne_zero {F : Type*} [Field F] {n : ℕ}
    {B : Fin n → Matrix (Fin n) (Fin n) F}
    {w : (Fin n → Equiv.Perm (Fin n)) → F}
    (hne : weightedColDetSum w B ≠ 0) :
    ∃ π : Fin n → Equiv.Perm (Fin n),
      ∀ c : Fin n, IsUnit (colTransversalMatrix B π c).det := by
  classical
  have hex : ∃ π : Fin n → Equiv.Perm (Fin n), w π * colDetProduct B π ≠ 0 := by
    by_contra hall
    simp only [not_exists, ne_eq, not_not] at hall
    apply hne
    unfold weightedColDetSum
    exact Finset.sum_eq_zero (fun π _ => hall π)
  rcases hex with ⟨π, hπ⟩
  have hprod : colDetProduct B π ≠ 0 := right_ne_zero_of_mul hπ
  refine ⟨π, fun c => isUnit_iff_ne_zero.mpr ?_⟩
  intro hc
  apply hprod
  unfold colDetProduct
  exact Finset.prod_eq_zero (Finset.mem_univ c) hc

/-- **Matroid Rota's Basis Property** for `M : Matroid α` at rank `n`. -/
def MatroidRotasBasisProp {α : Type*} (M : Matroid α) (n : ℕ) : Prop :=
  ∀ B : Fin n → Fin n → α,
    (∀ i : Fin n, Function.Injective (B i) ∧ M.IsBase (Set.range (B i))) →
    ∃ π : Fin n → Equiv.Perm (Fin n),
      ∀ c : Fin n,
        Function.Injective (fun i : Fin n => B i (π i c)) ∧
        M.IsBase (Set.range (fun i : Fin n => B i (π i c)))

/-- Cyclic subtraction `(j - s) mod (n + 1)` on `Fin (n + 1)`. -/
def cycSub {n : ℕ} (j : Fin (n + 1)) (s : ℕ) : Fin (n + 1) :=
  ⟨(j.1 + (n + 1) - s % (n + 1)) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩

/-- **Circulant Rectangular Rota Basis Property** of width `r` and length `n + 1` for `N : Matroid α`. -/
def HasCirculantBandDecomposition {α : Type*} (N : Matroid α) (r n : ℕ) : Prop :=
  ∀ A : Fin (n + 1) → Fin r → α,
    (∀ i : Fin (n + 1), Function.Injective (A i) ∧ N.IsBase (Set.range (A i))) →
    ∃ π : Fin (n + 1) → Equiv.Perm (Fin r),
      ∀ j : Fin (n + 1),
        Function.Injective (fun s : Fin r => A (cycSub j s.1) (π (cycSub j s.1) s)) ∧
        N.IsBase (Set.range (fun s : Fin r => A (cycSub j s.1) (π (cycSub j s.1) s)))

/-- An `n × n` array `L : Fin n → Equiv.Perm (Fin n)` forms a **Latin square** when every column is
also a bijection on `Fin n`. -/
def IsLatinSquare {n : ℕ} (L : Fin n → Equiv.Perm (Fin n)) : Prop :=
  ∀ c : Fin n, Function.Bijective (fun i : Fin n => L i c)

end TruthMines.RotasBasisConjecture
