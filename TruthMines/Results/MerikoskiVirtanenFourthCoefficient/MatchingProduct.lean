module

public import TruthMines.Results.MerikoskiVirtanenFourthCoefficient.MatchingCodes
public import TruthMines.Results.MerikoskiVirtanenFourthCoefficient.Statement
import Mathlib.Tactic.Ring

/-! A product with four exceptional rows and all other rows equal. Reindex
only the auxiliary factors, never divide by a matching sum (it may vanish). -/

@[expose] public section

open Polynomial BigOperators

namespace TruthMines.Results.MerikoskiVirtanenFourthCoefficient.AllOrders

theorem filter_product {M : Type*} [CommMonoid M] (h : Fin 4 → Bool) (f : Fin 4 → M) :
    (∏ i, if h i then f i else 1) = ((rows.filter h).map f).prod := by
  have hn : (rows.filter h).Nodup := List.Nodup.filter _ (by decide : rows.Nodup)
  have hu : rows.toFinset = Finset.univ := by decide
  rw [← List.prod_toFinset f hn,List.toFinset_filter,hu,Finset.prod_filter]

/-- Values indexed by all rows of a matching: the exceptional four rows can
see their four column labels or a generic spectator column; on the remaining
rows only the destination column is relevant. -/
def factor {q : ℕ} {M : Type*} (σ : Equiv.Perm (Ix q))
    (K : Fin 4 → Fin 5 → M) (L : Fin 4 → M) (s : M) : Ix q → M :=
  Sum.elim (fun i => K i (matchCode σ i))
    (fun j => (σ (.inr j)).elim L (fun _ => s))

/-- Arbitrarily many permutations collapse to four encoded destinations and
the remaining spectator power. Valid in an arbitrary commutative monoid. -/
theorem product_matching {q : ℕ} {M : Type*} [CommMonoid M] (σ : Equiv.Perm (Ix q))
    (K : Fin 4 → Fin 5 → M) (L : Fin 4 → M) (s : M) :
    (∏ x, factor σ K L s x) =
    (∏ i, K i (matchCode σ i)) *
      (((rows.filter fun j => !(hasCol (matchCode σ) j)).map L).prod * s ^ extraCount σ) := by
  let g (y : Ix q) : M :=
    if (σ.symm y).isRight then y.elim L (fun _ => s) else 1
  let a : Ix q → M := Sum.elim (fun i => K i (matchCode σ i)) (fun _ => 1)
  have split (x : Ix q) : factor σ K L s x = a x * g (σ x) := by
    cases x <;> simp [factor,g,a]
  have left (j : Fin 4) : g (.inl j) = if !(hasCol (matchCode σ) j) then L j else 1 := by
    rw [match_hasCol]
    cases h : σ.symm (.inl j) <;> simp [g,h]
  have right : (∏ j : Fin q, g (.inr j)) = s ^ extraCount σ := by
    change (∏ j : Fin q, if (σ.symm (.inr j)).isRight then s else 1) = _
    rw [← Finset.prod_filter, Finset.prod_const,extraCount,Finset.sum_boole]
    rfl
  calc
    (∏ x, factor σ K L s x) = (∏ x, a x) * ∏ x, g (σ x) := by simp_rw [split,Finset.prod_mul_distrib]
    _ = (∏ i, K i (matchCode σ i)) * ∏ y, g y := by
      rw [Equiv.prod_comp σ g]
      congr 1
      rw [Fintype.prod_sum_type]; simp [a]
    _ = _ := by
      rw [Fintype.prod_sum_type,right]
      simp_rw [left,filter_product]

/-- Actual matching characteristic polynomial in a form whose degree-one
coefficient is accessible by the product rule. -/
theorem matched_poly {q : ℕ} (σ : Equiv.Perm (Ix q)) (a : Fin 4 → ℂ) (b : Fin 5 → ℂ) (T c : ℂ) :
    let A : Ix q → ℂ := Sum.elim a (fun _ => T)
    let B : Ix q → ℂ := Sum.elim (fun j : Fin 4 => b j.castSucc) (fun _ => c-T)
    let p := matchCode σ
    let k (i : Fin 4) (j : Fin 5) : ℂ[X] :=
      X + C (a i + if j = 4 then c-T else b j)
    let l (j : Fin 4) : ℂ[X] := X + C (T + b j.castSucc)
    let v : ℂ[X] := X + C c
    (-(Matrix.diagonal fun i => A i + B (σ i))).charpoly =
      (∏ i, k i (p i)) * (((rows.filter fun j => !(hasCol p j)).map l).prod * v^extraCount σ) := by
  dsimp only
  rw [Matrix.diagonal_neg,Matrix.charpoly_diagonal]
  let k (i : Fin 4) (j : Fin 5) : ℂ[X] :=
    X + C (a i + if j = 4 then c-T else b j)
  let l (j : Fin 4) : ℂ[X] := X + C (T + b j.castSucc)
  rw [← product_matching σ k l (X + C c)]
  apply Finset.prod_congr rfl
  intro x _
  cases x with
  | inl i =>
    cases hh : σ (.inl i) with
    | inr h => simp [factor,matchCode,hh,encode,k]; ring
    | inl j => fin_cases j <;> simp [factor,matchCode,hh,encode,k] <;> ring
  | inr i =>
    cases hh : σ (.inr i) with
    | inl j => simp [factor,hh,l]; ring
    | inr j => simp [factor,hh,l]

end TruthMines.Results.MerikoskiVirtanenFourthCoefficient.AllOrders
