module

public import TruthMines.Results.HyperTrace.Model
public import TruthMines.Results.CircularTrace.Budget

/-!
# Counting the source family by induction
-/

@[expose] public section

namespace TruthMines.Results.HyperTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace MatrixTrace CircularTrace
open scoped ComplexConjugate

variable {p : Parameter} {d n m k : ℕ}
variable {M D R r : ℕ} {S A B L K δ ε : ℝ} {α β z : ℂ}

open scoped Classical

variable {ι : Type}

def lists (A : Finset ι) : ℕ → Finset (List ι)
  | 0 => {[]}
  | k+1 => (A ×ˢ lists A k).image fun t => t.1 :: t.2

lemma lists_iff {U : List ι} {A : Finset ι} :
    U ∈ lists A k ↔ U.length = k ∧ ∀ x ∈ U, x ∈ A := by
  induction k generalizing U with
  | zero => cases U <;> simp [lists]
  | succ k ih =>
    cases U with
    | nil => simp [lists]
    | cons x U => simp [lists,ih,and_assoc,and_left_comm]

lemma lists_card (A : Finset ι) (k : ℕ) : (lists A k).card ≤ A.card^k := by
  induction k with
  | zero => simp [lists]
  | succ k ih =>
    rw [lists,pow_succ']
    refine card_image_le.trans ?_
    rw [card_product]
    exact Nat.mul_le_mul_left _ ih

def pool (n : ℕ) : (d : ℕ) → Finset (Tensor d)
  | 0 => (univ : Finset Sym)
  | d+1 => lists (pool n d) n

lemma pool_iff {X : Tensor d} : X ∈ pool n d ↔ Full n d X := by
  induction d with
  | zero => exact iff_of_true (mem_univ (α := Sym) X) trivial
  | succ d ih =>
    change List (Tensor d) at X
    refine (lists_iff (U := X) (A := pool n d) (k := n)).trans ?_
    change _ ↔ X.length = n ∧ ∀ x ∈ X, Full n d x
    simp only [ih]

lemma pool_card (n d : ℕ) : (pool n d).card ≤ 2^(n^d) := by
  induction d with
  | zero =>
    change (univ : Finset (Fin 2)).card ≤ _
    simp
  | succ d ih =>
    rw [pool,pow_succ,pow_mul]
    exact (lists_card _ _).trans (Nat.pow_le_pow_left ih _)

end

end TruthMines.Results.HyperTrace
