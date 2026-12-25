module

public import TruthMines.Results.RandomizedTarskiTripling.Statement
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring

/-!
# Randomized Query Model and Dimension-Tripling Parameters for Tarski Fixed Points

This module defines the finite `d`-dimensional grid lattice `Grid n d` (`[0, n - 1]^d` under
the coordinatewise partial order), the unique-fixed-point Tarski promise predicate
`IsUniqueTarski`, the adaptive deterministic decision-tree model `QueryTree n d` (recording
pathwise query count `queriesUsed`), and the finite-distribution randomized adaptive query model
`RandomizedQueryAlg n d`.

It also proves the linear Yao minimax theorem `yao_exists_hard_instance` on finite families of
unique-fixed-point Tarski instances and defines the decoupled `(w, L)` recursive grid-width
parameters `gridWidth` and `gridSize`.
-/

@[expose] public section

namespace TruthMines.Results.RandomizedTarskiTripling

/-- Linear Yao minimax principle for expected-query randomized Tarski algorithms: if every
deterministic query tree `T` satisfies a linear success-versus-query bound
`∑ s, T.succeedsNat (fam s) ≤ α * |Ω| + β * ∑ s, T.queriesUsed (fam s)` across a nonempty
finite family `fam : Ω → Grid n d → Grid n d` of unique-fixed-point Tarski instances, then for
every randomized algorithm `A` making at most `Q` expected queries on unique-fixed-point
instances, some instance `fam s` satisfies `A.successProb (fam s) ≤ α + β * Q`. -/
theorem yao_exists_hard_instance {n d : ℕ} {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (fam : Ω → Grid n d → Grid n d)
    (hfam : ∀ s : Ω, IsUniqueTarski (fam s))
    (α β : ℝ) (hβ : 0 ≤ β)
    (hdet : ∀ T : QueryTree n d,
      (∑ s : Ω, (T.succeedsNat (fam s) : ℝ)) ≤
        α * (Fintype.card Ω : ℝ) + β * (∑ s : Ω, (T.queriesUsed (fam s) : ℝ)))
    (A : RandomizedQueryAlg n d) (Q : ℝ)
    (hQ : ∀ f : Grid n d → Grid n d, IsUniqueTarski f → A.expectedQueries f ≤ Q) :
    ∃ s : Ω, A.successProb (fam s) ≤ α + β * Q := by
  have hsum_succ :
      ∑ s : Ω, A.successProb (fam s) ≤ (Fintype.card Ω : ℝ) * (α + β * Q) := by
    calc
      ∑ s : Ω, A.successProb (fam s)
          = ∑ s : Ω, ∑ c : A.Coins, A.weight c * ((A.tree c).succeedsNat (fam s) : ℝ) := rfl
      _ = ∑ c : A.Coins, ∑ s : Ω, A.weight c * ((A.tree c).succeedsNat (fam s) : ℝ) :=
            Finset.sum_comm
      _ = ∑ c : A.Coins, A.weight c * (∑ s : Ω, ((A.tree c).succeedsNat (fam s) : ℝ)) := by
            refine Finset.sum_congr rfl fun c _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ c : A.Coins, A.weight c *
            (α * (Fintype.card Ω : ℝ) +
              β * (∑ s : Ω, ((A.tree c).queriesUsed (fam s) : ℝ))) := by
            refine Finset.sum_le_sum fun c _ => ?_
            exact mul_le_mul_of_nonneg_left (hdet (A.tree c)) (A.weight_nonneg c)
      _ = (∑ c : A.Coins, A.weight c) * (α * (Fintype.card Ω : ℝ)) +
            β * (∑ c : A.Coins, A.weight c *
              (∑ s : Ω, ((A.tree c).queriesUsed (fam s) : ℝ))) := by
            simp only [mul_add, Finset.sum_add_distrib]
            congr 1
            · exact (Finset.sum_mul _ _ _).symm
            · rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun c _ => ?_
              ring
      _ = α * (Fintype.card Ω : ℝ) + β * (∑ s : Ω, A.expectedQueries (fam s)) := by
            rw [A.weight_sum_one, one_mul]
            congr 2
            calc
              ∑ c : A.Coins, A.weight c * (∑ s : Ω, ((A.tree c).queriesUsed (fam s) : ℝ))
                  = ∑ c : A.Coins, ∑ s : Ω, A.weight c * ((A.tree c).queriesUsed (fam s) : ℝ) := by
                      refine Finset.sum_congr rfl fun c _ => Finset.mul_sum _ _ _
              _ = ∑ s : Ω, ∑ c : A.Coins, A.weight c * ((A.tree c).queriesUsed (fam s) : ℝ) :=
                    Finset.sum_comm
              _ = ∑ s : Ω, A.expectedQueries (fam s) := rfl
      _ ≤ α * (Fintype.card Ω : ℝ) + β * (∑ _s : Ω, Q) := by
            gcongr with s _
            exact hQ (fam s) (hfam s)
      _ = (Fintype.card Ω : ℝ) * (α + β * Q) := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            ring
  by_contra! hgt
  have hstrict : (Fintype.card Ω : ℝ) * (α + β * Q) < ∑ s : Ω, A.successProb (fam s) := by
    calc
      (Fintype.card Ω : ℝ) * (α + β * Q)
          = ∑ _s : Ω, (α + β * Q) := by
              simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ < ∑ s : Ω, A.successProb (fam s) :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun s _ => hgt s
  exact not_lt_of_ge hsum_succ hstrict

end TruthMines.Results.RandomizedTarskiTripling
