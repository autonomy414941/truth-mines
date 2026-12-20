import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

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

namespace TruthMines.RandomizedTarskiTripling

/-- The finite `d`-dimensional grid `[0, n - 1]^d`, equipped with the coordinatewise order. -/
abbrev Grid (n d : ℕ) : Type := Fin d → Fin n

/-- A map `f : Grid n d → Grid n d` is a unique-fixed-point Tarski instance if it is monotone
with respect to the coordinatewise order and admits a unique fixed point. Any algorithm that
finds a fixed point of every monotone map on `Grid n d` a fortiori succeeds on every
`IsUniqueTarski` instance. -/
def IsUniqueTarski {n d : ℕ} (f : Grid n d → Grid n d) : Prop :=
  Monotone f ∧ ∃! x : Grid n d, f x = x

/-- A finite adaptive deterministic query tree over oracle `Grid n d → Grid n d` returning a
candidate fixed point in `Grid n d`. -/
inductive QueryTree (n d : ℕ) : Type
  | leaf (ans : Grid n d) : QueryTree n d
  | query (x : Grid n d) (next : Grid n d → QueryTree n d) : QueryTree n d

/-- Candidate fixed point output by `T` on oracle `f`. -/
def QueryTree.eval {n d : ℕ} : QueryTree n d → (Grid n d → Grid n d) → Grid n d
  | .leaf ans, _ => ans
  | .query x next, f => (next (f x)).eval f

/-- Exact number of oracle evaluation queries made by `T` along its execution path on `f`. -/
def QueryTree.queriesUsed {n d : ℕ} : QueryTree n d → (Grid n d → Grid n d) → ℕ
  | .leaf _, _ => 0
  | .query x next, f => 1 + (next (f x)).queriesUsed f

/-- Indicator (`1` or `0` in `ℕ`) that `T` outputs a fixed point of `f`. -/
def QueryTree.succeedsNat {n d : ℕ} (T : QueryTree n d) (f : Grid n d → Grid n d) : ℕ :=
  if f (T.eval f) = T.eval f then 1 else 0

/-- A randomized adaptive query algorithm on `Grid n d`, modeled as a finite probability
distribution over deterministic adaptive query trees. -/
structure RandomizedQueryAlg (n d : ℕ) where
  Coins : Type
  [fintypeCoins : Fintype Coins]
  weight : Coins → ℝ
  weight_nonneg : ∀ c, 0 ≤ weight c
  weight_sum_one : ∑ c, weight c = 1
  tree : Coins → QueryTree n d

attribute [instance] RandomizedQueryAlg.fintypeCoins

/-- Probability that `A` outputs a fixed point of `f`. -/
def RandomizedQueryAlg.successProb {n d : ℕ} (A : RandomizedQueryAlg n d)
    (f : Grid n d → Grid n d) : ℝ :=
  ∑ c : A.Coins, A.weight c * ((A.tree c).succeedsNat f : ℝ)

/-- Expected number of oracle queries made by `A` on input `f`. -/
def RandomizedQueryAlg.expectedQueries {n d : ℕ} (A : RandomizedQueryAlg n d)
    (f : Grid n d → Grid n d) : ℝ :=
  ∑ c : A.Coins, A.weight c * ((A.tree c).queriesUsed f : ℝ)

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

/-! ## Decoupled `(w, L)` Dimension-Tripling Grid-Width Parameters -/

/-- Number of sub-blocks `N = (4 * L + 2) * w + 1` at a tripling step with stripe width `w` and
outer label count `L`. -/
def subBlockCount (w L : ℕ) : ℕ :=
  (4 * L + 2) * w + 1

/-- Sub-level label count `L' = (L + 1) * w + 2` required by the random-jump sublabel chain with
stripe width `w` and outer label count `L`. -/
def subLabelCount (w L : ℕ) : ℕ :=
  (L + 1) * w + 2

/-- Recursive grid width `gridWidth w r L` of the level-`r` hard family (in dimension
`2 * 3 ^ r`) with stripe width `w` and top label count `L`. -/
def gridWidth (w : ℕ) : ℕ → ℕ → ℕ
  | 0, L => w * (L + 1)
  | r + 1, L => subBlockCount w L * gridWidth w r (subLabelCount w L)

/-- Canonical grid width `gridSize w k = gridWidth w k w` at recursion depth `k` (dimension
`2 * 3 ^ k`) when both the stripe width and the top-level label count equal `w`. -/
def gridSize (w k : ℕ) : ℕ :=
  gridWidth w k w

end TruthMines.RandomizedTarskiTripling
