module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Log
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Statement: Randomized and Las Vegas Dimension-Tripling Lower Bounds for Tarski Fixed Points
-/

@[expose] public section

namespace TruthMines.Results.RandomizedTarskiTripling

open MeasureTheory

/-- The finite `d`-dimensional grid `[0, n - 1]^d`, equipped with the coordinatewise order. -/
abbrev Grid (n d : ℕ) : Type := Fin d → Fin n

/-- A map `f : Grid n d → Grid n d` is a unique-fixed-point Tarski instance if it is monotone
with respect to the coordinatewise order and admits a unique fixed point. -/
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

/-- An unbounded-horizon deterministic adaptive online query strategy on `Grid n d`. -/
abbrev OnlineStrategy (n d : ℕ) : Type :=
  List (Grid n d × Grid n d) → Grid n d ⊕ Grid n d

/-- Fuel-bounded execution of an `OnlineStrategy` on oracle `f` starting from history `hist`. -/
def OnlineStrategy.runAux {n d : ℕ} (S : OnlineStrategy n d) (f : Grid n d → Grid n d) :
    ℕ → List (Grid n d × Grid n d) → Option (Grid n d × ℕ)
  | 0, hist =>
      match S hist with
      | .inl ans => some (ans, 0)
      | .inr _ => none
  | fuel + 1, hist =>
      match S hist with
      | .inl ans => some (ans, 0)
      | .inr x =>
          match S.runAux f fuel (hist ++ [(x, f x)]) with
          | none => none
          | some (ans, used) => some (ans, 1 + used)

/-- Number of oracle queries issued by `S` on `f` starting from `hist` within `fuel` steps. -/
def OnlineStrategy.stepsAtAux {n d : ℕ} (S : OnlineStrategy n d) (f : Grid n d → Grid n d) :
    ℕ → List (Grid n d × Grid n d) → ℕ
  | 0, _ => 0
  | fuel + 1, hist =>
      match S hist with
      | .inl _ => 0
      | .inr x => 1 + S.stepsAtAux f fuel (hist ++ [(x, f x)])

/-- `S.SucceedsWithin f fuel` holds if `S` halts within `fuel` oracle queries on `f` and outputs a
fixed point of `f`. -/
def OnlineStrategy.SucceedsWithin {n d : ℕ} (S : OnlineStrategy n d)
    (f : Grid n d → Grid n d) (fuel : ℕ) : Prop :=
  ∃ ans used, S.runAux f fuel [] = some (ans, used) ∧ f ans = ans

/-- `S.SucceedsOn f` holds if `S` halts in finitely many queries on `f` and outputs a fixed point
of `f`. -/
def OnlineStrategy.SucceedsOn {n d : ℕ} (S : OnlineStrategy n d)
    (f : Grid n d → Grid n d) : Prop :=
  ∃ fuel, S.SucceedsWithin f fuel

/-- Extended-nonnegative-real total query count of `S` on `f`. -/
noncomputable def OnlineStrategy.queriesUsedENNReal {n d : ℕ}
    (S : OnlineStrategy n d) (f : Grid n d → Grid n d) : ENNReal :=
  ⨆ fuel : ℕ, (S.stepsAtAux f fuel [] : ENNReal)

/-- Master hard-instance existence theorem for finite-distribution randomized Tarski algorithms. -/
def Claim.exists_unique_tarski_hard_instance : Prop :=
  ∀ (k b n d : ℕ), 1 ≤ b → 2 * 3 ^ k ≤ d → gridSize (4 ^ b) k ≤ n →
    ∀ (A : RandomizedQueryAlg n d) (Q : ℝ),
      (∀ f : Grid n d → Grid n d, IsUniqueTarski f → A.expectedQueries f ≤ Q) →
      ∃ f : Grid n d → Grid n d,
        IsUniqueTarski f ∧
          A.successProb f ≤
            (1 / 2 : ℝ) ^ b + ((8 * 24 ^ k : ℝ) * Q) / ((b : ℝ) ^ (k + 2))

/-- Parametric all-`(k, b, δ)` randomized query-complexity lower bound in dimension `d ≥ 2 * 3 ^ k`. -/
def Claim.randomized_tarski_parametric_lower_bound : Prop :=
  ∀ (k b n d : ℕ), 1 ≤ b → 2 * 3 ^ k ≤ d → gridSize (4 ^ b) k ≤ n →
    ∀ (A : RandomizedQueryAlg n d) (δ Q : ℝ),
      (∀ f : Grid n d → Grid n d, IsUniqueTarski f → δ ≤ A.successProb f) →
      (∀ f : Grid n d → Grid n d, IsUniqueTarski f → A.expectedQueries f ≤ Q) →
      (δ - (1 / 2 : ℝ) ^ b) * (((b : ℝ) ^ (k + 2)) / (8 * 24 ^ k : ℝ)) ≤ Q

/-- Cubic `Ω((log n)^3)` randomized query-complexity lower bound in dimension `d ≥ 6`. -/
def Claim.six_dim_randomized_tarski_cubic_lower_bound : Prop :=
  ∀ (n d : ℕ), 6 ≤ d → 2 ^ 23 ≤ n →
    ∀ (A : RandomizedQueryAlg n d) (Q : ℝ),
      (∀ f : Grid n d → Grid n d, IsUniqueTarski f → (1 / 2 : ℝ) ≤ A.successProb f) →
      (∀ f : Grid n d → Grid n d, IsUniqueTarski f → A.expectedQueries f ≤ Q) →
      ((Nat.log 2 n : ℝ) ^ 3) / 3145728 ≤ Q

/-- General dimension-tripling randomized query-complexity lower bound of exponent
`2 + ⌊log₃(d / 2)⌋`. -/
def Claim.randomized_tarski_tripling_lower_bound : Prop :=
  ∀ (n d : ℕ), 2 ≤ d → 2 ^ (6 * (Nat.log 3 (d / 2) + 2) ^ 2) ≤ n →
    ∀ (A : RandomizedQueryAlg n d) (Q : ℝ),
      (∀ f : Grid n d → Grid n d, IsUniqueTarski f → (1 / 2 : ℝ) ≤ A.successProb f) →
      (∀ f : Grid n d → Grid n d, IsUniqueTarski f → A.expectedQueries f ≤ Q) →
      (((Nat.log 2 n : ℝ) / (6 * ((Nat.log 3 (d / 2) + 2 : ℕ) : ℝ) ^ 2)) ^
          (Nat.log 3 (d / 2) + 2)) /
        (32 * (24 : ℝ) ^ (Nat.log 3 (d / 2))) ≤ Q

/-- Master hard-instance theorem for unbounded-horizon measurable randomized Tarski strategies. -/
def Claim.exists_unique_tarski_hard_instance_unbounded_tape.{u} : Prop :=
  ∀ (k b n d : ℕ), 1 ≤ b → 2 * 3 ^ k ≤ d → gridSize (4 ^ b) k ≤ n →
    ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (alg : Ω → OnlineStrategy n d),
      (∀ (hist : List (Grid n d × Grid n d)) (choice : Grid n d ⊕ Grid n d),
        MeasurableSet {ω : Ω | alg ω hist = choice}) →
      ∀ (Q : ℝ), 0 ≤ Q →
        (∀ f : Grid n d → Grid n d, IsUniqueTarski f →
          (∫⁻ ω, (alg ω).queriesUsedENNReal f ∂μ) ≤ ENNReal.ofReal Q) →
        ∃ f : Grid n d → Grid n d,
          IsUniqueTarski f ∧
            μ {ω : Ω | (alg ω).SucceedsOn f} ≤
              ENNReal.ofReal ((1 / 2 : ℝ) ^ b + ((8 * 24 ^ k : ℝ) * Q) / ((b : ℝ) ^ (k + 2)))

/-- Parametric all-`(k, b, δ)` Lebesgue-expected-query lower bound for unbounded-tape randomized
Tarski algorithms. -/
def Claim.las_vegas_unbounded_tape_parametric_lower_bound.{u} : Prop :=
  ∀ (k b n d : ℕ), 1 ≤ b → 2 * 3 ^ k ≤ d → gridSize (4 ^ b) k ≤ n →
    ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (alg : Ω → OnlineStrategy n d),
      (∀ (hist : List (Grid n d × Grid n d)) (choice : Grid n d ⊕ Grid n d),
        MeasurableSet {ω : Ω | alg ω hist = choice}) →
      ∀ (δ Q : ℝ), 0 ≤ Q →
        (∀ f : Grid n d → Grid n d, IsUniqueTarski f →
          ENNReal.ofReal δ ≤ μ {ω : Ω | (alg ω).SucceedsOn f}) →
        (∀ f : Grid n d → Grid n d, IsUniqueTarski f →
          (∫⁻ ω, (alg ω).queriesUsedENNReal f ∂μ) ≤ ENNReal.ofReal Q) →
        (δ - (1 / 2 : ℝ) ^ b) * (((b : ℝ) ^ (k + 2)) / (8 * 24 ^ k : ℝ)) ≤ Q

/-- Cubic `Ω((log n)^3)` Lebesgue-expected-query lower bound in dimension `d ≥ 6` against
unbounded-tape randomized strategies. -/
def Claim.six_dim_las_vegas_unbounded_tape_cubic_lower_bound.{u} : Prop :=
  ∀ (n d : ℕ), 6 ≤ d → 2 ^ 23 ≤ n →
    ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (alg : Ω → OnlineStrategy n d),
      (∀ (hist : List (Grid n d × Grid n d)) (choice : Grid n d ⊕ Grid n d),
        MeasurableSet {ω : Ω | alg ω hist = choice}) →
      ∀ (Q : ℝ),
        (∀ f : Grid n d → Grid n d, IsUniqueTarski f →
          ENNReal.ofReal (1 / 2 : ℝ) ≤ μ {ω : Ω | (alg ω).SucceedsOn f}) →
        (∀ f : Grid n d → Grid n d, IsUniqueTarski f →
          (∫⁻ ω, (alg ω).queriesUsedENNReal f ∂μ) ≤ ENNReal.ofReal Q) →
        ((Nat.log 2 n : ℝ) ^ 3) / 3145728 ≤ Q

/-- Zero-error almost-surely halting Las Vegas cubic lower bound in dimension `d ≥ 6`. -/
def Claim.six_dim_zero_error_las_vegas_cubic_lower_bound.{u} : Prop :=
  ∀ (n d : ℕ), 6 ≤ d → 2 ^ 23 ≤ n →
    ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (alg : Ω → OnlineStrategy n d),
      (∀ (hist : List (Grid n d × Grid n d)) (choice : Grid n d ⊕ Grid n d),
        MeasurableSet {ω : Ω | alg ω hist = choice}) →
      ∀ (Q : ℝ),
        (∀ f : Grid n d → Grid n d, IsUniqueTarski f →
          μ {ω : Ω | (alg ω).SucceedsOn f} = 1) →
        (∀ f : Grid n d → Grid n d, IsUniqueTarski f →
          (∫⁻ ω, (alg ω).queriesUsedENNReal f ∂μ) ≤ ENNReal.ofReal Q) →
        ((Nat.log 2 n : ℝ) ^ 3) / 3145728 ≤ Q

/-- General dimension-tripling Lebesgue-expected-query lower bound of exponent `2 + ⌊log₃(d / 2)⌋`
against unbounded-tape randomized strategies. -/
def Claim.las_vegas_unbounded_tape_tripling_lower_bound.{u} : Prop :=
  ∀ (n d : ℕ), 2 ≤ d → 2 ^ (6 * (Nat.log 3 (d / 2) + 2) ^ 2) ≤ n →
    ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (alg : Ω → OnlineStrategy n d),
      (∀ (hist : List (Grid n d × Grid n d)) (choice : Grid n d ⊕ Grid n d),
        MeasurableSet {ω : Ω | alg ω hist = choice}) →
      ∀ (Q : ℝ),
        (∀ f : Grid n d → Grid n d, IsUniqueTarski f →
          ENNReal.ofReal (1 / 2 : ℝ) ≤ μ {ω : Ω | (alg ω).SucceedsOn f}) →
        (∀ f : Grid n d → Grid n d, IsUniqueTarski f →
          (∫⁻ ω, (alg ω).queriesUsedENNReal f ∂μ) ≤ ENNReal.ofReal Q) →
        (((Nat.log 2 n : ℝ) / (6 * ((Nat.log 3 (d / 2) + 2 : ℕ) : ℝ) ^ 2)) ^
            (Nat.log 3 (d / 2) + 2)) /
          (32 * (24 : ℝ) ^ (Nat.log 3 (d / 2))) ≤ Q

/-- Zero-error almost-surely halting Las Vegas dimension-tripling lower bound of exponent
`2 + ⌊log₃(d / 2)⌋`. -/
def Claim.zero_error_las_vegas_tripling_lower_bound.{u} : Prop :=
  ∀ (n d : ℕ), 2 ≤ d → 2 ^ (6 * (Nat.log 3 (d / 2) + 2) ^ 2) ≤ n →
    ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (alg : Ω → OnlineStrategy n d),
      (∀ (hist : List (Grid n d × Grid n d)) (choice : Grid n d ⊕ Grid n d),
        MeasurableSet {ω : Ω | alg ω hist = choice}) →
      ∀ (Q : ℝ),
        (∀ f : Grid n d → Grid n d, IsUniqueTarski f →
          μ {ω : Ω | (alg ω).SucceedsOn f} = 1) →
        (∀ f : Grid n d → Grid n d, IsUniqueTarski f →
          (∫⁻ ω, (alg ω).queriesUsedENNReal f ∂μ) ≤ ENNReal.ofReal Q) →
        (((Nat.log 2 n : ℝ) / (6 * ((Nat.log 3 (d / 2) + 2 : ℕ) : ℝ) ^ 2)) ^
            (Nat.log 3 (d / 2) + 2)) /
          (32 * (24 : ℝ) ^ (Nat.log 3 (d / 2))) ≤ Q

end TruthMines.Results.RandomizedTarskiTripling
