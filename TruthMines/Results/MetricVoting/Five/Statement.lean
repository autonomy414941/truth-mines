module

public import TruthMines.Results.MetricVoting.Statement.Five

/-!
# Five candidates with unrestricted metrics

This is the five-candidate sharpness question in Charikar and Ramakrishnan,
*Metric Distortion Bounds for Randomized Social Choice*, Conjecture 1.
-/

@[expose] public section

namespace TruthMines.MetricVoting.Five

open Finset

/-- No nontrivial segment through this row keeps all the ballot functions affine. -/
def Rigid {V : Type} (P : V → C → ℕ) (x : C → ℝ) : Prop :=
  ∀ y z : C → ℝ, Normalized y → Normalized z →
    (∀ i, y i + z i = 2*x i) →
    (∀ v j, suffix (P v) y j + suffix (P v) z j = 2 * suffix (P v) x j) →
    (∀ v, drop (P v) y + drop (P v) z = 2 * drop (P v) x) → y = z

/-- The intermediate check covers at most five distinct rankings. One specified
singleton is omitted. All the other normalized rigid rows with a unique
zero must pass simultaneously, with a lottery allowed to depend on the omission. -/
def MixedCheck : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (P : V → C → ℕ), Valid P →
    (univ.image P).card ≤ 5 → (∀ i j, i ≠ j → ∃ v, P v i < P v j) →
    ∀ a : C, ∃ p : Lottery C, ∀ x : C → ℝ, Normalized x → Rigid P x →
      (∃! j, x j = 0) → ¬ Single a x →
      ∑ j, p.prob j * (∑ v, (suffix (P v) x j - 0.5316 * drop (P v) x)) ≤ 0

end TruthMines.MetricVoting.Five
