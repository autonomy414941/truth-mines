module

public import TruthMines.Results.MetricVoting.Statement.TwoLevel
public import Mathlib.Data.Finset.Image

/-!
# Randomized metric distortion with at most three distinct rankings

The number of candidates, the number of voters of each type, and all
distances are unrestricted. A lottery sees the whole preference profile.
-/

@[expose] public section

namespace TruthMines.MetricVoting.ThreeTypes

open Finset

/-- One lottery for all strict metric realizations and every comparison candidate. -/
def Attainable (D : ℝ) : Prop :=
  ∀ (C V : Type) [Fintype C] [Nonempty C] [Fintype V] [Nonempty V]
    (P : V → C → ℕ), Valid P → (univ.image P).card ≤ 3 →
      ∃ p : Lottery C, ∀ d : MetricSpace (V ⊕ C), Realizes P d →
        ∀ a : C, ∑ j, p.prob j * cost d j ≤ D * cost d a

/-- The version allowing weak consistency and coincident labels. -/
def WeaklyAttainable (D : ℝ) : Prop :=
  ∀ (C V : Type) [Fintype C] [Nonempty C] [Fintype V] [Nonempty V]
    (P : V → C → ℕ), Valid P → (univ.image P).card ≤ 3 →
      ∃ p : Lottery C, ∀ d : PseudoMetricSpace (V ⊕ C),
        (∀ v i j, P v i < P v j → d.dist (.inl v) (.inr i) ≤ d.dist (.inl v) (.inr j)) →
        ∀ a : C, ∑ j, p.prob j * (∑ v, d.dist (.inl v) (.inr j)) ≤
          D * ∑ v, d.dist (.inl v) (.inr a)

/-- For the lower bound require exactly three different rankings, genuine
metrics with strict realizations and equidistant candidates. -/
def Equidistant (D : ℝ) : Prop :=
  ∀ (C V : Type) [Fintype C] [Nonempty C] [Fintype V] [Nonempty V]
    (P : V → C → ℕ), Valid P → (univ.image P).card = 3 →
      ∃ p : Lottery C, ∀ d : MetricSpace (V ⊕ C), Realizes P d →
        (∃ r : ℝ, 0 < r ∧ ∀ i j : C, i ≠ j → d.dist (.inr i) (.inr j) = r) →
        ∀ a : C, ∑ j, p.prob j * cost d j ≤ D * cost d a

end TruthMines.MetricVoting.ThreeTypes
