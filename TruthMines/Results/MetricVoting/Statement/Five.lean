module

public import TruthMines.Results.MetricVoting.Statement.TwoLevel
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Five candidates with unrestricted metrics

This is the five-candidate sharpness question in Charikar and Ramakrishnan,
*Metric Distortion Bounds for Randomized Social Choice*, Conjecture 1.
-/

@[expose] public section

namespace TruthMines.MetricVoting.Five

open Finset

abbrev C := TwoLevel.Names 2

def Attainable (D : ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (P : V → C → ℕ), Valid P →
    ∃ p : Lottery C, ∀ d : MetricSpace (V ⊕ C), Realizes P d →
      ∀ a : C, ∑ j, p.prob j * cost d j ≤ D * cost d a

def WeaklyAttainable (D : ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (P : V → C → ℕ), Valid P →
    ∃ p : Lottery C, ∀ d : PseudoMetricSpace (V ⊕ C),
      (∀ v i j, P v i < P v j → d.dist (.inl v) (.inr i) ≤ d.dist (.inl v) (.inr j)) →
      ∀ a : C, ∑ j, p.prob j * (∑ v, d.dist (.inl v) (.inr j)) ≤
        D * ∑ v, d.dist (.inl v) (.inr a)

noncomputable def suffix (r : C → ℕ) (x : C → ℝ) (j : C) : ℝ :=
  (univ.filter fun k => r j ≤ r k).inf'
    ⟨j,mem_filter.mpr ⟨mem_univ _,le_rfl⟩⟩ x

noncomputable def drop (r : C → ℕ) (x : C → ℝ) : ℝ :=
  univ.sup' univ_nonempty fun j => x j - suffix r x j

def Normalized (x : C → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ (∃ i, x i = 0) ∧ ∑ i, x i = 1

def Single (a : C) (x : C → ℝ) : Prop :=
  x a = 0 ∧ ∀ j, j ≠ a → x j = 1/4

end TruthMines.MetricVoting.Five
