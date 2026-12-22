module

public import TruthMines.MetricVoting.TwoLevel.Statement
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

/-- No nontrivial segment through this row keeps all the ballot functions affine. -/
def Rigid {V : Type} (P : V → C → ℕ) (x : C → ℝ) : Prop :=
  ∀ y z : C → ℝ, Normalized y → Normalized z →
    (∀ i, y i + z i = 2*x i) →
    (∀ v j, suffix (P v) y j + suffix (P v) z j = 2 * suffix (P v) x j) →
    (∀ v, drop (P v) y + drop (P v) z = 2 * drop (P v) x) → y = z

def Single (a : C) (x : C → ℝ) : Prop :=
  x a = 0 ∧ ∀ j, j ≠ a → x j = 1/4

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
