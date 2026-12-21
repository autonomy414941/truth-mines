module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.ComplexTimeModel
public import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! # Target for reconstruction of bounded time-ordered functions on lattice samples

The domain of uniqueness is the right poly-half-plane, not all complex tuples.
No matching with zero time gaps is required: the boundary at zero is the
transfer-support projection, which need not be the identity.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick

open ComplexTime
open scoped BigOperators

/-- Gap variables, one per insertion, take their values independently. -/
def tube (D : Set ℂ) (n : ℕ) : Set (Fin n → ℂ) := {z | ∀ i, z i ∈ D}

/-- A full lattice sample: every time difference is strictly positive; empty
words are included. This does not identify boundary contact terms. -/
def sample {n : ℕ} (d : Fin n → ℕ) (i : Fin n) : ℂ := ((d i + 1 : ℕ) : ℂ)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
local notation "Op" => H →L[ℂ] H

/-- Ordered fields interleaved with the given evolution; the gap list is not sorted or commuted. -/
def wordVector {D : Type*} (S : D → H → H) (Ω : H) :
    (n : ℕ) → (Fin n → Op) → (Fin n → D) → H
  | 0, _, _ => Ω
  | n+1, A, z => S (z 0) (A 0 (wordVector S Ω n (fun i => A i.succ) (fun i => z i.succ)))

/-- Matching and analytic growth are on their actual domains only. -/
def IsInterpolation {n : ℕ} (c : (Fin n → ℕ) → ℂ) (F : (Fin n → ℂ) → ℂ) : Prop :=
  DifferentiableOn ℂ F (tube openHalf n) ∧
  (∃ M : ℝ, ∀ z ∈ tube openHalf n, ‖F z‖ ≤ M) ∧
  ∀ d, F (sample d) = c d

/-- Existence and *uniqueness on the open tube*, with actual supported real-time
boundary and arbitrary bounded insertions. The samples are ordinary integer
powers of the supplied transfer T, not values defined by the desired continuation. -/
def HasOrderedWickCalculus [CompleteSpace H] (T : Op) : Prop :=
  ∃ B : ℂ → Op, IsSupportedHolomorphicSemigroup B ∧
    (∀ (n : ℕ), B ((n+1 : ℕ) : ℂ) = T^(n+1)) ∧
    (∀ x : H, B 0 x = 0 ↔ T x = 0) ∧
    ∀ (n : ℕ) (A : Fin n → Op) (Ω : H),
      let F := fun z => inner ℂ Ω (wordVector (fun t => B t) Ω n A z)
      let c := fun d => inner ℂ Ω (wordVector (fun (k : ℕ) x => (T^(k+1)) x) Ω n A d)
      IsInterpolation c F ∧ ContinuousOn F (tube closedHalf n) ∧
        (∀ z ∈ tube closedHalf n, ‖F z‖ ≤ ‖Ω‖^2 * ∏ i, ‖A i‖) ∧
        ∀ G, IsInterpolation c G → Set.EqOn G F (tube openHalf n)

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick
