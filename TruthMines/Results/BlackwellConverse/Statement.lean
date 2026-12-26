module

public import TruthMines.Core.InformationTheory.BinaryMultiplyingChannel
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# Statement: Exponential converse and separation from the Hekstra–Willems bound

Specification for `blackwell_exponential_converse`, `symmetricCapacity_le`,
and `symmetricCapacity_lt_hwParallelBound`.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC

open Finset Real
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

/-- Equal rates in the closure, permitting arbitrarily large block lengths.
The two finite message sets are independent and uniform. -/
def SymmetricAchievable (r : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n a b : ℕ, N ≤ n ∧ 0 < a ∧ 0 < b ∧
    (r - ε) * n * log 2 ≤ log a ∧ (r - ε) * n * log 2 ≤ log b ∧
    ∃ (f : Fin a → Fin b → Fin b) (g : Fin a → Fin b → Fin a),
      Talk n f g ∧ error f g ≤ ε

def symmetricCapacity : ℝ := sSup {r | SymmetricAchievable r}

namespace Parallel

def bits (x : ℝ) : ℝ := binEntropy x / log 2

def crossover (x y : ℝ) : ℝ := x * (1 - y) / ((1 - x) * y + x * (1 - y))

/-- Minimum of the two augmented and two ordinary directional ceilings. -/
def value {k : ℕ} (w a b : Fin k → ℝ) : ℝ :=
  let p i := crossover (a i) (b i)
  let r := ∑ i, w i * (b i * bits (a i) + (1 - b i) *
    (bits ((1 - a i) * (1 - p i)) - (1 - a i) * bits (p i)))
  let s := ∑ i, w i * (a i * bits (b i) + (1 - a i) *
    (bits ((1 - b i) * p i) - (1 - b i) * bits (p i)))
  let A := ∑ i, w i * a i
  let B := ∑ i, w i * b i
  let C := ∑ i, w i * (a i * b i)
  min (min r (B * bits (C/B))) (min s (A * bits (C/A)))

def values : Set ℝ :=
  {z | ∃ (k : ℕ) (w a b : Fin k → ℝ), (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
    (∀ i, 0 ≤ a i ∧ a i ≤ 1) ∧ (∀ i, 0 ≤ b i ∧ b i ≤ 1) ∧ z = value w a b}

end Parallel

/-- The equal-rate adaptive parallel-channel bound in bits per use. -/
def hwParallelBound : ℝ := sSup Parallel.values

end TruthMines.BMC

namespace TruthMines.Results.BlackwellConverse

open Real TruthMines.BMC
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

/-- If the sum of the two rates is at least `2 * (0.639083 + γ)` bits per
use, the probability of joint success is at most `exp (-n * γ² / 1024)`. -/
def Claim.blackwell_exponential_converse : Prop :=
  ∀ {A B : Type} [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] {n : ℕ} {f : A → B → B} {g : A → B → A},
    Talk n f g → ∀ {γ : ℝ}, 0 ≤ γ → γ ≤ 1 →
    2 * (0.639083 + γ) * n * log 2 ≤
      log (Fintype.card A) + log (Fintype.card B) →
    1 - error f g ≤ exp (-(n : ℝ) * γ^2 / 1024)

/-- Blackwell's symmetric capacity is at most 0.639083 bits per use. -/
def Claim.symmetricCapacity_le : Prop :=
  symmetricCapacity ≤ 0.639083

/-- The adaptive parallel-channel bound is not tight for Blackwell's channel. -/
def Claim.symmetricCapacity_lt_hwParallelBound : Prop :=
  symmetricCapacity < hwParallelBound

end TruthMines.Results.BlackwellConverse
