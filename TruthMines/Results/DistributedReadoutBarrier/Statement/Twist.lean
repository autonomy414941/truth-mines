module
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Fold

/-!
# Sharp inequality for a chain with an endpoint penalty

Adding t equal steps to connect the last vector to the negative of the
first one gives the gap of an antiperiodic cycle of length d+t.
-/

@[expose] public section

open scoped Matrix Fin.NatCast
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section



namespace Band

def gap (n : ℕ) : ℝ := (1 - Real.cos (Real.pi / n)) / 2

variable {α : Type} [Fintype α]

def mass (d : ℕ) (x : ℕ → α → ℂ) := ∑ i ∈ range (d+1), vectorNormSq (x i)

def grad (d : ℕ) (x : ℕ → α → ℂ) :=
  (∑ i ∈ range d, vectorNormSq (x (i+1) - x i)) / 4

def ends (d : ℕ) (x : ℕ → α → ℂ) := vectorNormSq (x 0) + vectorNormSq (x d)

end Band

def Claim.twist : Prop :=
  ∀ d t : ℕ, 0 < d → 0 < t → ∀ (α : Type) [Fintype α] (x : ℕ → α → ℂ),
    Band.gap (d+t) * Band.mass d x ≤ Band.grad d x +
      vectorNormSq (x 0 + x d) / (4*(t:ℝ))

end
end TruthMines.Results.DistributedReadoutBarrier
