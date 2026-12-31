module
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Boundary

/-!
# The folded subset clock

A chain starts and ends at a single clock vertex, with a unitary
identification J of the final data. The ground sector of the input
penalty B lies in the negative space of J. Walk coefficients are
determined by level masses p, which may decrease from the arcsine
distribution by a factor z. The comparison holds on each chain.
The subset version averages over every order of the d transitions.
-/

@[expose] public section

open scoped Matrix Fin.NatCast
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

namespace Clock

def a : ℕ → ℝ
  | 0 => 1
  | n+1 => (2*(n:ℝ)+1) / (2*n+2) * a n

def arcsine (d t : ℕ) : ℝ := a t * a (d-t)

def weights (d : ℕ) (z : ℝ) (p : ℕ → ℝ) : Prop :=
  1 ≤ z ∧ ∀ t ≤ d, arcsine d t ≤ z * p t ∧ p t ≤ arcsine d t

def resistance (d : ℕ) (p : ℕ → ℝ) (t : ℕ) : ℝ :=
  (d:ℝ)/((d-t : ℕ)*p t) + (d:ℝ)/(((t:ℝ)+1)*p (t+1))

variable {α : Type} [Fintype α]

def mass (d : ℕ) (p : ℕ → ℝ) (x : ℕ → α → ℂ) : ℝ :=
  ∑ t ∈ range d, p t * vectorNormSq (x t)

def walk (d : ℕ) (p : ℕ → ℝ) (x : ℕ → α → ℂ) : ℝ :=
  ∑ t ∈ range d, vectorNormSq (x (t+1) - x t) / resistance d p t

def cost (d : ℕ) (p : ℕ → ℝ) (B : Op α) (x : ℕ → α → ℂ) : ℝ :=
  (p 0 * vectorNormSq (B *ᵥ x 0) + walk d p x) / 3

end Clock

end
end TruthMines.Results.DistributedReadoutBarrier
