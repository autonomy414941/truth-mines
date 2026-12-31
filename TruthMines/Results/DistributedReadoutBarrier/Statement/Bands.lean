module
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Twist

/-!
# Clock sectors indexed by Hamming weight minus time

In the symmetric basis of one sector, the fraction of excited protected
qubits is u + i h at time i. The two-level rejection gives the coefficients
below. The selected sectors are coupled only at their endpoints by one
line through (a,±b). All other sectors have both endpoints penalized.
For real matrices a bound for real vectors applies to the real and
imaginary parts of any vector separately.
-/

@[expose] public section

open scoped Matrix Fin.NatCast
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

namespace Band

def level (u h : ℝ) (i : ℕ) := u + i*h

def step (l r x y : ℝ) : ℝ := (Real.sqrt (1-l)*x - Real.sqrt r*y)^2 / 2

def chain (d : ℕ) (u h : ℝ) (x : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range d, step (level u h i) (level u h (i+1)) (x i) (x (i+1))

def size (d : ℕ) (x : ℕ → ℝ) := ∑ i ∈ range (d+1), (x i)^2

def border (d : ℕ) (x : ℕ → ℝ) := (x 0)^2 + (x d)^2

variable {α : Type} [Fintype α]

def central (d : ℕ) (u : α → ℝ) (h e : ℝ) : Prop :=
  0 ≤ e ∧ e ≤ 1/2 ∧ ∀ j i, i ≤ d → |level (u j) h i - 1/2| ≤ e

def paired (a b : α → ℝ) (r : ℝ) : Prop :=
  (∑ j, (a j)^2) = 1 ∧ (∑ j, (b j)^2) = 1 ∧
  (∑ j, (a j - b j)^2) ≤ r ∧ r ≤ 1

def penalty (d : ℕ) (a b : α → ℝ) (x : α → ℕ → ℝ) (c : ℝ) : ℝ :=
  ∑ j, ((x j 0 - c * a j)^2 + (x j d + c * b j)^2)

def selected (d t : ℕ) (u : α → ℝ) (h : ℝ) (a b : α → ℝ) (x : α → ℕ → ℝ)
    (c : ℝ) : ℝ :=
  (∑ j, chain d (u j) h (x j)) + 2 * penalty d a b x c / t

end Band

end
end TruthMines.Results.DistributedReadoutBarrier
