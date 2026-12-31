module
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Transmission
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Local phases for separated signs

A port collects all the free indices carried by one neighbor. The two
distinguished sets of columns need only be separated in the number of
ports, irrespective of the size of each port or the number of reports.
-/

@[expose] public section

open scoped Matrix
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

structure SignedPorts (β : Type) where
  count : ℕ
  label : β → Fin count → ℕ
  d : ℕ
  plus : Finset β
  minus : Finset β

variable {β : Type}

def SignedPorts.changed (A : SignedPorts β) (x y : β) : Finset (Fin A.count) :=
  Finset.univ.filter fun i => A.label x i ≠ A.label y i

def SignedPorts.valid (A : SignedPorts β) : Prop :=
  0 < A.d ∧ ∀ x ∈ A.minus, ∀ y ∈ A.plus, A.d ≤ (A.changed x y).card

def SignedPorts.ignores (A : SignedPorts β) (F : Finset (Fin A.count))
    (f : β → ℂ) : Prop := ∀ x y, (∀ i ∉ F, A.label x i = A.label y i) → f x = f y

def SignedPorts.fits (A : SignedPorts β) (f : β → ℂ) : Prop :=
  (∀ x, ‖f x‖ = 1) ∧ (∀ x ∈ A.plus, f x = 1) ∧ (∀ x ∈ A.minus, f x = -1)

end
end TruthMines.Results.DistributedReadoutBarrier
