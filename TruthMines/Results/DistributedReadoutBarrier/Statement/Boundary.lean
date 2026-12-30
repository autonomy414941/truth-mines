module
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Quadratic

/-!
# Local verification of a pinned protected state

There are no Bell links or circuit assumptions here. A fixed verifier
can inspect the entire workspace but only a small part of a protected
register in a term. One or more input terms pin its logical value. The
same bound holds even if the physical minimizers leave the code.
-/

@[expose] public section

open scoped Matrix Fin.NatCast
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section



variable {α : Type} [Fintype α] [DecidableEq α]

/-- A common Hermitian part on the spectators plus an operator on
the two hidden sectors. The sign in the second sector changes. -/
def Hidden.pin (C : Hidden α) (G H : Op α) : Prop :=
  ∃ (k : ℕ) (X Y : Matrix α (Fin k) ℂ) (D : Op (Fin k)) (A : Op α),
    C.access ∅ A ∧ D.IsHermitian ∧
    (∀ v, X *ᵥ v ∈ C.positive) ∧ (∀ v, Y *ᵥ v ∈ C.enlarged ∅) ∧
    G = A + (X + Y) * D * (X + Y)ᴴ ∧ H = A + (X - Y) * D * (X - Y)ᴴ

def Hidden.probe (C : Hidden α) (G : Op α) : Prop :=
  effect G ∧ ∃ F : Finset (Fin C.ports), F.card ≤ 1 ∧ C.access F G

def Hidden.verifier {m : ℕ} (C : Hidden α) (Y N : Fin m → Op α)
    (checks : Finset (Fin m)) : Prop :=
  ∀ i, if i ∈ checks then Y i = N i ∧ C.probe (Y i) else C.pin (Y i) (N i)

def Claim.boundary : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (m : ℕ) (C : Hidden α)
    (Y N : Fin m → Op α) (checks : Finset (Fin m)),
    C.valid → C.verifier Y N checks →
    ∀ p : Fin m → ℝ, (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
      let e := (∑ i ∈ checks, p i) * chord C.q ^ 2
      e ≤ (Real.pi/(2*C.q))^2 ∧
      transfer (program Y p) (program N p) e ∧ transfer (program N p) (program Y p) e

end
end TruthMines.Results.DistributedReadoutBarrier
