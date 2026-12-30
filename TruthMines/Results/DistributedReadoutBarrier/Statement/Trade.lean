module
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Optimal

/-!
# Finite optimal sign comparison for every pair of positive strength bounds

Existence of the angular parameters is part of the conclusion.
For an input contribution with at least half the common strength the
extremizers can also be taken as a pair of normalized effects after
a constant shift and division by the total strength.
-/

@[expose] public section

open scoped Matrix Fin.NatCast
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section



open Corner

def Claim.angles_exist : Prop :=
  ∀ (n : ℕ) (A B : ℝ), 0 < A → 0 < B →
    ∃ x θ φ ψ G : ℝ, Balanced n A B x θ φ ψ G ∧
      (A ≤ 2*B → A*(1-x^2) ≤ 2*B*x)

def Claim.trade : Prop :=
  ∀ (n : ℕ) (A B : ℝ), 0 < A → 0 < B →
    ∃ x θ φ ψ G : ℝ, Balanced n A B x θ φ ψ G ∧ realizes n A B x θ G ∧
      (A ≤ 2*B → normalized n A B x G) ∧
      ∀ (α : Type) [Fintype α] [DecidableEq α] (S : ℕ → ColSpace α),
        Monotone S → ∃ U : Op α, ∀ C D X : Op α,
          width C A → advances S (n+2) C → fixed S (n+2) D → bridge S (n+2) X →
          bounded (X+Xᴴ) B →
          pair U (C+D+(X+Xᴴ)) (C+D-(X+Xᴴ)) (A*(1-Real.cos θ))

end
end TruthMines.Results.DistributedReadoutBarrier
