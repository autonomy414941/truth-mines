module
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Roots

/-!
# A unitary interpolation theorem for hidden quantum information

The negative subspace can be enlarged by errors on a set of ports. As
long as at most q ports are used it is still orthogonal to the positive
subspace. A single unitary realizes the sign, with a close realization
commuting with each test that uses at most one of the ports. Neither
the tests nor the enlarged subspaces need commute with one another.
-/

@[expose] public section

open scoped Matrix Fin.NatCast
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section



abbrev ColSpace (β : Type) := Submodule ℂ (β → ℂ)

structure Hidden (β : Type) where
  ports : ℕ
  q : ℕ
  enlarged : Finset (Fin ports) → ColSpace β
  positive : ColSpace β

variable {β : Type} [Fintype β] [DecidableEq β]

def Hidden.valid (C : Hidden β) : Prop :=
  0 < C.q ∧ Monotone C.enlarged ∧
    ∀ F : Finset (Fin C.ports), F.card ≤ C.q → ∀ x ∈ C.positive, ∀ y ∈ C.enlarged F, star x ⬝ᵥ y = 0

def preserves (A : Op β) (S : ColSpace β) : Prop :=
  ∀ x ∈ S, A *ᵥ x ∈ S

/-- The boundary test is allowed to touch F and all spectator systems. -/
def Hidden.access (C : Hidden β) (F : Finset (Fin C.ports)) (A : Op β) : Prop :=
  A.IsHermitian ∧ ∀ S, F ⊆ S → S.card ≤ C.q → preserves A (C.enlarged S)

def Hidden.solution (C : Hidden β) (F : Finset (Fin C.ports)) (U : Op β) : Prop :=
  Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
    (∀ x ∈ C.positive, U *ᵥ x = x) ∧ (∀ y ∈ C.enlarged ∅, U *ᵥ y = -y) ∧
    ∀ A, C.access F A → A * U = U * A

def chord (q : ℕ) : ℝ := ‖Complex.exp ((Real.pi / (2*q) : ℝ) * Complex.I) - 1‖

def Claim.interlace : Prop :=
  ∀ (β : Type) [Fintype β] [DecidableEq β] (C : Hidden β), C.valid →
    chord C.q ≤ Real.pi / (2 * C.q) ∧
    ∃ U : Op β, C.solution ∅ U ∧
      ∀ F : Finset (Fin C.ports), F.card ≤ 1 → ∃ V : Op β,
        C.solution F V ∧ ∀ x, vectorNormSq (U *ᵥ x - V *ᵥ x) ≤
          chord C.q ^ 2 * vectorNormSq x

end
end TruthMines.Results.DistributedReadoutBarrier
