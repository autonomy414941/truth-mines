module
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Encoded
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Cycle

/-!
# Inverse-distance obstruction for two-player checks

There is no cost estimate among the hypotheses. Each propagation test
constrains at most one sender at each changed player. Only two players
can be involved in the same term. Distance counts distinct sending
players, allowing a sender to participate in several report blocks.
-/

@[expose] public section

open scoped Matrix
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- At most one checked neighbor. The free boundary is common to the
two programs, invariant under diagonal operations on untested inputs
and returns. No comparison of the two physical terms is assumed. -/
def CodedMeter.localParent (M : CodedMeter α β) (G H : Op α) : Prop :=
  G.IsHermitian ∧ G * G = G ∧ H.IsHermitian ∧ H * H = H ∧
  ∃ (F : Finset (Fin M.ports)) (K : (β → ℂ) → Prop)
    (ρ : ℂ) (z : Fin M.symbols → ℂ),
    F.card ≤ 1 ∧ ρ ≠ 0 ∧ (∑ y, star (z y) * z y) = 1 ∧
    (∀ f, M.system.ports.ignores F f → ∀ x, K x → K (Matrix.diagonal f *ᵥ x)) ∧
    (∀ v, G *ᵥ v = 0 ↔ ∃ x, K x ∧ v = M.system.dress ρ z false *ᵥ x) ∧
    (∀ v, H *ᵥ v = 0 ↔ ∃ x, K x ∧ v = M.system.dress ρ z true *ᵥ x)

def codedGraph {m : ℕ} (d r : ℕ) (H : ℕ → Fin m → Op α)
    (ends : Fin m → Finset ℕ) : Prop :=
  (∀ a, (ends a).card ≤ 2) ∧ ∀ j < r,
    ∃ (β : Type) (_ : Fintype β) (_ : DecidableEq β) (M : CodedMeter α β),
      d ≤ M.d ∧ M.valid ∧ ∀ a,
        (j ∈ ends a ∧ M.localParent (H j a) (H (j+1) a)) ∨
        (H j a = H (j+1) a ∧ M.system.passive (H j a))

def decay (d : ℕ) : ℝ := 2 * (Real.sqrt 2 * (Real.pi / d))

/-- A single sign-row realization per path, allowing relays, earlier
circuits and auxiliary players. Each path has its own player. -/
def codedPaths {n m : ℕ} [NeZero n] (d : ℕ)
    (F : ParityCycle.Word n → Fin m → Op α) (ends : Fin m → Finset ℕ) : Prop :=
  (∀ a, (ends a).card ≤ 2) ∧
  ∀ (y z : ParityCycle.Word n) (i : Fin n) (b : Bool),
    y (i,b) = 0 → z (i,b) = 1 → (∀ p, p ≠ (i,b) → y p = z p) →
    ∃ (β : Type) (_ : Fintype β) (_ : DecidableEq β) (M : CodedMeter α β),
      d ≤ M.d ∧ M.valid ∧ ∀ a,
        (i.val ∈ ends a ∧ M.localParent (F y a) (F z a)) ∨
        (F y a = F z a ∧ M.system.passive (F y a))

end
end TruthMines.Results.DistributedReadoutBarrier
