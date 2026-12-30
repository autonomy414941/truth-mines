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

def Claim.distance_barrier : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (d r m : ℕ) (H : ℕ → Fin m → Op α)
    (ends : Fin m → Finset ℕ), 1 < d → codedGraph d r H ends →
    ∃ U : Op α, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      (∀ i v, |energy (H r i) (U *ᵥ v) - energy (H 0 i) v| ≤ decay d * vectorNormSq v) ∧
      ∀ (p : Fin m → ℝ), (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
        ∀ v, |energy (program (H r) p) (U *ᵥ v) - energy (program (H 0) p) v| ≤
          decay d * vectorNormSq v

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

open ParityCycle

/-- Ideal amplification from 1/n to 1/2, with a physical loss tending
to zero in the distance, at arbitrary matched positive amplitudes. -/
def Claim.coded_cycle : Prop :=
  ∀ (n l : ℕ) [NeZero n], 0 < l → n = 2*l+1 →
    (∀ (r x : Bits n), reports l (paths l r) x = paths l (residual r x)) ∧
    (∃ u, vectorNormSq u = 1 ∧ energy (input (0 : Bits n)) u = 0 ∧
      energy (input (oneSign n)) u = 1/(n:ℝ) ∧ energy (ideal l (0 : Bits n)) u = 0) ∧
    (∀ v, 0 ≤ energy (input (0 : Bits n)) v ∧ 0 ≤ energy (ideal l (0 : Bits n)) v ∧
      (1/(n:ℝ))*vectorNormSq v ≤ energy (input (oneSign n)) v ∧
      energy (ideal l (oneSign n)) v = vectorNormSq v / 2) ∧
    ∀ (α : Type) [Fintype α] [DecidableEq α] (d m : ℕ)
      (F : Word n → Fin m → Op α) (ends : Fin m → Finset ℕ),
      1 < d → codedPaths d F ends →
      ∃ U : Op α, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
        (∀ i v, |energy (F (paths l (oneSign n)) i) (U *ᵥ v) -
          energy (F (paths l (0 : Bits n)) i) v| ≤ decay d * vectorNormSq v) ∧
        ∀ (p : Fin m → ℝ), (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
          ∀ v, |energy (program (F (paths l (oneSign n))) p) (U *ᵥ v) -
            energy (program (F (paths l (0 : Bits n))) p) v| ≤ decay d * vectorNormSq v

end
end TruthMines.Results.DistributedReadoutBarrier
