module
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Bands

/-!
# A sign change across d propagation steps

The common propagation operator can advance by only one step of
an increasing family. The two instances differ by a coupling between
the first and last layer. The common diagonal part can be arbitrarily
large. The bound also follows directly from vanishing mixed moments,
with no flag among the given data in that version.
-/

@[expose] public section

open scoped Matrix Fin.NatCast
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section



namespace Corner

def angles (d : ℕ) (A B x θ φ ψ : ℝ) : Prop :=
  2 ≤ d ∧ 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ x ∧ x ≤ 1 ∧
  ((d:ℝ)-2)*θ + 2*φ + ψ = Real.pi ∧
  1-Real.cos φ = x*(1-Real.cos θ) ∧
  B*(1-Real.cos ψ) ≤ A*(1-x^2)*(1-Real.cos θ)

variable {α : Type} [Fintype α]

def width (C : Op α) (A : ℝ) : Prop :=
  C.IsHermitian ∧ ∃ c : ℝ, ∀ v,
    |energy C v - c * vectorNormSq v| ≤ A * vectorNormSq v

def bounded (K : Op α) (B : ℝ) : Prop :=
  ∀ v, |energy K v| ≤ B * vectorNormSq v

def advances (S : ℕ → ColSpace α) (d : ℕ) (C : Op α) : Prop :=
  ∀ i, i+1 < d → ∀ v ∈ S i, C *ᵥ v ∈ S (i+1)

def fixed (S : ℕ → ColSpace α) (d : ℕ) (D : Op α) : Prop :=
  D.IsHermitian ∧ ∀ i < d, preserves D (S i)

def bridge (S : ℕ → ColSpace α) (d : ℕ) (X : Op α) : Prop :=
  (∀ v, X *ᵥ v ∈ S 0) ∧ ∀ v ∈ S (d-1), X *ᵥ v = 0

def pair [DecidableEq α] (U G H : Op α) (e : ℝ) : Prop :=
  Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
  twoPhases U Uᴴ G H e ∧ twoPhases U Uᴴ H G e ∧
  transfer G H e ∧ transfer H G e

end Corner

open Corner

def Claim.corner : Prop :=
  ∀ d : ℕ, ∀ A B x θ φ ψ : ℝ, angles d A B x θ φ ψ →
    ∀ (α : Type) [Fintype α] [DecidableEq α] (S : ℕ → ColSpace α),
      Monotone S → ∃ U : Op α, ∀ C D X : Op α,
        width C A → advances S d C → fixed S d D → bridge S d X →
        (ψ = 0 ∨ bounded (X+Xᴴ) B) →
        pair U (C+D+(X+Xᴴ)) (C+D-(X+Xᴴ)) (A*(1-Real.cos θ))

def Claim.moment_corner : Prop :=
  ∀ d : ℕ, ∀ A B x θ φ ψ : ℝ, angles d A B x θ φ ψ →
    ∀ (α : Type) [Fintype α] [DecidableEq α] (C X : Op α),
      width C A → (∀ j < d, X * C^j * X = 0) →
      (ψ = 0 ∨ bounded (X+Xᴴ) B) →
      ∃ U : Op α, pair U (C+(X+Xᴴ)) (C-(X+Xᴴ)) (A*(1-Real.cos θ))

def Claim.distant_sign : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ (α : Type) [Fintype α] [DecidableEq α] (C X : Op α) (w : ℝ),
    0 ≤ w → width C (w/2) → (∀ j < d, X * C^j * X = 0) →
      ∃ U : Op α, pair U (C+(X+Xᴴ)) (C-(X+Xᴴ)) (w * Band.gap d)

end
end TruthMines.Results.DistributedReadoutBarrier
