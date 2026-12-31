module
public import TruthMines.Results.JointParityBarrier.Statement.Plan

/-! # A joint parity obstruction for normalized Hamiltonians

The labels are two binary masks. Even inner product is the YES relation.
Reference projections may depend on different labels. Their joint conditional
states on the YES pairs need only have sufficient total weight and a small
average cost. The operator lower bound on odd inputs covers the full space.
The factorization imposes no restriction on the degree of a shared site. -/

@[expose] public section

open scoped Matrix InnerProductSpace
open Finset

namespace TruthMines.Results.JointParityBarrier
noncomputable section

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
local notation "EndE" => E →L[ℂ] E

def ray (H : EndE) (v : E) : ℝ := (⟪v, H v⟫_ℂ).re

def projection (P : EndE) : Prop := star P = P ∧ P * P = P

def projectionPair (H : Label n → Label n → E →L[ℂ] E)
    (P Q : Label n → E →L[ℂ] E) : Prop :=
  (∀ s, projection (P s)) ∧ (∀ t, projection (Q t)) ∧
    ∀ s t, bit s t = 1 → Commute (P s) (Q t) ∧
      Commute (P s) (H s t) ∧ Commute (Q t) (H s t)

def sound (H : Label n → Label n → E →L[ℂ] E) (b : ℝ) : Prop :=
  ∀ s t, star (H s t) = H s t ∧
    (∀ v, 0 ≤ ray (H s t) v ∧ ray (H s t) v ≤ ‖v‖^2) ∧
    (bit s t = -1 → ∀ v, b * ‖v‖^2 ≤ ray (H s t) v)

def yesMass (P Q : Label n → E →L[ℂ] E) (u : E) : ℝ :=
  ∑ s, ∑ t, if bit s t = 1 then ‖P s (Q t u)‖^2 else 0

def yesCost (H : Label n → Label n → E →L[ℂ] E)
    (P Q : Label n → E →L[ℂ] E) (u : E) : ℝ :=
  ∑ s, ∑ t, if bit s t = 1 then ray (H s t) (P s (Q t u)) else 0

def Claim.joint : Prop :=
  ∀ (n k : ℕ) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (H : Label n → Label n → E →L[ℂ] E) (P Q : Label n → E →L[ℂ] E) (u : E)
    (c a b q : ℝ), 0 ≤ c → 0 ≤ a → a ≤ b → b ≤ 1 → 0 < q →
    presented H k c → sound H b → projectionPair H P Q → ‖u‖ = 1 →
    q * ((2:ℝ)^n)^2 ≤ yesMass P Q u → yesCost H P Q u ≤ a * yesMass P Q u →
    ∀ j : ℕ, q * (1 + 4^j * (b-a)) ≤ 1 + budget k c j / Real.sqrt (2^n)

end
end TruthMines.Results.JointParityBarrier
