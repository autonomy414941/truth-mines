module
public import TruthMines.Results.JointParityBarrier.Statement.Tests
public import TruthMines.Results.JointParityBarrier.Statement.Overlap
public import TruthMines.Results.JointParityBarrier.Statement.Ensemble
public import TruthMines.Results.JointParityBarrier.Statement.Source

/-! Closed statements for the joint parity obstruction. -/

@[expose] public section

open scoped Matrix InnerProductSpace
open Finset

namespace TruthMines.Results.JointParityBarrier
noncomputable section

/-! ## Source -/

def Claim.source : Prop :=
  ∀ (n : ℕ) (s t : Label n),
    (∀ v : Wire n → ℂ, 0 ≤ sourceCost s t v ∧ sourceCost s t v ≤ sizeSq v) ∧
    (bit s t = 1 → ∀ r, sizeSq (idealVector s t r) = 1 ∧
      sourceCost s t (idealVector s t r) = 0) ∧
    (bit s t = -1 → (∀ v, sourceGap * sizeSq v ≤ sourceCost s t v) ∧
      ∃ v, 0 < sizeSq v ∧ sourceCost s t v = sourceGap * sizeSq v)

def Claim.localization : Prop :=
  ∀ (n k w j : ℕ) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (H : Label n → Label n → E →L[ℂ] E) (X : Wire n → E) (c a b : ℝ),
    0 ≤ c → c+2 ≤ 2^w → 0 ≤ a → a ≤ b → b ≤ 1 → normalized H → presented H k c →
    basisEncoding X → totalCost H (encoded X) ≤ a * totalMass (encoded X) →
    8 < 4^(j+1) * (b-a) → 2^(j+2) * (w+2+(j+1)*k) ≤ n →
    ∃ (s t : Label n) (u : E), bit s t = -1 ∧ ‖u‖ = 1 ∧ ray (H s t) u < b

/-! ## Overlap -/

def Claim.square_moment : Prop :=
  ∀ (n k : ℕ) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (H : Label n → Label n → E →L[ℂ] E) (u : E) (c b : ℝ), 0 ≤ c → 0 ≤ b → b ≤ 1 →
    presented H k c → sound H b → ‖u‖ = 1 →
    ∀ j : ℕ, 2 * moment H b j u ≤
      (1 + budget k c (j+1) / Real.sqrt (2^n)) * ((2:ℝ)^n)^2

def Claim.overlap : Prop :=
  ∀ (n k : ℕ) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (H F : Label n → Label n → E →L[ℂ] E) (u : E) (c a b : ℝ),
    0 ≤ c → 0 ≤ a → a ≤ b → b ≤ 1 → presented H k c → sound H b →
    sectors H F → ‖u‖ = 1 → energy H F u ≤ a * mass F u →
    ∀ j : ℕ, (1 + growth (b-a) (j+1)) * mass F u ≤
      (1 + budget k c (j+1) / Real.sqrt (2^n)) * ((2:ℝ)^n)^2

def Claim.decay : Prop :=
  ∀ (n k w j : ℕ) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (H F : Label n → Label n → E →L[ℂ] E) (u : E) (c a b : ℝ),
    0 ≤ c → c + 2 ≤ 2^w → 0 ≤ a → a ≤ b → b ≤ 1 → presented H k c → sound H b →
    sectors H F → ‖u‖ = 1 → energy H F u ≤ a * mass F u →
    2^(j+2) * (w+2+(j+1)*k) ≤ n →
    (1 + (1 + (b-a))^(2^(j+1) : ℕ)) * mass F u ≤ (5/4) * ((2:ℝ)^n)^2

def Claim.linear : Prop :=
  ∀ (n k w j : ℕ) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (H F : Label n → Label n → E →L[ℂ] E) (u : E) (c a b : ℝ),
    0 ≤ c → c + 2 ≤ 2^w → 0 ≤ a → a ≤ b → b ≤ 1 → presented H k c → sound H b →
    sectors H F → ‖u‖ = 1 → energy H F u ≤ a * mass F u →
    ((2:ℝ)^n)^2 ≤ 8 * mass F u → 8 < 4^(j+1) * (b-a) →
    n < 2^(j+2) * (w+2+(j+1)*k)

/-! ## Ensemble -/

def Claim.ensemble : Prop :=
  ∀ (n k : ℕ) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (I J : Type) [Fintype I] [Fintype J]
    (H : Label n → Label n → E →L[ℂ] E) (X : I → E) (Y : Label n → Label n → J → E)
    (c a b : ℝ), 0 ≤ c → 0 ≤ a → a ≤ b → b ≤ 1 → presented H k c → sound H b →
    dominated X Y → (∀ i, ‖X i‖ = 1) → totalCost H Y ≤ a * totalMass Y →
    ∀ j : ℕ, (1 + growth (b-a) (j+1)) * totalMass Y ≤
      (1 + budget k c (j+1) / Real.sqrt (2^n)) * (Fintype.card I * ((2:ℝ)^n)^2)

/-! ## Tests -/

def Claim.joint : Prop :=
  ∀ (n k : ℕ) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (H : Label n → Label n → E →L[ℂ] E) (P Q : Label n → E →L[ℂ] E) (u : E)
    (c a b q : ℝ), 0 ≤ c → 0 ≤ a → a ≤ b → b ≤ 1 → 0 < q →
    presented H k c → sound H b → projectionPair H P Q → ‖u‖ = 1 →
    q * ((2:ℝ)^n)^2 ≤ yesMass P Q u → yesCost H P Q u ≤ a * yesMass P Q u →
    ∀ j : ℕ, q * (1 + 4^j * (b-a)) ≤ 1 + budget k c j / Real.sqrt (2^n)

end
end TruthMines.Results.JointParityBarrier
