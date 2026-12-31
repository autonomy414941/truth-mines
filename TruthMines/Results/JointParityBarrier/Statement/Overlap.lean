module
public import TruthMines.Results.JointParityBarrier.Statement.Tests

/-! # Joint low-energy sectors

The conditional projection can depend jointly on both labels. No dimension,
locality, rank or factorization assumption is made about this projection.
The bound also applies to the spectral projections of the output tests. -/

@[expose] public section

open scoped Matrix InnerProductSpace
open Finset

namespace TruthMines.Results.JointParityBarrier
noncomputable section

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
local notation "EndE" => E →L[ℂ] E

def test (A : EndE) (b : ℝ) : ℕ → EndE
  | 0 => b • (1 : EndE) + (1 - A)
  | j+1 => -(1 : EndE) + (2 : ℝ) • (test A b j * test A b j)

def growth (δ : ℝ) : ℕ → ℝ
  | 0 => 1 + δ
  | j+1 => 2 * growth δ j ^ 2 - 1

def sectors (H F : Label n → Label n → E →L[ℂ] E) : Prop :=
  ∀ s t, bit s t = 1 → projection (F s t) ∧ Commute (F s t) (H s t)

def mass (F : Label n → Label n → E →L[ℂ] E) (u : E) : ℝ :=
  ∑ s, ∑ t, if bit s t = 1 then ‖F s t u‖^2 else 0

def energy (H F : Label n → Label n → E →L[ℂ] E) (u : E) : ℝ :=
  ∑ s, ∑ t, if bit s t = 1 then ray (H s t) (F s t u) else 0

def moment (H : Label n → Label n → E →L[ℂ] E) (b : ℝ) (j : ℕ) (u : E) : ℝ :=
  ∑ s, ∑ t, if bit s t = 1 then ‖test (H s t) b j u‖^2 else 0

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

end
end TruthMines.Results.JointParityBarrier
