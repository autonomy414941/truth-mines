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

end
end TruthMines.Results.JointParityBarrier
