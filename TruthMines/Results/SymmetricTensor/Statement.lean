module

public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.EulerHalfDisk

/-!
# Uniform zero exclusion with one sequence of symmetric powers

Theorem 2 of the accompanying paper. Compare Thorner, IMRN 2025,
Theorem 1.1 and Corollary 1.2 (arXiv:2404.06482v2), and Thorner–Zhao,
arXiv:2601.04189v1, Theorem 1.3.

Use the disk coordinate w = 200 (s - 1). The functions in
'EulerHalfDisk.Represents' are pole-cleared. Only the right open half
of the disk is required to be free of zeros.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.SymmetricTensor

open TruthMines.Core.NumberTheory.Analytic.EulerHalfDisk

/-- Character of the symmetric power on a determinant-one parameter of trace t. -/
def V (t : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => t
  | k+2 => t * V t (k+1) - V t k

variable {ι : Type}

/-- The character of the even power, with the determinant normalized away. -/
def U (a : ι → ℝ) (k : ℕ) (j : ι) : ℝ := V (a j) (2*k)

/-- Squared absolute trace on the first side. -/
def P (m : ℕ) (a : ι → ℝ) (j : ι) : ℝ := V (a j) m ^ 2

/-- Squared absolute trace on the tensor side. For a single symmetric
power use c = 1 and l = 0. -/
def Q (n l : ℕ) (b c : ι → ℝ) (j : ι) : ℝ := V (b j) n ^ 2 * V (c j) l ^ 2

/-- The two original adjoint traces, added. -/
def A (b c : ι → ℝ) (j : ι) := b j ^ 2 + c j ^ 2 - 2

/-- Analytic inputs with a separate growth budget for each of the
many factors in the two families in (4). These budgets are L/(m+1).
All traces use the same nonnegative weights on arbitrary labels. -/
def System (m n l : ℕ) (L : ℝ) (μ : ℝ → ι → ℝ)
    (a b c z : ι → ℝ) (f : ℂ → ℂ) : Prop :=
  (∀ u : ℝ, 0 < u → u ≤ 1 → ∀ j, 0 ≤ μ u j) ∧
  (∀ j, z j ^ 2 ≤ P m a j * Q n l b c j) ∧
  Represents L μ z 0 f ∧
  Companion L μ (Q n l b c) 1 ∧
  (∀ k ≤ 2*m+10, Companion (L / (m+1)) μ (U a k) (if k = 0 then 1 else 0)) ∧
  ∀ k ≤ m+2, Companion (L / (m+1)) μ (A b c * U a k) 0

/-- Uniform for every positive first degree and both nonnegative second
exponents. The conclusion includes the Euler boundary. -/
def Claim.symmetricTensor : Prop :=
  ∀ {ι : Type} {m n l : ℕ} {L : ℝ} {μ : ℝ → ι → ℝ}
    {a b c z : ι → ℝ} {f : ℂ → ℂ}, 1 ≤ m → 1 ≤ L →
    System m n l L μ a b c z f →
    ∀ h : ℝ, 0 ≤ h → h ≤ 1 / (10^18 * L) → f (-(h : ℂ)) ≠ 0

end TruthMines.Results.SymmetricTensor
