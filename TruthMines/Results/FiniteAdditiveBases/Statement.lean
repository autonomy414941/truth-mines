module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Definitions and Claims for Finite Additive 2-Basis Fourier Certificate Reduction

Defines the finite additive 2-basis coverage predicate `Covers`, doubled-diagonal representation
counts `reps`, nonnegative surplus measure `surplus`, Fourier grid roots `root` and angles
`angle`, basis/surplus moments `μ`/`ν`, quadratic model `model`, error budget `δ`, shift `shift`,
and trigonometric polynomial test functionals `test`/`evaluate`/`charge`, together with the nine
Lean-to-certificate bridge claims.
-/

@[expose] public noncomputable section

open Finset Complex
open scoped Real

namespace TruthMines.Results.FiniteAdditiveBases

def Covers (A : Finset ℕ) (M : ℕ) : Prop :=
  ∀ s < M, ∃ a ∈ A, ∃ b ∈ A, a + b = s

def count {α : Type} (B : Finset α) (f : α → ℕ) (s : ℕ) : ℕ :=
  (B.filter fun x => f x = s).card

def reps (A : Finset ℕ) (s : ℕ) : ℕ :=
  count (A ×ˢ A) (fun p => p.1 + p.2) s + count A (fun a => a + a) s

def surplus (A : Finset ℕ) (M : ℕ) (l : ℝ) (s : ℕ) : ℝ :=
  (reps A s : ℝ) / A.card ^ 2 - if s < M then l / M else 0

def root (M j : ℕ) : ℂ :=
  exp (((j : ℝ) * π / M : ℝ) * I)

def angle (M s : ℕ) : ℝ := s * π / M

def δ : ℝ := 41 / 1000000000

def τ : ℝ := 63661977236758 / 100000000000000

def shift (l : ℝ) (j : ℕ) : ℝ := if Even j then 0 else l * τ / j

def μ (A : Finset ℕ) (M j : ℕ) : ℂ := (∑ a ∈ A, root M j ^ a) / A.card

def ν (A : Finset ℕ) (M : ℕ) (l : ℝ) (j : ℕ) : ℂ :=
  ∑ s ∈ range (2 * M), (surplus A M l s : ℂ) * root M j ^ s

def model (z : ℂ) (d : ℝ) : ℂ := z ^ 2 - d * I

def test (c : ℝ) (a b : ℕ → ℝ) (θ : ℝ) : ℝ :=
  c + ∑ j ∈ Icc 1 12, (a j * Real.cos (j * θ) + b j * Real.sin (j * θ))

def evaluate (c : ℝ) (a b : ℕ → ℝ) (m : ℝ) (z : ℕ → ℂ) : ℝ :=
  c * m + ∑ j ∈ Icc 1 12, (a j * (z j).re + b j * (z j).im)

def charge (c : ℝ) (a b : ℕ → ℝ) : ℝ :=
  δ * (|c| + ∑ j ∈ Icc 1 12, (|a j| + |b j|))

/-- Nonnegativity of the doubled-diagonal surplus measure. -/
def Claim.surplus_nonneg : Prop :=
  ∀ {A : Finset ℕ} {M : ℕ} {l : ℝ}, Covers A M → 0 < A.card →
    l * A.card ^ 2 ≤ 2 * (M : ℝ) → ∀ s : ℕ, 0 ≤ surplus A M l s

/-- Vanishing of the surplus above `M` for restricted bases (`2 * a < M`). -/
def Claim.surplus_restricted : Prop :=
  ∀ {A : Finset ℕ} {M s : ℕ} {l : ℝ}, (∀ a ∈ A, 2 * a < M) → M ≤ s →
    surplus A M l s = 0

/-- Unit norm bound for the basis Fourier moments `μ`. -/
def Claim.norm_μ : Prop :=
  ∀ {A : Finset ℕ}, 0 < A.card → ∀ (M j : ℕ), ‖μ A M j‖ ≤ 1

/-- Total-mass bound for the surplus Fourier moments `ν`. -/
def Claim.norm_ν : Prop :=
  ∀ {A : Finset ℕ} {M : ℕ} {l : ℝ}, (∀ a ∈ A, a < M) → 0 < A.card → 0 < M →
    Covers A M → l * A.card ^ 2 ≤ 2 * (M : ℝ) → ∀ j : ℕ,
    ‖ν A M l j‖ ≤ 1 - l + 1 / A.card

/-- Uniform `δ`-approximation of the first twelve surplus moments by `model (μ A M j) (shift l j)`. -/
def Claim.approximation : Prop :=
  ∀ {A : Finset ℕ} {M j : ℕ} {l : ℝ}, (∀ a ∈ A, a < M) → 25000000 ≤ A.card →
    l * A.card ^ 2 ≤ 2 * (M : ℝ) → 7 / 10 ≤ l → l ≤ 1 → 0 < j → j ≤ 12 →
    ‖ν A M l j - model (μ A M j) (shift l j)‖ ≤ δ

/-- Norm bound on the quadratic moment model for `1 ≤ j ≤ 12`. -/
def Claim.model_bound : Prop :=
  ∀ {A : Finset ℕ} {M j : ℕ} {l : ℝ}, (∀ a ∈ A, a < M) → Covers A M → 25000000 ≤ A.card →
    l * A.card ^ 2 ≤ 2 * (M : ℝ) → 7 / 10 ≤ l → l ≤ 1 → 0 < j → j ≤ 12 →
    ‖model (μ A M j) (shift l j)‖ ≤ 1 - l + 2 * δ

/-- The nonnegative scalar generators used by both certificate checkers,
including their explicit error allowances. -/
def Claim.scalar_tests : Prop :=
  ∀ {z : ℂ} {d r : ℝ}, 0 ≤ d → r ≤ 1 →
    ‖model z d‖ ≤ r + 2 * δ → ∀ p : ℝ,
    0 ≤ r + d - z.re ^ 2 - z.im ^ 2 + 2 * δ ∧
    0 ≤ r ^ 2 + p ^ 2 - d ^ 2 - 2 * p * (z.re ^ 2 + z.im ^ 2) +
      4 * d * z.re * z.im + 5 * δ

/-- Positivity of nonnegative trigonometric tests evaluated on the basis moments `μ`. -/
def Claim.basis_test : Prop :=
  ∀ {A : Finset ℕ} {M : ℕ} {c : ℝ} {a b : ℕ → ℝ}, 0 < A.card →
    (∀ s ∈ A, 0 ≤ test c a b (angle M s)) →
    0 ≤ evaluate c a b 1 (μ A M)

/-- Approximate positivity of nonnegative trigonometric tests evaluated on the model moments,
with explicit coefficient-wise error charge `charge c a b`. -/
def Claim.surplus_test : Prop :=
  ∀ {A : Finset ℕ} {M : ℕ} {l c : ℝ} {a b : ℕ → ℝ}, (∀ s ∈ A, s < M) → Covers A M →
    25000000 ≤ A.card → l * A.card ^ 2 ≤ 2 * (M : ℝ) → 7 / 10 ≤ l → l ≤ 1 →
    (∀ s < 2 * M, surplus A M l s ≠ 0 → 0 ≤ test c a b (angle M s)) →
    0 ≤ evaluate c a b (1 - l) (fun j => model (μ A M j) (shift l j)) + charge c a b

end TruthMines.Results.FiniteAdditiveBases
